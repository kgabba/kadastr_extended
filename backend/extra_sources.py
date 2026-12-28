"""Дополнительные источники вокруг участка: OSM, ФГИС ЛК, рельеф, региональные карты, локальная история стоимости."""

from __future__ import annotations

import base64
import hashlib
import json
import logging
import math
import os
import ssl
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor, TimeoutError as FutureTimeout, wait
from datetime import datetime, timezone
from typing import Any

from shapely.geometry import LineString, Point, mapping, shape
from shapely.ops import transform

from regional_sources import collect_regional
from sources_catalog import OSM_LAYERS, catalog_payload, fgis_layer_by_code

logger = logging.getLogger("georisk")

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
FGIS_HEADERS = {
    "User-Agent": UA,
    "Referer": "https://pub.fgislk.gov.ru/map/",
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.8",
    "Origin": "https://pub.fgislk.gov.ru",
    "X-Requested-With": "XMLHttpRequest",
}
FGIS_WFS = "https://pub.fgislk.gov.ru/map/geo/map_api/geo"
FGIS_ATTRS = "https://pub.fgislk.gov.ru/map/geo/map_api/layer/attributesinfo"
OVERPASS_URLS = (
    "https://overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
)
DEM_BUCKET = "https://copernicus-dem-30m.s3.amazonaws.com"
SSL_UNVERIFIED = ssl._create_unverified_context()

FGIS_QUERY_LAYERS = [
    "FORESTRY",
    "DISTRICT_FORESTRY",
    "QUARTER",
    "TAXATION_PIECE",
    "FOREST_STEAD",
    "PROTECTIVE_FOREST",
    "SPECIAL_PROTECT_STEAD",
]
FGIS_BUDGET_S = 70
OSM_WAIT_S = 45
DEM_WAIT_S = 40
FGIS_WAIT_S = 95
REGIONAL_WAIT_S = 90
_FGIS_LOCK = threading.Lock()
FGIS_ATTR_LABELS = {
    "name": "Наименование",
    "number": "Учётный номер",
    "forestry_name": "Лесничество",
    "forestry_number": "Номер лесничества",
    "stead_forestry_number": "Номер участкового лесничества",
    "tract_name": "Урочище",
    "square": "Площадь",
    "totalArea": "Общая площадь",
    "category_land": "Категория земель",
    "taxation_date": "Год лесоустройства",
    "objectValid": "Объект актуален",
    "tree_species": "Преобладающая порода",
    "age_group": "Группа возраста",
    "yield_class": "Класс бонитета",
    "type_land": "Тип земель",
    "forest_land_type": "Вид лесных земель",
    "forest_quarter_number": "Квартал",
    "forest_quarter_number_lud": "Номер квартала",
    "number_lud": "Номер выдела",
}

OSM_GROUP = {
    "osm_water": "osm_water",
    "osm_landfill": "osm_landfill",
    "osm_road": "osm_road",
    "osm_power": "osm_power",
    "osm_landuse": "osm_landuse",
    "osm_protected": "osm_protected",
}


def _http(
    url: str,
    *,
    data: bytes | None = None,
    headers: dict[str, str] | None = None,
    timeout: int = 35,
    insecure: bool = False,
    retries: int = 2,
) -> tuple[int | None, bytes]:
    last_err = b""
    for attempt in range(retries + 1):
        req = urllib.request.Request(url, data=data, headers=headers or {"User-Agent": UA})
        try:
            ctx = SSL_UNVERIFIED if insecure else None
            with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
                return resp.status, resp.read()
        except urllib.error.HTTPError as exc:
            return exc.code, exc.read()
        except Exception as exc:
            last_err = str(exc).encode("utf-8", "replace")
            logger.warning("HTTP %s attempt %s failed: %s", url.split("?")[0], attempt + 1, exc)
            time.sleep(1.2 * (attempt + 1))
    return None, last_err


# ФГИС отдаёт геометрию в EPSG:4087, но координаты совпадают с равнопромежуточной
# проекцией на эллипсоиде WGS84 (радиус 6378137), а не со сферой из новых PROJ.
_FGIS_4087_M_PER_DEG = 6378137.0 * math.pi / 180.0


def _fgis_4087_to_4326(x: float, y: float, z: float | None = None) -> tuple[float, float]:
    return x / _FGIS_4087_M_PER_DEG, y / _FGIS_4087_M_PER_DEG


def _wgs84_to_3857(lon: float, lat: float) -> tuple[float, float]:
    x = lon * 20037508.34 / 180.0
    y = math.log(math.tan((90.0 + lat) * math.pi / 360.0)) / (math.pi / 180.0)
    y = y * 20037508.34 / 180.0
    return x, y


def _clip(geom, extent):
    clipped = geom.intersection(extent)
    if clipped.is_empty:
        return None
    if not clipped.is_valid:
        clipped = clipped.buffer(0)
        if clipped.is_empty:
            return None
    return clipped


def _feature(geom, props: dict[str, Any]) -> dict[str, Any]:
    return {"type": "Feature", "geometry": mapping(geom), "properties": props}


def extract_cost(card: dict[str, Any]) -> dict[str, Any]:
    details = card.get("details_ru") or {}
    raw = card.get("raw_properties") or {}
    cost = details.get("Кадастровая стоимость (руб.)")
    specific = details.get("Удельный показатель кадастровой стоимости (руб./кв. м)")
    if cost is None:
        cost = raw.get("cost_value") or raw.get("cad_cost")
    if specific is None:
        specific = raw.get("cost_index")
    return {
        "current": cost,
        "specific": specific,
        "source": "НСПД, карточка объекта",
        "history_note": (
            "Открытые данные отдают текущую кадастровую стоимость. "
            "Официальной ленты переоценок в открытом доступе нет. "
            "Локальная история появляется только после повторных проверок этого же номера."
        ),
    }


def update_cost_history(cache_path: str, cn: str, cost_info: dict[str, Any]) -> list[dict[str, Any]]:
    path = os.path.join(cache_path, "cost_history.json")
    os.makedirs(cache_path, exist_ok=True)
    store: dict[str, Any] = {}
    if os.path.exists(path):
        try:
            with open(path, encoding="utf-8") as fh:
                store = json.load(fh)
        except Exception:
            store = {}
    history = list(store.get(cn) or [])
    current = cost_info.get("current")
    now = datetime.now(timezone.utc).isoformat()
    snapshot = {
        "observed_at": now,
        "cost": current,
        "specific": cost_info.get("specific"),
        "source": "НСПД",
    }
    if current is not None:
        last = history[-1] if history else None
        changed = last is None or last.get("cost") != current or last.get("specific") != cost_info.get("specific")
        if changed:
            history.append(snapshot)
            store[cn] = history[-20:]
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(store, fh, ensure_ascii=False, indent=2)
    return history


def collect_osm(parcel_shp, search_poly) -> tuple[list[dict[str, Any]], dict[str, Any], list[str]]:
    warnings: list[str] = []
    centroid = parcel_shp.centroid
    lat, lon = centroid.y, centroid.x
    query = f"""[out:json][timeout:25];
(
  nwr(around:1000,{lat},{lon})[waterway];
  nwr(around:1000,{lat},{lon})[natural=water];
  nwr(around:1000,{lat},{lon})[landuse~"landfill|industrial|forest|quarry|cemetery|military|allotments|residential"];
  nwr(around:1000,{lat},{lon})[man_made~"wastewater_plant|works|pipeline"];
  nwr(around:1000,{lat},{lon})[power];
  nwr(around:1000,{lat},{lon})[boundary=protected_area];
  nwr(around:1000,{lat},{lon})[leisure=nature_reserve];
  way(around:1000,{lat},{lon})[highway~"^(motorway|trunk|primary|secondary)$"];
);
out geom tags;"""
    payload = urllib.parse.urlencode({"data": query}).encode()
    data = None
    last_error = None
    for url in OVERPASS_URLS:
        status, body = _http(
            url,
            data=payload,
            headers={"User-Agent": "GeoRisk-nspd-parse/0.2", "Content-Type": "application/x-www-form-urlencoded"},
            timeout=28,
            retries=0,
        )
        if status == 200:
            try:
                data = json.loads(body)
                break
            except Exception as exc:
                last_error = str(exc)
        else:
            last_error = f"HTTP {status}"
    if data is None:
        warnings.append(f"OpenStreetMap: окружение участка не получено ({last_error}).")
        return [], {"ok": False, "count": 0, "items": []}, warnings

    features: list[dict[str, Any]] = []
    items: list[dict[str, Any]] = []
    for el in data.get("elements") or []:
        geom = _osm_geometry(el)
        if geom is None or geom.is_empty:
            continue
        clipped = _clip(geom, search_poly)
        if clipped is None:
            continue
        tags = el.get("tags") or {}
        layer_id, layer_title, layer_what = _osm_layer(tags)
        name = tags.get("name") or layer_title
        intersects = bool(parcel_shp.intersects(geom))
        details = {
            "Источник": "OpenStreetMap",
            "Что показывает слой": layer_what,
            "Тип объекта": layer_title,
            "Название": tags.get("name"),
            "OSM id": f"{el.get('type')}/{el.get('id')}",
        }
        for key in ("waterway", "natural", "landuse", "highway", "power", "boundary", "leisure", "man_made"):
            if tags.get(key):
                details[key] = tags[key]
        details = {k: v for k, v in details.items() if v not in (None, "")}
        props = {
            "feature_type": "osm",
            "layer_title": layer_title,
            "layer_group": OSM_GROUP.get(layer_id, "osm_landuse"),
            "map_layer": layer_title,
            "display_name": name,
            "source_id": "osm",
            "source_title": "OpenStreetMap",
            "layer_description": layer_what,
            "details_ru": details,
            "intersects_parcel": intersects,
        }
        features.append(_feature(clipped, props))
        items.append(
            {
                "name": name,
                "layer_title": layer_title,
                "intersects_parcel": intersects,
                "osm_id": details.get("OSM id"),
            }
        )
    summary = {
        "ok": True,
        "count": len(features),
        "items": items,
        "source": "OpenStreetMap / Overpass, тот же источник, что использует osmnx",
    }
    return features, summary, warnings


def _osm_geometry(el: dict[str, Any]):
    if el.get("type") == "node" and "lat" in el and "lon" in el:
        return Point(el["lon"], el["lat"])
    geom_pts = el.get("geometry") or []
    coords = [(pt["lon"], pt["lat"]) for pt in geom_pts if "lon" in pt and "lat" in pt]
    if len(coords) >= 4 and coords[0] == coords[-1]:
        from shapely.geometry import Polygon

        try:
            poly = Polygon(coords)
            return poly if poly.is_valid else poly.buffer(0)
        except Exception:
            return LineString(coords)
    if len(coords) >= 2:
        return LineString(coords)
    if "center" in el:
        return Point(el["center"]["lon"], el["center"]["lat"])
    return None


def _osm_layer(tags: dict[str, Any]) -> tuple[str, str, str]:
    catalog = {item["id"]: item for item in OSM_LAYERS}
    if tags.get("waterway") or tags.get("natural") == "water":
        item = catalog["osm_water"]
        return "osm_water", item["title"], item["what"]
    if tags.get("landuse") == "landfill":
        item = catalog["osm_landfill"]
        return "osm_landfill", item["title"], item["what"]
    if tags.get("highway"):
        item = catalog["osm_road"]
        return "osm_road", item["title"], item["what"]
    if tags.get("power"):
        item = catalog["osm_power"]
        return "osm_power", item["title"], item["what"]
    if tags.get("boundary") == "protected_area" or tags.get("leisure") == "nature_reserve":
        item = catalog["osm_protected"]
        return "osm_protected", item["title"], item["what"]
    item = catalog["osm_landuse"]
    return "osm_landuse", item["title"], item["what"]


def _fgis_cache_file(cache_path: str, code: str, cql: str) -> str:
    key = hashlib.md5(f"{code}:{cql}".encode("utf-8")).hexdigest()
    folder = os.path.join(cache_path, "fgis")
    os.makedirs(folder, exist_ok=True)
    return os.path.join(folder, f"{code}_{key}.json")


def _read_fgis_cache(path: str) -> list[dict[str, Any]] | None:
    try:
        if not os.path.exists(path):
            return None
        with open(path, encoding="utf-8") as fh:
            payload = json.load(fh)
        feats = payload.get("features")
        return list(feats) if isinstance(feats, list) else None
    except Exception:
        return None


def _write_fgis_cache(path: str, features: list[dict[str, Any]]) -> None:
    tmp = path + ".part"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump({"saved_at": datetime.now(timezone.utc).isoformat(), "features": features}, fh, ensure_ascii=False)
    os.replace(tmp, path)


def _fgis_title(code: str) -> str:
    return fgis_layer_by_code(code).get("title") or code


def _forest_ids_from_externalid(externalid: Any) -> tuple[str | None, str | None]:
    text = str(externalid or "").strip()
    parts = text.split(":")
    if len(parts) < 2 or not parts[0].isdigit():
        return None, None
    forestry = ":".join(parts[:2])
    district = ":".join(parts[:3]) if len(parts) >= 3 and parts[2].isdigit() else None
    return forestry, district


def _fgis_count(code: str) -> int:
    if code in ("FORESTRY", "DISTRICT_FORESTRY"):
        return 3
    if code == "TAXATION_PIECE":
        return 25
    if code in ("QUARTER", "FOREST_STEAD"):
        return 20
    return 12


def collect_fgis(parcel_shp, search_poly, cache_path: str | None = None) -> tuple[list[dict[str, Any]], dict[str, Any], list[str]]:
    warnings: list[str] = []
    # У ФГИС ЛК запрос на всю рамку 1 км часто зависает; для леса берём окрестность участка.
    centroid = parcel_shp.centroid
    dlat = 500 / 111320
    dlon = 500 / (111320 * max(0.2, math.cos(math.radians(centroid.y))))
    minx, miny, maxx, maxy = centroid.x - dlon, centroid.y - dlat, centroid.x + dlon, centroid.y + dlat
    xmin, ymin = _wgs84_to_3857(minx, miny)
    xmax, ymax = _wgs84_to_3857(maxx, maxy)
    wkt = (
        f"SRID=3857;POLYGON(({xmin:.3f} {ymin:.3f},{xmax:.3f} {ymin:.3f},"
        f"{xmax:.3f} {ymax:.3f},{xmin:.3f} {ymax:.3f},{xmin:.3f} {ymin:.3f}))"
    )
    cql = base64.b64encode(f"INTERSECTS(spatial_geom, {wkt})".encode("ascii")).decode("ascii")

    raw_by_layer: dict[str, list[dict[str, Any]]] = {}
    errors: list[str] = []

    def fetch_layer(code: str, timeout: int, count: int) -> tuple[str, list[dict[str, Any]], str | None]:
        params = urllib.parse.urlencode(
            {
                "version": "2.0.0",
                "OUTPUTFORMAT": "application/json",
                "REQUEST": "GetFeature",
                "TYPENAME": f"FOREST_LAYERS:{code}",
                "CQL_FILTER": cql,
                "count": str(count),
                "selectControl": "true",
            }
        )
        status, body = _http(
            f"{FGIS_WFS}?{params}",
            headers=FGIS_HEADERS,
            timeout=timeout,
            insecure=True,
            retries=0,
        )
        if status != 200:
            return code, [], f"HTTP {status}"
        try:
            data = json.loads(body)
        except Exception:
            return code, [], "ответ не JSON"
        return code, list(data.get("features") or []), None

    # Сначала лесничество: это главный ответ по лесу. Кварталы и выделы идут следом.
    # Если слой уже сохранялся, живой запрос короткий: при сбое сразу берём кэш.
    heavy_layers = {"FORESTRY", "DISTRICT_FORESTRY"}
    consecutive_fail = 0
    live_stopped = False
    started = time.monotonic()
    cached_used: list[str] = []

    def cached_layer(code: str) -> list[dict[str, Any]] | None:
        if not cache_path:
            return None
        return _read_fgis_cache(_fgis_cache_file(cache_path, code, cql))

    lock_held = _FGIS_LOCK.acquire(timeout=8)
    try:
        for code in FGIS_QUERY_LAYERS:
            cached = cached_layer(code)
            remaining = FGIS_BUDGET_S - (time.monotonic() - started)
            if live_stopped or not lock_held or remaining < 6:
                if cached is not None:
                    raw_by_layer[code] = cached
                    cached_used.append(code)
                else:
                    raw_by_layer.setdefault(code, [])
                continue

            timeout = 16 if cached is not None else (26 if code in heavy_layers else 16)
            timeout = min(timeout, max(6, int(remaining)))
            layer_code, feats, err = fetch_layer(code, timeout=timeout, count=_fgis_count(code))
            remaining = FGIS_BUDGET_S - (time.monotonic() - started)
            if err and cached is None and remaining >= 8:
                time.sleep(0.6)
                retry_timeout = min(18 if code in heavy_layers else 12, max(6, int(remaining - 1)))
                layer_code, feats, err = fetch_layer(code, timeout=retry_timeout, count=_fgis_count(code))

            if err:
                if cached is not None:
                    raw_by_layer[layer_code] = cached
                    cached_used.append(layer_code)
                    consecutive_fail = 0
                else:
                    errors.append(_fgis_title(layer_code))
                    raw_by_layer[layer_code] = []
                    consecutive_fail += 1
                    if consecutive_fail >= 3:
                        live_stopped = True
                        warnings.append("ФГИС ЛК: сервис отвечает нестабильно, дальше беру только сохранённые слои.")
            else:
                raw_by_layer[layer_code] = feats
                consecutive_fail = 0
                if cache_path:
                    try:
                        _write_fgis_cache(_fgis_cache_file(cache_path, code, cql), feats)
                    except Exception as exc:
                        logger.warning("FGIS cache write failed: %s", exc)
    finally:
        if lock_held:
            _FGIS_LOCK.release()

    if cached_used:
        titles = ", ".join(_fgis_title(code) for code in cached_used)
        warnings.append("ФГИС ЛК: часть слоёв взята из сохранённого ответа (" + titles + ").")
    if live_stopped or (FGIS_BUDGET_S - (time.monotonic() - started) < 6):
        missing_live = [code for code in FGIS_QUERY_LAYERS if code not in raw_by_layer]
        if missing_live:
            warnings.append("ФГИС ЛК: живые запросы остановлены раньше, недостающие слои взяты из кэша если он был.")

    features: list[dict[str, Any]] = []
    forestry_hits: list[dict[str, Any]] = []
    parcel_hits: list[dict[str, Any]] = []

    for code in FGIS_QUERY_LAYERS:
        meta = fgis_layer_by_code(code)
        feats = raw_by_layer.get(code) or []
        for feat in feats:
            try:
                geom4087 = shape(feat.get("geometry"))
                geom = transform(_fgis_4087_to_4326, geom4087)
            except Exception:
                continue
            if geom.is_empty:
                continue
            intersects = bool(parcel_shp.intersects(geom))
            clipped = _clip(geom, search_poly)
            if clipped is None:
                continue
            props_in = feat.get("properties") or {}
            object_id = str(feat.get("id") or "").rsplit(".", 1)[-1]
            # Карточки attributesinfo часто зависают и съедают весь бюджет ожидания.
            # Для карты достаточно label_name и externalid из самого WFS.
            attrs = {}
            details = {
                "Источник": "ФГИС ЛК, публичная карта лесного реестра",
                "Что показывает слой": meta["what"],
                "Слой": meta["title"],
                "Код слоя": code,
                "Идентификатор": feat.get("id"),
                "Подпись на карте": props_in.get("label_name"),
                "Внешний номер": props_in.get("externalid"),
            }
            for key, val in attrs.items():
                if val in (None, "", [], {}):
                    continue
                details[FGIS_ATTR_LABELS.get(key, key)] = val
            details = {k: v for k, v in details.items() if v not in (None, "")}
            display = (
                attrs.get("name")
                or props_in.get("label_name")
                or attrs.get("number")
                or props_in.get("externalid")
                or meta["title"]
            )
            features.append(
                _feature(
                    clipped,
                    {
                        "feature_type": "forest",
                        "layer_title": meta["title"],
                        "layer_group": "forest",
                        "map_layer": f"{meta['title']} · ФГИС ЛК",
                        "display_name": str(display),
                        "source_id": "fgislk",
                        "source_title": "ФГИС ЛК",
                        "layer_description": meta["what"],
                        "details_ru": details,
                        "intersects_parcel": intersects,
                    },
                )
            )
            hit = {
                "layer_code": code,
                "layer_title": meta["title"],
                "display_name": str(display),
                "intersects_parcel": intersects,
                "details_ru": details,
            }
            if code in ("FORESTRY", "DISTRICT_FORESTRY") and intersects:
                forestry_hits.append(hit)
            if intersects:
                parcel_hits.append(hit)

    if not forestry_hits:
        for feat in features:
            props = feat.get("properties") or {}
            details = props.get("details_ru") or {}
            parsed_forestry, parsed_district = _forest_ids_from_externalid(
                details.get("Внешний номер") or details.get("externalid")
            )
            forestry_number = details.get("Номер лесничества") or details.get("forestry_number") or parsed_forestry
            district_number = (
                details.get("Номер участкового лесничества")
                or details.get("stead_forestry_number")
                or parsed_district
            )
            forestry_name = details.get("Лесничество") or details.get("forestry_name")
            if forestry_name or forestry_number:
                forestry_hits.append(
                    {
                        "layer_code": "FORESTRY",
                        "layer_title": "Лесничество",
                        "display_name": forestry_name or str(forestry_number),
                        "intersects_parcel": bool(props.get("intersects_parcel")),
                        "details_ru": details,
                    }
                )
            if district_number:
                forestry_hits.append(
                    {
                        "layer_code": "DISTRICT_FORESTRY",
                        "layer_title": "Участковое лесничество",
                        "display_name": str(district_number),
                        "intersects_parcel": bool(props.get("intersects_parcel")),
                        "details_ru": details,
                    }
                )
            if forestry_hits:
                break

    if errors:
        warnings.append("ФГИС ЛК: не получены слои: " + ", ".join(errors[:6]) + ".")
    summary = {
        "ok": not errors or bool(features),
        "count": len(features),
        "forestry": forestry_hits,
        "intersects_parcel": parcel_hits,
        "source": "ФГИС ЛК pub.fgislk.gov.ru, слои из NL_FGISLK_Layers",
        "errors": errors,
    }
    return features, summary, warnings


def _fgis_attributes(layer_code: str, object_id: str) -> dict[str, Any] | None:
    url = FGIS_ATTRS + "?" + urllib.parse.urlencode({"layer_code": layer_code, "object_id": object_id})
    status, body = _http(url, headers=FGIS_HEADERS, timeout=8, insecure=True, retries=0)
    if status != 200:
        return None
    try:
        payload = json.loads(body).get("payload")
    except Exception:
        return None
    return payload if isinstance(payload, dict) else None


def _dem_tile_name(lat: float, lon: float) -> str:
    ns = "N" if lat >= 0 else "S"
    ew = "E" if lon >= 0 else "W"
    lat_i = int(math.floor(abs(lat)))
    lon_i = int(math.floor(abs(lon)))
    if lat < 0:
        lat_i = int(math.floor(abs(lat)))
    return f"Copernicus_DSM_COG_10_{ns}{lat_i:02d}_00_{ew}{lon_i:03d}_00_DEM"


def _ensure_dem_tile(cache_path: str, lat: float, lon: float) -> str | None:
    name = _dem_tile_name(lat, lon)
    folder = os.path.join(cache_path, "dem")
    os.makedirs(folder, exist_ok=True)
    path = os.path.join(folder, f"{name}.tif")
    if os.path.exists(path) and os.path.getsize(path) > 1000:
        return path
    url = f"{DEM_BUCKET}/{name}/{name}.tif"
    status, body = _http(url, timeout=90, retries=1)
    if status != 200 or not body:
        logger.warning("DEM tile download failed: %s %s", url, status)
        return None
    tmp = path + ".part"
    with open(tmp, "wb") as fh:
        fh.write(body)
    os.replace(tmp, path)
    return path


def _sample_dem(path: str, lon: float, lat: float) -> float | None:
    try:
        from PIL import Image
        import numpy as np
    except Exception as exc:
        logger.warning("DEM libraries missing: %s", exc)
        return None
    try:
        image = Image.open(path)
        tags = image.tag_v2
        tie = tags.get(33922)
        scale = tags.get(33550)
        if not tie or not scale:
            return None
        origin_x, origin_y = float(tie[3]), float(tie[4])
        dx, dy = float(scale[0]), float(scale[1])
        arr = np.array(image)
        col = int((lon - origin_x) / dx)
        row = int((origin_y - lat) / dy)
        if row < 0 or col < 0 or row >= arr.shape[0] or col >= arr.shape[1]:
            return None
        val = float(arr[row, col])
        if math.isnan(val):
            return None
        return val
    except Exception as exc:
        logger.warning("DEM sample failed: %s", exc)
        return None


def collect_dem(parcel_shp, search_poly, cache_path: str) -> tuple[dict[str, Any], list[str]]:
    warnings: list[str] = []
    centroid = parcel_shp.centroid
    lon, lat = centroid.x, centroid.y
    path = _ensure_dem_tile(cache_path, lat, lon)
    if not path:
        warnings.append("Рельеф Copernicus GLO-30: тайл не скачался.")
        return {"ok": False, "source": "Copernicus DEM GLO-30"}, warnings
    elev = _sample_dem(path, lon, lat)
    minx, miny, maxx, maxy = search_poly.bounds
    samples = []
    for slon, slat in (
        (lon, lat),
        (minx, miny),
        (minx, maxy),
        (maxx, miny),
        (maxx, maxy),
        ((minx + maxx) / 2, miny),
        ((minx + maxx) / 2, maxy),
        (minx, (miny + maxy) / 2),
        (maxx, (miny + maxy) / 2),
    ):
        val = _sample_dem(path, slon, slat)
        if val is not None:
            samples.append(val)
    if elev is None:
        warnings.append("Рельеф Copernicus GLO-30: высота в центре участка не считалась.")
        return {"ok": False, "source": "Copernicus DEM GLO-30"}, warnings
    return {
        "ok": True,
        "source": "Copernicus DEM GLO-30, шаг около 30 м, тот же набор, что скачивает dem-handler",
        "tile": os.path.basename(path),
        "elevation_m": round(elev, 1),
        "min_m": round(min(samples), 1) if samples else None,
        "max_m": round(max(samples), 1) if samples else None,
        "relief_span_m": round(max(samples) - min(samples), 1) if samples else None,
        "note": "Это высота поверхности DSM, не кадастровая отметка.",
    }, warnings


def collect_extra_sources(
    *,
    cn: str,
    parcel_shp,
    search_poly,
    object_card: dict[str, Any],
    cache_path: str,
    warnings: list[str],
) -> dict[str, Any]:
    cost = extract_cost(object_card)
    history = update_cost_history(cache_path, cn, cost)
    cost["history"] = history
    cost["history_count"] = len(history)

    osm_features: list[dict[str, Any]] = []
    osm_summary: dict[str, Any] = {"ok": False, "count": 0, "items": []}
    fgis_features: list[dict[str, Any]] = []
    fgis_summary: dict[str, Any] = {"ok": False, "count": 0, "forestry": [], "intersects_parcel": []}
    dem_summary: dict[str, Any] = {"ok": False}
    regional_features: list[dict[str, Any]] = []
    regional_analysis: list[dict[str, Any]] = []
    regional_summary: dict[str, Any] = {"ok": False, "count": 0, "intersects_parcel": []}

    def _take(fut, label: str):
        if not fut.done():
            warnings.append(f"{label}: источник не успел ответить вовремя.")
            return None
        try:
            return fut.result()
        except Exception as exc:
            logger.exception("%s collect failed", label)
            warnings.append(f"{label}: {exc or type(exc).__name__}")
            return None

    pool = ThreadPoolExecutor(max_workers=4)
    try:
        fut_osm = pool.submit(collect_osm, parcel_shp, search_poly)
        fut_fgis = pool.submit(collect_fgis, parcel_shp, search_poly, cache_path)
        fut_dem = pool.submit(collect_dem, parcel_shp, search_poly, cache_path)
        fut_regional = pool.submit(
            collect_regional,
            cn=cn,
            parcel_shp=parcel_shp,
            search_poly=search_poly,
            cache_path=cache_path,
        )
        wait(
            [fut_osm, fut_fgis, fut_dem, fut_regional],
            timeout=max(OSM_WAIT_S, DEM_WAIT_S, FGIS_WAIT_S, REGIONAL_WAIT_S),
        )
        osm_got = _take(fut_osm, "OpenStreetMap")
        if osm_got:
            osm_features, osm_summary, osm_warn = osm_got
            warnings.extend(osm_warn)
        fgis_got = _take(fut_fgis, "ФГИС ЛК")
        if fgis_got:
            fgis_features, fgis_summary, fgis_warn = fgis_got
            warnings.extend(fgis_warn)
        dem_got = _take(fut_dem, "Рельеф")
        if dem_got:
            dem_summary, dem_warn = dem_got
            warnings.extend(dem_warn)
        regional_got = _take(fut_regional, "Региональная карта")
        if regional_got:
            regional_features, regional_analysis, regional_summary, regional_warn = regional_got
            warnings.extend(regional_warn)
    finally:
        pool.shutdown(wait=False)

    analysis_items = []
    for hit in fgis_summary.get("intersects_parcel") or []:
        analysis_items.append(
            {
                "layer_title": hit["layer_title"],
                "layer_group": "forest",
                "display_name": hit["display_name"],
                "type_zone": hit["layer_title"],
                "source_title": "ФГИС ЛК",
                "details_ru": hit.get("details_ru") or {},
            }
        )
    analysis_items.extend(regional_analysis)

    return {
        "features": osm_features + fgis_features + regional_features,
        "analysis_items": analysis_items,
        "cost": cost,
        "osm": osm_summary,
        "fgis": fgis_summary,
        "dem": dem_summary,
        "regional": regional_summary,
        "catalog": catalog_payload(),
    }
