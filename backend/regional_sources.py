"""Региональные градостроительные карты: Московская, Ленинградская и Челябинская области."""

from __future__ import annotations

import json
import logging
import os
import re
import time
import urllib.parse
from concurrent.futures import ThreadPoolExecutor, as_completed
from typing import Any

import httpx
from shapely.geometry import mapping, shape
from shapely.ops import transform

logger = logging.getLogger("georisk")

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

MOSREG_API = "https://rgis.mosreg.ru/v3/swagger/map"
MOSREG_REFERER = "https://rgis.mosreg.ru/v3/"
LENOBL_CATALOG = "https://gisogd.lenobl.ru/api/layers/7"
LENOBL_WFS = "https://gisogd.lenobl.ru/geoserver/wfs"
CHEL_WFS = "https://gisogd74.gov74.ru/map/tiles/wfs"

# Слои, которые отвечают на вопрос «что можно и какие ограничения».
MOSREG_LAYERS: list[dict[str, Any]] = [
    {"id": 379, "title": "Территориальные зоны ПЗЗ", "group": "pzz", "what": "Территориальная зона правил землепользования и застройки Московской области."},
    {"id": 472, "title": "Санитарно-защитная зона", "group": "zouit", "what": "Санитарно-защитная зона с карты РГИС Московской области."},
    {"id": 468, "title": "Водоохранная зона", "group": "zouit", "what": "Водоохранная зона с карты РГИС Московской области."},
    {"id": 516, "title": "Зоны затопления и подтопления", "group": "flood", "what": "Зоны затопления и подтопления Московской области."},
    {"id": 528, "title": "Зоны санитарной охраны источников водоснабжения", "group": "zouit", "what": "Зоны санитарной охраны источников питьевого и хозяйственно-бытового водоснабжения."},
    {"id": 297, "title": "Зоны и территории объектов культурного наследия", "group": "okn", "what": "Зоны и территории объектов культурного наследия Московской области."},
    {"id": 188, "title": "Особо охраняемые природные территории", "group": "oopt", "what": "ООПТ Московской области."},
    {"id": 206, "title": "Охранные зоны особо охраняемых природных территорий", "group": "oopt", "what": "Охранные зоны ООПТ Московской области."},
]

LENOBL_LAYERS: list[dict[str, str]] = [
    {"code": "isogd_pzz:pzz_zone", "title": "Территориальные зоны ПЗЗ", "group": "pzz", "what": "Территориальная зона ПЗЗ Ленинградской области: код и название зоны, документ правил."},
    {"code": "isogd_pzz:pzz_zouit", "title": "ЗОУИТ из ПЗЗ", "group": "zouit", "what": "Зоны с особыми условиями использования, показанные в составе ПЗЗ Ленинградской области."},
    {"code": "isogd_10pr:functionalzone", "title": "Функциональные зоны", "group": "pzz", "what": "Функциональная зона генерального плана Ленинградской области."},
    {"code": "isogd_10pr:waterprotectionzone", "title": "Водоохранные зоны", "group": "zouit", "what": "Водоохранная зона Ленинградской области."},
    {"code": "isogd_10pr:floodarea", "title": "Зоны затопления и подтопления", "group": "flood", "what": "Зоны затопления и подтопления Ленинградской области."},
    {"code": "isogd_10pr:sanitaryprotectionzone", "title": "Санитарно-защитная зона", "group": "zouit", "what": "Санитарно-защитная зона Ленинградской области."},
    {"code": "isogd_10pr:drinkwaterprotectionzone", "title": "Зоны санитарной охраны источников водоснабжения", "group": "zouit", "what": "Зоны санитарной охраны источников питьевого водоснабжения Ленинградской области."},
    {"code": "isogd_10pr:heritageprotectionzone", "title": "Зоны охраны объектов культурного наследия", "group": "okn", "what": "Зоны охраны памятников Ленинградской области."},
    {"code": "isogd_10pr:heritagearea", "title": "Границы территорий объектов культурного наследия", "group": "okn", "what": "Территория объекта культурного наследия Ленинградской области."},
    {"code": "isogd_10pr:natureprotectarea", "title": "Особо охраняемые природные территории", "group": "oopt", "what": "ООПТ Ленинградской области."},
    {"code": "isogd_10pr:forest", "title": "Леса", "group": "forest", "what": "Леса на градостроительной карте Ленинградской области."},
]

CHEL_KINDS: list[dict[str, str]] = [
    {"needle": "urban_terzone", "title": "Территориальные зоны ПЗЗ", "group": "pzz", "what": "Территориальная зона ПЗЗ Челябинской области."},
    {"needle": "zouit_all_active", "title": "ЗОУИТ", "group": "zouit", "what": "Действующие зоны с особыми условиями использования Челябинской области."},
    {"needle": "sanitary_protection_zone", "title": "Санитарно-защитная зона", "group": "zouit", "what": "Санитарно-защитная зона Челябинской области."},
    {"needle": "functional_zone", "title": "Функциональные зоны", "group": "pzz", "what": "Функциональная зона Челябинской области."},
    {"needle": "water_protection_zone", "title": "Водоохранная зона", "group": "zouit", "what": "Водоохранная зона Челябинской области."},
]

REGION_BY_PREFIX = {
    "50": {
        "id": "rgis_mosreg",
        "title": "РГИС Московской области",
        "short": "РГИС МО",
    },
    "47": {
        "id": "gisogd_lo",
        "title": "ГИСОГД Ленинградской области",
        "short": "ГИСОГД ЛО",
    },
    "74": {
        "id": "gisogd_chel",
        "title": "ГИСОГД Челябинской области",
        "short": "ГИСОГД ЧО",
    },
}

SKIP_DETAIL_KEYS = {
    "simple_geoloc_json",
    "centroid",
    "geometry",
    "geom",
    "the_geom",
}


def _proxy() -> str | None:
    value = os.environ.get("PYNSPD_CLIENT_PROXY")
    if value is None:
        return None
    value = value.strip()
    return value or None


def _request(
    url: str,
    *,
    method: str = "GET",
    data: bytes | None = None,
    headers: dict[str, str] | None = None,
    timeout: float = 28,
    http2: bool = False,
    prefer_proxy: bool = False,
) -> tuple[int | None, bytes]:
    proxy = _proxy()
    order: list[str | None]
    if prefer_proxy and proxy:
        order = [proxy, None]
    elif proxy:
        order = [None, proxy]
    else:
        order = [None]

    last_error = b""
    hdrs = {"User-Agent": UA, "Accept": "application/json, text/xml, */*"}
    if headers:
        hdrs.update(headers)

    for proxy_url in order:
        try:
            with httpx.Client(
                http2=http2,
                verify=False,
                timeout=timeout,
                proxy=proxy_url,
                follow_redirects=True,
            ) as client:
                resp = client.request(method, url, content=data, headers=hdrs)
                if resp.status_code >= 500 and proxy_url is None and proxy:
                    last_error = f"HTTP {resp.status_code}".encode()
                    continue
                return resp.status_code, resp.content
        except Exception as exc:
            last_error = str(exc).encode("utf-8", "replace")
            logger.warning("Regional HTTP %s failed: %s", url.split("?")[0], type(exc).__name__)
    return None, last_error


def _repair(geom):
    if geom is None or geom.is_empty:
        return geom
    if geom.is_valid:
        return geom
    try:
        from shapely import make_valid

        fixed = make_valid(geom)
    except Exception:
        fixed = geom.buffer(0)
    if fixed is None or fixed.is_empty:
        return None
    if not fixed.is_valid:
        fixed = fixed.buffer(0)
    return None if fixed is None or fixed.is_empty else fixed


def _clip(geom, extent):
    geom = _repair(geom)
    extent = _repair(extent)
    if geom is None or extent is None:
        return None
    try:
        clipped = geom.intersection(extent)
    except Exception:
        geom = _repair(geom.buffer(0))
        extent = _repair(extent.buffer(0))
        if geom is None or extent is None:
            return None
        try:
            clipped = geom.intersection(extent)
        except Exception:
            return None
    if clipped.is_empty:
        return None
    clipped = _repair(clipped)
    return clipped


def _as_2d(geom):
    if geom is None or geom.is_empty:
        return geom
    if getattr(geom, "has_z", False):
        return transform(lambda x, y, z=None: (x, y), geom)
    return geom


def _feature(geom, props: dict[str, Any]) -> dict[str, Any]:
    return {"type": "Feature", "geometry": mapping(geom), "properties": props}


def _cache_file(cache_path: str, name: str) -> str:
    folder = os.path.join(cache_path, "regional")
    os.makedirs(folder, exist_ok=True)
    return os.path.join(folder, name)


def _read_json(path: str) -> Any | None:
    if not os.path.exists(path):
        return None
    try:
        with open(path, encoding="utf-8") as fh:
            return json.load(fh)
    except Exception:
        return None


def _write_json(path: str, payload: Any) -> None:
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, ensure_ascii=False)
    os.replace(tmp, path)


def _details(props: dict[str, Any]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, value in props.items():
        if key in SKIP_DETAIL_KEYS or value in (None, "", [], {}):
            continue
        if isinstance(value, (dict, list)):
            text = json.dumps(value, ensure_ascii=False)
            if len(text) > 400:
                continue
            out[key] = value
        else:
            out[key] = value
    return out


def _display_name(props: dict[str, Any], fallback: str) -> str:
    for key in (
        "zonename",
        "class_name",
        "label",
        "full_name",
        "urban_kind_obj_v",
        "urban_kind_obj_name_v",
        "name",
        "name_index",
        "urban_index",
        "zonecode",
    ):
        value = props.get(key)
        if value not in (None, ""):
            return str(value)
    return fallback


def region_for_cn(cn: str) -> dict[str, str] | None:
    prefix = (cn or "").split(":", 1)[0]
    return REGION_BY_PREFIX.get(prefix)


def _ingest_features(
    *,
    raw_features: list[dict[str, Any]],
    parcel_shp,
    search_poly,
    layer_title: str,
    layer_group: str,
    source_id: str,
    source_title: str,
    source_short: str,
    layer_description: str,
    features: list[dict[str, Any]],
    analysis_items: list[dict[str, Any]],
    intersects: list[dict[str, Any]],
) -> int:
    added = 0
    map_layer = f"{layer_title} · {source_short}"
    for raw in raw_features:
        geom_data = raw.get("geometry")
        if not geom_data:
            continue
        try:
            geom = _repair(_as_2d(shape(geom_data)))
        except Exception:
            continue
        if geom is None or geom.is_empty:
            continue
        clipped = _clip(geom, search_poly)
        if clipped is None:
            continue
        props_in = raw.get("properties") or {}
        details = _details(props_in)
        name = _display_name(props_in, layer_title)
        try:
            hit = bool(parcel_shp.intersects(geom))
        except Exception:
            try:
                hit = bool(_repair(parcel_shp).intersects(geom))
            except Exception:
                hit = False
        props = {
            "feature_type": "zone",
            "layer_title": layer_title,
            "layer_group": layer_group,
            "map_layer": map_layer,
            "display_name": name,
            "details_ru": details,
            "source_id": source_id,
            "source_title": source_title,
            "layer_description": layer_description,
            "intersects_parcel": hit,
        }
        features.append(_feature(clipped, props))
        added += 1
        if hit:
            item = {
                "layer_title": map_layer,
                "layer_group": layer_group,
                "display_name": name,
                "type_zone": f"{layer_title}: {name}",
                "source_title": source_title,
                "details_ru": details,
            }
            analysis_items.append(item)
            intersects.append(
                {
                    "layer_title": layer_title,
                    "display_name": name,
                    "details_ru": details,
                }
            )
    return added


def _mosreg_legend(cache_path: str) -> dict[str, str]:
    path = _cache_file(cache_path, "mosreg_legend_379.json")
    cached = _read_json(path)
    if isinstance(cached, dict) and cached:
        return {str(k): str(v) for k, v in cached.items()}
    status, body = _request(
        f"{MOSREG_API}/legend?layer=379",
        headers={"Referer": MOSREG_REFERER},
        timeout=20,
        http2=True,
        prefer_proxy=True,
    )
    legend: dict[str, str] = {}
    if status == 200:
        try:
            rows = json.loads(body.decode("utf-8"))
            for row in rows:
                if isinstance(row, dict) and row.get("id") is not None and row.get("name"):
                    legend[str(row["id"])] = str(row["name"])
            if legend:
                _write_json(path, legend)
        except Exception:
            logger.warning("Moscow RGIS legend parse failed")
    return legend


def _collect_mosreg(parcel_shp, search_poly, cache_path: str) -> tuple[list, list, dict, list[str]]:
    warnings: list[str] = []
    features: list[dict[str, Any]] = []
    analysis_items: list[dict[str, Any]] = []
    intersects: list[dict[str, Any]] = []
    minx, miny, maxx, maxy = search_poly.bounds
    bbox = f"{minx:.6f},{miny:.6f},{maxx:.6f},{maxy:.6f}"
    legend = _mosreg_legend(cache_path)
    ok_layers = 0

    def fetch_layer(layer: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]], str | None]:
        url = (
            f"{MOSREG_API}/layer?SERVICE=GeoJSON&layer={layer['id']}"
            f"&zoom=22&bbox={bbox}"
        )
        status, body = _request(
            url,
            headers={"Referer": MOSREG_REFERER, "Accept": "application/json"},
            timeout=30,
            http2=True,
            prefer_proxy=True,
        )
        if status != 200:
            return layer, [], f"слой {layer['id']} HTTP {status}"
        try:
            payload = json.loads(body.decode("utf-8"))
        except Exception:
            return layer, [], f"слой {layer['id']}: ответ не JSON"
        rows = payload.get("features") or []
        if layer["id"] == 379 and legend:
            for row in rows:
                props = row.get("properties") or {}
                fid = props.get("feature_id")
                if fid is not None and str(fid) in legend and not props.get("zone_code"):
                    props["zone_code"] = legend[str(fid)]
                    row["properties"] = props
        return layer, rows, None

    with ThreadPoolExecutor(max_workers=4) as pool:
        futs = [pool.submit(fetch_layer, layer) for layer in MOSREG_LAYERS]
        for fut in as_completed(futs):
            layer, rows, err = fut.result()
            if err:
                warnings.append(f"РГИС Московской области, {layer['title']}: {err}")
                continue
            ok_layers += 1
            _ingest_features(
                raw_features=rows,
                parcel_shp=parcel_shp,
                search_poly=search_poly,
                layer_title=layer["title"],
                layer_group=layer["group"],
                source_id="rgis_mosreg",
                source_title="РГИС Московской области",
                source_short="РГИС МО",
                layer_description=layer["what"],
                features=features,
                analysis_items=analysis_items,
                intersects=intersects,
            )

    summary = {
        "ok": ok_layers > 0,
        "region": "Московская область",
        "source": "РГИС Московской области",
        "source_id": "rgis_mosreg",
        "count": len(features),
        "layers_ok": ok_layers,
        "intersects_parcel": intersects,
        "note": "Геометрия запрошена на zoom 22: на этом масштабе портал отдаёт точные контуры.",
    }
    return features, analysis_items, summary, warnings


def _lenobl_auth_header() -> str | None:
    """Берём служебный вход портала на время запроса и никуда его не записываем."""
    status, body = _request(LENOBL_CATALOG, timeout=20, prefer_proxy=False)
    if status != 200:
        return None
    try:
        rows = json.loads(body.decode("utf-8"))
    except Exception:
        return None
    if not isinstance(rows, list):
        return None
    for row in rows:
        login = row.get("serviceLogin")
        password = row.get("servicePassword")
        if login and password:
            import base64

            token = base64.b64encode(f"{login}:{password}".encode("utf-8")).decode("ascii")
            return f"Basic {token}"
    return None


def _collect_lenobl(parcel_shp, search_poly, cache_path: str) -> tuple[list, list, dict, list[str]]:
    warnings: list[str] = []
    features: list[dict[str, Any]] = []
    analysis_items: list[dict[str, Any]] = []
    intersects: list[dict[str, Any]] = []
    auth = _lenobl_auth_header()
    if not auth:
        warnings.append("ГИСОГД Ленинградской области: каталог слоёв не отдал доступ к векторным данным.")
        return features, analysis_items, {
            "ok": False,
            "region": "Ленинградская область",
            "source": "ГИСОГД Ленинградской области",
            "source_id": "gisogd_lo",
            "count": 0,
            "intersects_parcel": [],
        }, warnings

    minx, miny, maxx, maxy = search_poly.bounds
    ok_layers = 0

    def fetch_layer(layer: dict[str, str]) -> tuple[dict[str, str], list[dict[str, Any]], str | None]:
        # У этого GeoServer bbox и CQL_FILTER вместе дают ошибку, поэтому охват тоже в CQL.
        cql = (
            "docgd_actuality=true AND "
            f"BBOX(geom,{minx:.6f},{miny:.6f},{maxx:.6f},{maxy:.6f},'EPSG:4326')"
        )
        params = urllib.parse.urlencode(
            {
                "service": "WFS",
                "version": "1.1.0",
                "request": "GetFeature",
                "typeName": layer["code"],
                "outputFormat": "application/json",
                "srsName": "EPSG:4326",
                "maxFeatures": "120",
                "CQL_FILTER": cql,
            }
        )
        status, body = _request(
            f"{LENOBL_WFS}?{params}",
            headers={"Authorization": auth, "Accept": "application/json"},
            timeout=30,
            prefer_proxy=False,
        )
        if status != 200:
            return layer, [], f"HTTP {status}"
        try:
            payload = json.loads(body.decode("utf-8"))
        except Exception:
            return layer, [], "ответ не JSON"
        return layer, payload.get("features") or [], None

    with ThreadPoolExecutor(max_workers=4) as pool:
        futs = [pool.submit(fetch_layer, layer) for layer in LENOBL_LAYERS]
        for fut in as_completed(futs):
            layer, rows, err = fut.result()
            if err:
                warnings.append(f"ГИСОГД Ленинградской области, {layer['title']}: {err}")
                continue
            ok_layers += 1
            _ingest_features(
                raw_features=rows,
                parcel_shp=parcel_shp,
                search_poly=search_poly,
                layer_title=layer["title"],
                layer_group=layer["group"],
                source_id="gisogd_lo",
                source_title="ГИСОГД Ленинградской области",
                source_short="ГИСОГД ЛО",
                layer_description=layer["what"],
                features=features,
                analysis_items=analysis_items,
                intersects=intersects,
            )

    summary = {
        "ok": ok_layers > 0,
        "region": "Ленинградская область",
        "source": "ГИСОГД Ленинградской области",
        "source_id": "gisogd_lo",
        "count": len(features),
        "layers_ok": ok_layers,
        "intersects_parcel": intersects,
        "note": "Векторные слои портала запрашиваются на время проверки. Служебный вход в проект не сохраняется.",
    }
    return features, analysis_items, summary, warnings


def _chel_capabilities(cache_path: str) -> str | None:
    path = _cache_file(cache_path, "chel_wfs_capabilities.xml")
    if os.path.exists(path) and time.time() - os.path.getmtime(path) < 24 * 3600:
        try:
            with open(path, encoding="utf-8") as fh:
                text = fh.read()
            if "<FeatureType" in text or "<wfs:FeatureType" in text or "WGS84BoundingBox" in text:
                return text
        except Exception:
            pass
    status, body = _request(
        f"{CHEL_WFS}?SERVICE=WFS&REQUEST=GetCapabilities&VERSION=1.1.0",
        timeout=40,
        prefer_proxy=True,
        headers={"Accept": "application/xml, text/xml, */*"},
    )
    if status != 200:
        if os.path.exists(path):
            with open(path, encoding="utf-8") as fh:
                return fh.read()
        return None
    text = body.decode("utf-8", "replace")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
    return text


def _chel_layers_for_extent(capabilities: str, search_poly) -> list[dict[str, str]]:
    minx, miny, maxx, maxy = search_poly.bounds
    selected: list[dict[str, str]] = []
    for block in re.findall(r"<FeatureType\b[^>]*>(.*?)</FeatureType>", capabilities, re.S):
        name_m = re.search(r"<Name>([^<]+)</Name>", block)
        low_m = re.search(r"<ows:LowerCorner>([^<]+)</ows:LowerCorner>", block)
        up_m = re.search(r"<ows:UpperCorner>([^<]+)</ows:UpperCorner>", block)
        if not name_m or not low_m or not up_m:
            continue
        name = name_m.group(1)
        kind = next((item for item in CHEL_KINDS if item["needle"] in name), None)
        if kind is None:
            continue
        try:
            lx, ly = [float(v) for v in low_m.group(1).split()]
            ux, uy = [float(v) for v in up_m.group(1).split()]
        except Exception:
            continue
        if ux < minx or lx > maxx or uy < miny or ly > maxy:
            continue
        selected.append(
            {
                "code": name,
                "title": kind["title"],
                "group": kind["group"],
                "what": kind["what"],
            }
        )
    return selected


def _collect_chel(parcel_shp, search_poly, cache_path: str) -> tuple[list, list, dict, list[str]]:
    warnings: list[str] = []
    features: list[dict[str, Any]] = []
    analysis_items: list[dict[str, Any]] = []
    intersects: list[dict[str, Any]] = []
    capabilities = _chel_capabilities(cache_path)
    if not capabilities:
        warnings.append("ГИСОГД Челябинской области: каталог WFS не ответил.")
        return features, analysis_items, {
            "ok": False,
            "region": "Челябинская область",
            "source": "ГИСОГД Челябинской области",
            "source_id": "gisogd_chel",
            "count": 0,
            "intersects_parcel": [],
        }, warnings

    layers = _chel_layers_for_extent(capabilities, search_poly)
    if not layers:
        warnings.append("ГИСОГД Челябинской области: в рамке поиска нет подходящих слоёв муниципалитета.")
    minx, miny, maxx, maxy = search_poly.bounds
    bbox = f"{minx:.6f},{miny:.6f},{maxx:.6f},{maxy:.6f},EPSG:4326"
    ok_layers = 0

    def fetch_layer(layer: dict[str, str]) -> tuple[dict[str, str], list[dict[str, Any]], str | None]:
        params = (
            "service=WFS&version=1.1.0&request=GetFeature"
            f"&typeName={layer['code']}"
            "&outputFormat=application/json&srsName=EPSG:4326"
            "&maxFeatures=150"
            f"&bbox={bbox}"
        )
        status, body = _request(
            f"{CHEL_WFS}?{params}",
            timeout=30,
            prefer_proxy=True,
            headers={"Accept": "application/json"},
        )
        if status != 200:
            return layer, [], f"HTTP {status}"
        try:
            payload = json.loads(body.decode("utf-8"))
        except Exception:
            return layer, [], "ответ не JSON"
        return layer, payload.get("features") or [], None

    with ThreadPoolExecutor(max_workers=4) as pool:
        futs = [pool.submit(fetch_layer, layer) for layer in layers]
        for fut in as_completed(futs):
            layer, rows, err = fut.result()
            if err:
                warnings.append(f"ГИСОГД Челябинской области, {layer['title']}: {err}")
                continue
            ok_layers += 1
            try:
                _ingest_features(
                    raw_features=rows,
                    parcel_shp=parcel_shp,
                    search_poly=search_poly,
                    layer_title=layer["title"],
                    layer_group=layer["group"],
                    source_id="gisogd_chel",
                    source_title="ГИСОГД Челябинской области",
                    source_short="ГИСОГД ЧО",
                    layer_description=layer["what"],
                    features=features,
                    analysis_items=analysis_items,
                    intersects=intersects,
                )
            except Exception:
                logger.exception("Chelyabinsk layer ingest failed: %s", layer["code"])
                warnings.append(f"ГИСОГД Челябинской области, {layer['title']}: не удалось разобрать геометрию.")

    summary = {
        "ok": ok_layers > 0,
        "region": "Челябинская область",
        "source": "ГИСОГД Челябинской области",
        "source_id": "gisogd_chel",
        "count": len(features),
        "layers_ok": ok_layers,
        "intersects_parcel": intersects,
        "note": "Слои выбираются по каталогу WFS и рамке поиска: у каждого муниципалитета свой слой.",
    }
    return features, analysis_items, summary, warnings


def collect_regional(
    *,
    cn: str,
    parcel_shp,
    search_poly,
    cache_path: str,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], list[str]]:
    region = region_for_cn(cn)
    if region is None:
        return [], [], {
            "ok": False,
            "skipped": True,
            "region": None,
            "source": None,
            "count": 0,
            "intersects_parcel": [],
            "note": "Для этого кадастрового округа региональная градостроительная карта пока не подключена.",
        }, []

    parcel_shp = _repair(parcel_shp) or parcel_shp
    search_poly = _repair(search_poly) or search_poly
    prefix = cn.split(":", 1)[0]
    if prefix == "50":
        return _collect_mosreg(parcel_shp, search_poly, cache_path)
    if prefix == "47":
        return _collect_lenobl(parcel_shp, search_poly, cache_path)
    if prefix == "74":
        return _collect_chel(parcel_shp, search_poly, cache_path)
    return [], [], {"ok": False, "count": 0, "intersects_parcel": []}, []
