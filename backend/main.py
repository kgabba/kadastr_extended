"""GeoRisk MVP — анализ ограничений земельного участка по кадастровому номеру."""

from __future__ import annotations

import logging
import os
import re
from collections.abc import Generator
from datetime import date, datetime
from concurrent.futures import ThreadPoolExecutor, TimeoutError as FutureTimeout
from hashlib import md5
from typing import Any

from fastapi import FastAPI, HTTPException, Query
from pydantic import ValidationError
from shapely.geometry import box as shapely_box
from fastapi.middleware.cors import CORSMiddleware
from pyproj import Transformer
from shapely.geometry import box, mapping
from shapely.ops import transform

from pynspd import Nspd, errors as pynspd_errors
from pynspd.schemas import NspdFeature

from extra_sources import collect_extra_sources, extract_cost, update_cost_history
from sources_catalog import catalog_payload

logging.basicConfig(level=logging.INFO)
logger = logging.getLogger("georisk")

CN_PATTERN = re.compile(r"^\d+:\d+:[\d:]+$")
BUFFER_HALF_M = 1000
CACHE_PATH = os.environ.get("NSPD_CACHE_PATH", "/cache")


def _env_nonempty(name: str) -> str | None:
    value = os.environ.get(name)
    if value is None:
        return None
    value = value.strip()
    return value or None


def nspd_proxy_enabled() -> bool:
    return _env_nonempty("PYNSPD_CLIENT_PROXY") is not None


def make_nspd_client() -> Nspd:
    """Клиент НСПД: пустой PYNSPD_CLIENT_PROXY не передаём в httpx."""
    for key in (
        "PYNSPD_CLIENT_PROXY",
        "PYNSPD_CLIENT_RETRY_ON_BLOCKED_IP",
        "PYNSPD_CLIENT_DNS_RESOLVE",
    ):
        if key in os.environ and not str(os.environ.get(key) or "").strip():
            os.environ.pop(key, None)

    proxy = _env_nonempty("PYNSPD_CLIENT_PROXY")
    retry_blocked_raw = _env_nonempty("PYNSPD_CLIENT_RETRY_ON_BLOCKED_IP")
    # Для ротационного прокси при 403 имеет смысл повторять запрос: шлюз выдаст другой IP.
    retry_blocked = (
        retry_blocked_raw.lower() in ("1", "true", "yes")
        if retry_blocked_raw is not None
        else bool(proxy)
    )
    dns_resolve_raw = _env_nonempty("PYNSPD_CLIENT_DNS_RESOLVE")
    dns_resolve = bool(dns_resolve_raw and dns_resolve_raw.lower() in ("1", "true", "yes"))

    if proxy:
        logger.info("NSPD client uses proxy, retry_on_blocked_ip=%s", retry_blocked)

    return Nspd(
        cache_folder_path=CACHE_PATH,
        client_timeout=45,
        client_retries=5,
        client_proxy=proxy,
        client_retry_on_blocked_ip=retry_blocked,
        client_dns_resolve=dns_resolve,
    )

# (layer_title, layer_group) — точные названия из pynspd autogen
SEARCH_LAYERS: list[tuple[str, str]] = [
    ("ЗОУИТ объектов культурного наследия", "zouit"),
    ("ЗОУИТ объектов энергетики, связи, транспорта", "zouit"),
    ("ЗОУИТ природных территорий", "zouit"),
    ("ЗОУИТ охраняемых объектов и безопасности", "zouit"),
    ("Иные ЗОУИТ", "zouit"),
    ("Территории объектов культурного наследия", "okn"),
    ("Особо охраняемые природные территории ", "oopt"),
    ("Подтопление", "flood"),
    ("Затопление", "flood"),
]

OTHER_ZOUIT_TITLE = "Иные ЗОУИТ"
ZOUIT_POPUP_FIELDS = ("type_boundary_value", "type_zone")
# Коды зон вроде 50:00-6.2453 — не в текст сводки
ZONE_CODE_LABEL_RE = re.compile(r"^\d{2}:\d{2}[-.]")
CN_IN_TEXT_RE = re.compile(r"\d+:\d+:[\d:]+")
RELATED_LOOKUP_LIMIT = 20

# Вкладки НСПД из nspd-mcp get_feature_details
FEATURE_TABS: list[tuple[str, str]] = [
    ("land_parts", "Части ЗУ"),
    ("land_links", "Связанные ЗУ"),
    ("permission_type", "Виды разрешенного использования"),
    ("composition_land", "Состав ЕЗП"),
    ("build_parts", "Части ОКС"),
    ("objects", "Объекты"),
]

# Объекты недвижимости внутри контура участка
RELATED_CONTOUR_LAYERS: list[tuple[str, str]] = [
    ("Здания", "building"),
    ("Сооружения", "structure"),
    ("Объекты незавершенного строительства", "construction"),
]

app = FastAPI(title="GeoRisk API", version="0.1.0")

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["*"],
    allow_headers=["*"],
)


def normalize_cn(raw: str) -> str:
    cn = raw.strip().replace(" ", "")
    if not CN_PATTERN.match(cn):
        raise HTTPException(
            status_code=400,
            detail="Некорректный кадастровый номер. Формат: XX:XX:XXXXXXX:XXXX",
        )
    return cn


def utm_epsg(lon: float, lat: float) -> int:
    zone = int((lon + 180) / 6) + 1
    if lat >= 0:
        return 32600 + zone
    return 32700 + zone


def square_buffer_wgs84(parcel_geom, half_side_m: float = BUFFER_HALF_M):
    """Квадрат ±half_side_m от центроида участка в метрах (UTM)."""
    centroid = parcel_geom.centroid
    lon, lat = centroid.x, centroid.y
    epsg = utm_epsg(lon, lat)
    to_utm = Transformer.from_crs("EPSG:4326", f"EPSG:{epsg}", always_xy=True)
    to_wgs = Transformer.from_crs(f"EPSG:{epsg}", "EPSG:4326", always_xy=True)
    cx, cy = to_utm.transform(lon, lat)
    square_utm = box(cx - half_side_m, cy - half_side_m, cx + half_side_m, cy + half_side_m)
    return transform(to_wgs.transform, square_utm)


def json_safe_value(value: Any) -> Any:
    if isinstance(value, datetime):
        return value.isoformat()
    if isinstance(value, date):
        return value.isoformat()
    if isinstance(value, dict):
        return {str(k): json_safe_value(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [json_safe_value(v) for v in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    return str(value)


def build_details_ru(feat, layer_title: str) -> dict[str, Any]:
    """Полный словарь атрибутов: карточка НСПД + служебные поля."""
    props = feat.properties
    result: dict[str, Any] = {}

    service_fields: list[tuple[str, Any]] = [
        ("Слой", layer_title),
        ("Категория", props.category_name),
        ("Метка", props.label),
        ("Описание", props.descr),
    ]
    for key, val in service_fields:
        if val is not None and str(val).strip() != "":
            result[key] = json_safe_value(val)

    human: dict[str, Any] = {}
    try:
        human = props.cast().options.model_dump_human_readable()
    except Exception:
        pass
    for key, val in human.items():
        if val is not None and val != "":
            result[key] = json_safe_value(val)

    try:
        raw = props.options.model_dump()
    except Exception:
        raw = {}
    for key, val in raw.items():
        if val is None or val == "":
            continue
        if key not in result:
            result[key] = json_safe_value(val)

    return result


def extract_type_zone(feat) -> str | None:
    """Значение type_zone для сводки (без кодов вида 50:00-6.2453)."""
    val: Any = None
    try:
        val = feat.properties.options.model_dump().get("type_zone")
    except Exception:
        pass
    if val is not None and str(val).strip() and not ZONE_CODE_LABEL_RE.match(str(val).strip()):
        return str(val).strip()
    for label, v in build_zouit_popup_details(feat).items():
        if v is None or v == "":
            continue
        key_lower = label.lower()
        if "type_zone" in key_lower or "тип зоны" in key_lower:
            s = str(v).strip()
            if s and not ZONE_CODE_LABEL_RE.match(s):
                return s
    return None


def map_layer_key(layer_title: str, layer_group: str) -> str:
    """Ключ слоя на карте и в легенде — точное название слоя НСПД."""
    return layer_title


def build_zouit_popup_details(feat) -> dict[str, Any]:
    """Для popup на карте по ЗОУИТ — только type_boundary_value и type_zone."""
    result: dict[str, Any] = {}
    try:
        opts = feat.properties.cast().options
        raw = opts.model_dump()
        hr = opts.model_dump_human_readable()
        hr_by_value = {str(v): k for k, v in hr.items() if v is not None}
        for field_name in ZOUIT_POPUP_FIELDS:
            val = raw.get(field_name)
            if val is None or val == "":
                continue
            label = field_name
            field_info = type(opts).model_fields.get(field_name)
            if field_info is not None and getattr(field_info, "description", None):
                label = field_info.description
            elif str(val) in hr_by_value:
                label = hr_by_value[str(val)]
            result[label] = json_safe_value(val)
    except Exception:
        try:
            raw = feat.properties.options.model_dump()
            for field_name in ZOUIT_POPUP_FIELDS:
                val = raw.get(field_name)
                if val is not None and val != "":
                    result[field_name] = json_safe_value(val)
        except Exception:
            pass
    return result


def build_popup_details(feat, layer_group: str, layer_title: str) -> dict[str, Any]:
    if layer_group == "zouit":
        return build_zouit_popup_details(feat)
    return build_details_ru(feat, layer_title)


def display_name(feat, layer_title: str) -> str:
    title = feat.properties.get_title()
    if title:
        return str(title)
    label = feat.properties.label
    if label:
        return str(label)
    descr = feat.properties.descr
    if descr:
        return str(descr)
    return layer_title


def safe_search_in_contour_iter(nspd: Nspd, countour, layer_def) -> Generator[Any, None, None]:
    """Поиск в контуре без падения, если геометрия не совпадает с типом слоя в pynspd."""
    category_id = layer_def.layer_meta.category_id
    xmin, ymin, xmax, ymax = countour.bounds
    seen_hashes: set[str] = set()

    def split_extent(x0: float, y0: float, x1: float, y1: float):
        midx = (x1 + x0) / 2
        midy = (y1 + y0) / 2
        yield x0, y0, midx, midy
        yield midx, midy, x1, y1
        yield midx, y0, x1, midy
        yield x0, midy, midx, y1

    def yield_from_tile(x0: float, y0: float, x1: float, y1: float) -> None:
        tile = shapely_box(x0, y0, x1, y1)
        raw_features = nspd._search_in_contour(tile, category_id)
        if not raw_features:
            return
        for nspd_feat in raw_features:
            try:
                feat = nspd_feat.cast(layer_def)
            except ValidationError:
                feat = nspd_feat
            cache_id = md5(feat.model_dump_json().encode()).hexdigest()
            if cache_id in seen_hashes:
                continue
            seen_hashes.add(cache_id)
            yield feat

    def iter_tile(x0: float, y0: float, x1: float, y1: float) -> Generator[Any, None, None]:
        try:
            yield from yield_from_tile(x0, y0, x1, y1)
        except pynspd_errors.TooBigContour:
            for sx0, sy0, sx1, sy1 in split_extent(x0, y0, x1, y1):
                yield from iter_tile(sx0, sy0, sx1, sy1)

    yield from iter_tile(xmin, ymin, xmax, ymax)


def clip_to_extent(geom, extent):
    """Обрезка геометрии по рамке поиска."""
    clipped = geom.intersection(extent)
    if clipped.is_empty:
        return None
    if not clipped.is_valid:
        clipped = clipped.buffer(0)
        if clipped.is_empty:
            return None
    return clipped


def feature_to_geojson(geom_shp, properties: dict[str, Any]) -> dict[str, Any]:
    return {
        "type": "Feature",
        "geometry": mapping(geom_shp),
        "properties": properties,
    }


def layer_title_of(feat, fallback: str) -> str:
    name = getattr(getattr(feat, "properties", None), "category_name", None)
    if name:
        return str(name)
    return fallback


def feature_card(feat, cadastral_number: str) -> dict[str, Any]:
    """Карточка объекта: как get_feature_by_cn в nspd-mcp."""
    layer_title = layer_title_of(feat, "Объект недвижимости")
    raw: dict[str, Any] = {}
    human: dict[str, Any] = {}
    try:
        raw = json_safe_value(feat.properties.options.model_dump())
    except Exception:
        pass
    try:
        human = json_safe_value(feat.properties.cast().options.model_dump_human_readable())
    except Exception:
        human = raw
    details = build_details_ru(feat, layer_title)
    address = details.get("Адрес") or details.get("readable_address")
    area = details.get("Площадь") or details.get("Площадь уточненная (кв. м)") or details.get("area")
    return {
        "cadastral_number": cadastral_number,
        "layer_title": layer_title,
        "display_name": display_name(feat, layer_title),
        "address": address,
        "area": area,
        "category": feat.properties.category_name,
        "geometry_type": getattr(getattr(feat, "geometry", None), "type", None),
        "details_ru": details,
        "raw_properties": raw,
        "raw_human_readable": human,
    }


def collect_feature_tabs(nspd: Nspd, feat, warnings: list[str]) -> dict[str, Any]:
    tabs: dict[str, Any] = {}
    for key, title in FEATURE_TABS:
        try:
            data = nspd.get_tab_data(feat, title)
            count = len(data) if isinstance(data, (list, dict)) else (0 if data is None else 1)
            tabs[key] = {
                "tab_name": key,
                "tab_title": title,
                "found": data is not None,
                "data": json_safe_value(data),
                "total_count": count,
            }
        except (
            pynspd_errors.BlockedIP,
            pynspd_errors.TooManyRequests,
            pynspd_errors.PynspdServerError,
        ) as e:
            warnings.append(f"Вкладка «{title}»: ошибка НСПД ({type(e).__name__}).")
            tabs[key] = {
                "tab_name": key,
                "tab_title": title,
                "found": False,
                "data": None,
                "total_count": 0,
            }
        except Exception as e:
            logger.warning("Tab %s failed: %s", title, e)
            warnings.append(f"Вкладка «{title}»: {e}")
            tabs[key] = {
                "tab_name": key,
                "tab_title": title,
                "found": False,
                "data": None,
                "total_count": 0,
            }
    return tabs


def extract_related_cns(tabs: dict[str, Any], origin_cn: str) -> list[str]:
    found: list[str] = []
    seen = {origin_cn}

    def walk(value: Any) -> None:
        if value is None:
            return
        if isinstance(value, str):
            for match in CN_IN_TEXT_RE.findall(value):
                if match not in seen:
                    seen.add(match)
                    found.append(match)
            return
        if isinstance(value, dict):
            for item in value.values():
                walk(item)
            return
        if isinstance(value, (list, tuple)):
            for item in value:
                walk(item)

    for tab in tabs.values():
        walk(tab.get("data"))
    return found[:RELATED_LOOKUP_LIMIT]


def lookup_related_by_cn(nspd: Nspd, cns: list[str], warnings: list[str]) -> list[dict[str, Any]]:
    related: list[dict[str, Any]] = []
    for related_cn in cns:
        try:
            feat = nspd.find(related_cn)
        except Exception as e:
            logger.warning("Related CN %s lookup failed: %s", related_cn, e)
            warnings.append(f"Связанный объект {related_cn}: не удалось получить карточку.")
            related.append({"cadastral_number": related_cn, "found": False})
            continue
        if feat is None:
            related.append({"cadastral_number": related_cn, "found": False})
            continue
        card = feature_card(feat, related_cn)
        geom = None
        try:
            shp = feat.geometry.to_shape() if feat.geometry else None
            if shp is not None and not shp.is_empty:
                geom = mapping(shp)
        except Exception:
            geom = None
        related.append({"found": True, "geometry": geom, **card})
    return related


def search_hits_by_cn(nspd: Nspd, cn: str, warnings: list[str]) -> list[dict[str, Any]]:
    hits: list[dict[str, Any]] = []
    try:
        features = nspd.search(cn) or []
    except Exception as e:
        logger.warning("search(%s) failed: %s", cn, e)
        warnings.append("Поиск объектов по кадастровому номеру не выполнен.")
        return hits
    for feat in features:
        try:
            hits.append(feature_card(feat, cn))
        except Exception as e:
            logger.debug("Skip search hit: %s", e)
    return hits


def collect_related_in_contour(
    nspd: Nspd,
    parcel_shp,
    features: list[dict[str, Any]],
    warnings: list[str],
) -> list[dict[str, Any]]:
    related: list[dict[str, Any]] = []
    seen: set[str] = set()
    for layer_title, layer_group in RELATED_CONTOUR_LAYERS:
        try:
            layer_def = NspdFeature.by_title(layer_title)
        except Exception as e:
            warnings.append(f"Слой «{layer_title}» недоступен: {e}")
            continue
        try:
            iterator = safe_search_in_contour_iter(nspd, parcel_shp, layer_def)
        except Exception as e:
            logger.warning("Contour search %s failed: %s", layer_title, e)
            warnings.append(f"Слой «{layer_title}»: объекты в контуре участка не получены.")
            continue
        for feat in iterator:
            try:
                geom = feat.geometry.to_shape()
            except Exception:
                continue
            if geom.is_empty or not parcel_shp.intersects(geom):
                continue
            card = feature_card(feat, str(getattr(feat.properties, "label", "") or ""))
            cn_guess = None
            details = card.get("details_ru") or {}
            for key in ("Кадастровый номер", "cad_num", "cad_number"):
                if details.get(key):
                    cn_guess = str(details[key])
                    break
            uniq = cn_guess or card["display_name"]
            if uniq in seen:
                continue
            seen.add(uniq)
            related.append({"found": True, "source": "contour", **card})
            features.append(
                feature_to_geojson(
                    geom,
                    {
                        "feature_type": "related",
                        "layer_title": layer_title,
                        "layer_group": layer_group,
                        "map_layer": layer_title,
                        "display_name": cn_guess or card["display_name"],
                        "details_ru": card["details_ru"],
                        "source_id": "nspd",
                        "source_title": "НСПД",
                        "layer_description": "Объект недвижимости внутри контура участка.",
                        "intersects_parcel": True,
                    },
                )
            )
    return related


def parcel_feature(zu, cn: str, parcel_shp) -> dict[str, Any]:
    layer_title = layer_title_of(zu, "Земельные участки из ЕГРН")
    return feature_to_geojson(
        parcel_shp,
        {
            "feature_type": "parcel",
            "layer_title": layer_title,
            "layer_group": "parcel",
            "map_layer": "parcel",
            "display_name": cn,
            "details_ru": build_details_ru(zu, layer_title),
            "source_id": "nspd",
            "source_title": "НСПД",
            "layer_description": "Контур проверяемого участка из публичной кадастровой карты.",
            "intersects_parcel": True,
        },
    )


def extent_feature(search_poly) -> dict[str, Any]:
    minx, miny, maxx, maxy = search_poly.bounds
    return feature_to_geojson(
        search_poly,
        {
            "feature_type": "extent",
            "layer_title": "Рамка поиска",
            "layer_group": "extent",
            "display_name": f"Область поиска ±{BUFFER_HALF_M} м",
            "details_ru": {
                "Размер буфера": f"{BUFFER_HALF_M} м от центра участка",
                "Границы (WGS84)": f"{minx:.6f}, {miny:.6f} — {maxx:.6f}, {maxy:.6f}",
            },
            "intersects_parcel": False,
        },
    )


def analyze_parcel(cn: str) -> dict[str, Any]:
    warnings: list[str] = []
    features: list[dict[str, Any]] = []
    seen: set[tuple[str, str]] = set()
    analysis_items: list[dict[str, Any]] = []

    os.makedirs(CACHE_PATH, exist_ok=True)

    try:
        nspd_ctx = make_nspd_client()
    except Exception as e:
        logger.exception("NSPD client init failed")
        raise HTTPException(
            status_code=503,
            detail="Сервис карт временно недоступен. Повторите позже.",
        ) from e

    with nspd_ctx as nspd:
        try:
            zu = nspd.find_landplot(cn)
            if zu is None:
                zu = nspd.find(cn)
        except (
            pynspd_errors.BlockedIP,
            pynspd_errors.TooManyRequests,
            pynspd_errors.PynspdServerError,
        ) as e:
            logger.warning("NSPD error on find: %s", e)
            raise HTTPException(
                status_code=503,
                detail="Сервис карт временно недоступен. Повторите позже.",
            ) from e

        if zu is None:
            raise HTTPException(
                status_code=404,
                detail=f"Объект с кадастровым номером {cn} не найден на НСПД.",
            )

        parcel_shp = zu.geometry.to_shape()
        if parcel_shp.is_empty:
            raise HTTPException(status_code=422, detail="У объекта отсутствует геометрия.")

        features.append(parcel_feature(zu, cn, parcel_shp))
        object_card = feature_card(zu, cn)
        search_poly = square_buffer_wgs84(parcel_shp)
        minx, miny, maxx, maxy = search_poly.bounds
        extent_feat = extent_feature(search_poly)
        extra_warnings: list[str] = []
        extra_pool = ThreadPoolExecutor(max_workers=1)
        extra_future = extra_pool.submit(
            collect_extra_sources,
            cn=cn,
            parcel_shp=parcel_shp,
            search_poly=search_poly,
            object_card=object_card,
            cache_path=CACHE_PATH,
            warnings=extra_warnings,
        )
        search_hits = search_hits_by_cn(nspd, cn, warnings)
        tabs = collect_feature_tabs(nspd, zu, warnings)
        related_cns = extract_related_cns(tabs, cn)
        related_by_cn = lookup_related_by_cn(nspd, related_cns, warnings)
        related_in_contour = collect_related_in_contour(nspd, parcel_shp, features, warnings)
        for item in related_by_cn:
            geom = item.get("geometry")
            if not geom:
                continue
            features.append(
                {
                    "type": "Feature",
                    "geometry": geom,
                    "properties": {
                        "feature_type": "related",
                        "layer_title": item.get("layer_title") or "Связанный объект",
                        "layer_group": "related",
                        "map_layer": item.get("layer_title") or "Связанный объект",
                        "display_name": item.get("cadastral_number") or item.get("display_name"),
                        "details_ru": item.get("details_ru") or {},
                        "source_id": "nspd",
                        "source_title": "НСПД",
                        "layer_description": "Связанный объект недвижимости по кадастровому номеру.",
                        "intersects_parcel": True,
                    },
                }
            )
        for layer_title, layer_group in SEARCH_LAYERS:
            try:
                layer_def = NspdFeature.by_title(layer_title)
            except Exception as e:
                warnings.append(f"Слой «{layer_title}» недоступен: {e}")
                continue

            try:
                iterator = safe_search_in_contour_iter(nspd, search_poly, layer_def)
            except pynspd_errors.TooBigContour:
                warnings.append(f"Слой «{layer_title}»: слишком большая область поиска.")
                continue
            except (
                pynspd_errors.BlockedIP,
                pynspd_errors.TooManyRequests,
                pynspd_errors.PynspdServerError,
            ) as e:
                warnings.append(f"Слой «{layer_title}»: ошибка НСПД ({type(e).__name__}).")
                continue
            except ValidationError as e:
                logger.warning("Layer %s validation: %s", layer_title, e)
                warnings.append(
                    f"Слой «{layer_title}»: часть объектов пропущена (несовпадение геометрии)."
                )
                continue
            except Exception as e:
                logger.exception("Layer %s failed", layer_title)
                warnings.append(f"Слой «{layer_title}»: {e}")
                continue

            for feat in iterator:
                try:
                    feat_id = str(getattr(feat, "id", "") or "")
                    key = (feat_id, layer_title)
                    if key in seen:
                        continue
                    seen.add(key)

                    zone_shp = feat.geometry.to_shape()
                except (ValidationError, Exception) as e:
                    logger.debug("Skip feature in %s: %s", layer_title, e)
                    continue

                if zone_shp.is_empty:
                    continue

                intersects = parcel_shp.intersects(zone_shp)
                clipped = clip_to_extent(zone_shp, search_poly)
                if clipped is None:
                    continue

                name = display_name(feat, layer_title)
                popup_details = build_popup_details(feat, layer_group, layer_title)
                full_details = build_details_ru(feat, layer_title)
                props = {
                    "feature_type": "zone",
                    "layer_title": layer_title,
                    "layer_group": layer_group,
                    "map_layer": map_layer_key(layer_title, layer_group),
                    "display_name": name,
                    "details_popup": popup_details,
                    "details_ru": full_details,
                    "source_id": "nspd",
                    "source_title": "НСПД",
                    "layer_description": "Зона или ограничение с публичной карты НСПД.",
                    "intersects_parcel": intersects,
                }
                features.append(feature_to_geojson(clipped, props))

                if intersects:
                    analysis_items.append(
                        {
                            "layer_title": layer_title,
                            "layer_group": layer_group,
                            "display_name": name,
                            "type_zone": extract_type_zone(feat),
                            "details_ru": full_details,
                        }
                    )

        features.append(extent_feat)

        try:
            extra = extra_future.result(timeout=140)
        except FutureTimeout:
            logger.warning("Extra sources timed out")
            extra_warnings.append("Дополнительные источники: часть ответов не успела прийти вовремя.")
            extra = {"features": [], "analysis_items": [], "catalog": catalog_payload()}
        except Exception as e:
            logger.exception("Extra sources failed")
            extra_warnings.append(f"Дополнительные источники: {e or type(e).__name__}")
            extra = {"features": [], "analysis_items": [], "catalog": catalog_payload()}
        finally:
            extra_pool.shutdown(wait=False)
        if not extra.get("cost"):
            cost = extract_cost(object_card)
            history = update_cost_history(CACHE_PATH, cn, cost)
            cost["history"] = history
            cost["history_count"] = len(history)
            extra["cost"] = cost
        warnings.extend(extra_warnings)

    features.extend(extra.get("features") or [])
    analysis_items.extend(extra.get("analysis_items") or [])

    unique_type_zones: list[str] = []
    for item in analysis_items:
        tz = item.get("type_zone")
        if tz and tz not in unique_type_zones:
            unique_type_zones.append(tz)

    if unique_type_zones:
        summary = "Внимание! Участок пересекает: " + "; ".join(unique_type_zones)
        has_restrictions = True
    elif analysis_items:
        summary = "Внимание! Участок пересекает зоны (подробности ниже)"
        has_restrictions = True
    else:
        summary = "Явных ограничений на участке не обнаружено"
        has_restrictions = False

    forestry = (extra.get("fgis") or {}).get("forestry") or []
    if forestry:
        names = []
        for hit in forestry:
            label = f"{hit.get('layer_title')}: {hit.get('display_name')}"
            if label not in names:
                names.append(label)
        if names:
            summary = summary + ". Лесной реестр: " + "; ".join(names)

    regional_hits = (extra.get("regional") or {}).get("intersects_parcel") or []
    if regional_hits:
        names = []
        for hit in regional_hits:
            label = f"{hit.get('layer_title')}: {hit.get('display_name')}"
            if label not in names:
                names.append(label)
        source_title = (extra.get("regional") or {}).get("source") or "Региональная карта"
        if names:
            summary = summary + f". {source_title}: " + "; ".join(names[:8])

    return {
        "cadastral_number": cn,
        "warnings": warnings,
        "search_extent": {
            "half_side_m": BUFFER_HALF_M,
            "bbox": [minx, miny, maxx, maxy],
        },
        "object": {
            "card": object_card,
            "search_hits": search_hits,
            "tabs": tabs,
            "related_by_cn": related_by_cn,
            "related_in_contour": related_in_contour,
        },
        "cost": extra.get("cost"),
        "osm": extra.get("osm"),
        "fgis": extra.get("fgis"),
        "dem": extra.get("dem"),
        "regional": extra.get("regional"),
        "sources": extra.get("catalog") or catalog_payload(),
        "analysis": {
            "has_restrictions": has_restrictions,
            "items": analysis_items,
            "summary": summary,
        },
        "geojson": {
            "type": "FeatureCollection",
            "features": features,
        },
    }


@app.get("/health")
@app.get("/api/health")
def health():
    return {"status": "ok", "nspd_proxy": nspd_proxy_enabled()}


@app.get("/api/sources")
def api_sources():
    return catalog_payload()


@app.get("/api/analyze")
def api_analyze(cn: str = Query(..., description="Кадастровый номер")):
    normalized = normalize_cn(cn)
    return analyze_parcel(normalized)
