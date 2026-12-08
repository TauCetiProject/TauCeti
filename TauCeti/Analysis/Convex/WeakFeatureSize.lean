/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Reach
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Hull

/-!
# Critical points of the distance function and the weak feature size

Let `K` be a subset of a real seminormed space. A point `x` is a critical point of the distance
function to `K` if it lies outside `K` and in the convex hull of its nearest points in `K`. The
weak feature size of `K` is the infimum, in `ℝ≥0∞`, of the distances `Metric.infDist x K` over the
critical points `x`, so it is `⊤` when there are none (K. Grove, *Critical point theory for
distance functions*, Proc. Sympos. Pure Math. 54, Part 3, 1993; S. Y. Oudot, *Persistence Theory:
From Quiver Representations to Data Analysis*, AMS Mathematical Surveys and Monographs 209, 2015,
Chapter 4, p. 75).

## Main definitions

* `TauCeti.IsDistCritical K x`: `x` is a critical point of the distance function to `K`.
* `TauCeti.wfs K`: the weak feature size of `K`, in `ℝ≥0∞`.

## Main results

* `TauCeti.IsDistCritical.nontrivial`: a critical point has two distinct nearest points.
* `TauCeti.IsDistCritical.infDist_pos`: in a normed space, a critical point lies at positive
  distance from the set.
* `TauCeti.not_isDistCritical_of_convex`, `TauCeti.wfs_eq_top_of_convex`: a convex set has no
  critical points, so its weak feature size is `⊤`.
* `TauCeti.wfs_eq_top_iff`: the weak feature size is `⊤` exactly when there are no critical
  points.
* `TauCeti.reach_le_wfs`: the reach is at most the weak feature size.

The definitions are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Geometry/Reach.lean`.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {x : E}

/-- A critical point of the distance function to `K`: a point outside `K` in the convex hull of
its nearest points in `K`. -/
def IsDistCritical (K : Set E) (x : E) : Prop :=
  x ∉ K ∧ x ∈ convexHull ℝ (nearestPoints K x)

/-- A point is critical for the distance function to `K` if and only if it lies outside `K` and in
the convex hull of its nearest points in `K`. -/
theorem isDistCritical_iff :
    IsDistCritical K x ↔ x ∉ K ∧ x ∈ convexHull ℝ (nearestPoints K x) :=
  Iff.rfl

/-- A critical point of the distance function to `K` lies outside `K`. -/
theorem IsDistCritical.notMem (h : IsDistCritical K x) : x ∉ K :=
  (isDistCritical_iff.1 h).1

/-- A critical point of the distance function to `K` lies in the convex hull of its nearest points
in `K`. -/
theorem IsDistCritical.mem_convexHull (h : IsDistCritical K x) :
    x ∈ convexHull ℝ (nearestPoints K x) :=
  (isDistCritical_iff.1 h).2

/-- A point whose nearest points in `K` are all equal is not critical: it would be that nearest
point, which lies in `K`. -/
theorem not_isDistCritical_of_subsingleton (h : (nearestPoints K x).Subsingleton) :
    ¬ IsDistCritical K x := fun hx ↦
  hx.notMem <| nearestPoints_subset K x <| by
    simpa only [h.convex.convexHull_eq] using hx.mem_convexHull

/-- A critical point of the distance function to `K` has two distinct nearest points in `K`. -/
theorem IsDistCritical.nontrivial (h : IsDistCritical K x) : (nearestPoints K x).Nontrivial :=
  not_subsingleton_iff.1 fun hs ↦ not_isDistCritical_of_subsingleton hs h

/-- The distance function to a convex set has no critical points. -/
theorem not_isDistCritical_of_convex (hK : Convex ℝ K) (x : E) : ¬ IsDistCritical K x := fun hx ↦
  hx.notMem (convexHull_min (nearestPoints_subset K x) hK hx.mem_convexHull)

/-- The weak feature size of `K`: the infimum, in `ℝ≥0∞`, of the distances to `K` of the critical
points of the distance function to `K`. It is `⊤` when there are no critical points. -/
def wfs (K : Set E) : ℝ≥0∞ :=
  ⨅ (x : E) (_ : IsDistCritical K x), ENNReal.ofReal (infDist x K)

/-- Unfolding `wfs`. -/
theorem wfs_def (K : Set E) :
    wfs K = ⨅ (x : E) (_ : IsDistCritical K x), ENNReal.ofReal (infDist x K) :=
  (rfl)

/-- The weak feature size of `K` is at most the distance to `K` of each critical point. -/
theorem wfs_le_ofReal_infDist (h : IsDistCritical K x) : wfs K ≤ ENNReal.ofReal (infDist x K) := by
  rw [wfs_def]
  exact iInf₂_le (f := fun y (_ : IsDistCritical K y) ↦ ENNReal.ofReal (infDist y K)) x h

/-- A bound `c` is at most the weak feature size of `K` if and only if every critical point lies
at distance at least `c` from `K`. -/
theorem le_wfs_iff {c : ℝ≥0∞} :
    c ≤ wfs K ↔ ∀ x, IsDistCritical K x → c ≤ ENNReal.ofReal (infDist x K) := by
  rw [wfs_def, le_iInf₂_iff]

/-- The weak feature size of `K` is `⊤` if and only if the distance function to `K` has no
critical points. -/
theorem wfs_eq_top_iff : wfs K = ⊤ ↔ ∀ x, ¬ IsDistCritical K x := by
  rw [← top_le_iff, le_wfs_iff]
  exact forall_congr' fun x ↦ ⟨fun h hx ↦ ENNReal.ofReal_ne_top (top_le_iff.1 (h hx)),
    fun h hx ↦ (h hx).elim⟩

/-- The weak feature size of a convex set is `⊤`. -/
theorem wfs_eq_top_of_convex (hK : Convex ℝ K) : wfs K = ⊤ :=
  wfs_eq_top_iff.2 (not_isDistCritical_of_convex hK)

/-- The weak feature size of the empty set is `⊤`. -/
@[simp]
theorem wfs_empty : wfs (∅ : Set E) = ⊤ :=
  wfs_eq_top_of_convex convex_empty

/-- **The reach bounds the weak feature size**: the reach of a set is at most its weak feature
size, since a critical point of the distance function has two distinct nearest points. -/
theorem reach_le_wfs (K : Set E) : reach K ≤ wfs K :=
  le_wfs_iff.2 fun _ hx ↦ reach_le_ofReal_infDist_of_nontrivial hx.nontrivial

end Seminormed

/-- In a normed space, a critical point of the distance function to `K` lies at positive distance
from `K`. -/
theorem IsDistCritical.infDist_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x : E} (h : IsDistCritical K x) : 0 < infDist x K := by
  obtain ⟨y, hy⟩ := h.nontrivial.nonempty
  obtain ⟨hyK, hxy⟩ := mem_nearestPoints_iff.1 hy
  exact hxy ▸ dist_pos.2 fun hxy' ↦ h.notMem (hxy' ▸ hyK)

end TauCeti
