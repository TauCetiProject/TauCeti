/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Fill distance

The fill distance `fillDistance domain centres` takes the supremum of `Metric.infEDist`
over the domain. The bound lemmas `infEDist_le_fillDistance` and `fillDistance_le_iff`
relate it to pointwise distances. Taking the closure of the centres preserves the fill
distance (`fillDistance_closure_right`). The fill distance is zero exactly when the closure of
the centres contains the domain (`fillDistance_eq_zero_iff`). Each point of the domain is within
the fill distance of some centre when the centres form a compact set of finite fill distance
(`IsCompact.exists_mem_dist_le_toReal_fillDistance`).

## References

* H. Wendland, *Scattered Data Approximation*, Definition 1.4.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {α : Type*} [PseudoEMetricSpace α]

/-- The fill distance from `domain` to `centres` is the supremum over `domain`
of the infimal extended distance to `centres` (Wendland, Definition 1.4). -/
noncomputable def fillDistance (domain centres : Set α) : ℝ≥0∞ :=
  ⨆ x ∈ domain, Metric.infEDist x centres

/-- The defining supremum for `fillDistance`. Use this equation explicitly so that
`simp` can apply the fill-distance normal forms without unfolding the definition. -/
theorem fillDistance_def (domain centres : Set α) :
    fillDistance domain centres = ⨆ x ∈ domain, Metric.infEDist x centres := by
  rw [fillDistance]

/-- The point-to-set extended distance at a point in the domain is at most the fill distance. -/
theorem infEDist_le_fillDistance {domain centres : Set α} {x : α} (hx : x ∈ domain) :
    Metric.infEDist x centres ≤ fillDistance domain centres :=
  le_iSup₂ (f := fun y (_ : y ∈ domain) => Metric.infEDist y centres) x hx

-- Not `@[simp]`: rewriting all fill-distance bounds into pointwise estimates would lose
-- the fill-distance form even when no pointwise estimate is needed.
/-- A fill-distance bound is equivalent to the same pointwise bound throughout the domain. -/
theorem fillDistance_le_iff {domain centres : Set α} {r : ℝ≥0∞} :
    fillDistance domain centres ≤ r ↔ ∀ x ∈ domain, Metric.infEDist x centres ≤ r :=
  iSup₂_le_iff

/-- Enlarging the domain cannot decrease the fill distance. -/
theorem fillDistance_monotone_left {centres : Set α} :
    Monotone fun domain => fillDistance domain centres :=
  fun _ _ h => fillDistance_le_iff.mpr fun _ hx => infEDist_le_fillDistance (h hx)

/-- Adding centres cannot increase the fill distance. -/
theorem fillDistance_antitone_right {domain : Set α} :
    Antitone fun centres => fillDistance domain centres :=
  fun _ _ h => fillDistance_le_iff.mpr fun _ hx =>
    (Metric.infEDist_anti h).trans (infEDist_le_fillDistance hx)

/-- The fill distance is zero on an empty domain. -/
@[simp]
theorem fillDistance_empty_left {centres : Set α} : fillDistance ∅ centres = 0 :=
  nonpos_iff_eq_zero.mp (fillDistance_le_iff.mpr fun _ hx => (Set.notMem_empty _ hx).elim)

/-- The fill distance on a nonempty `domain` is infinite when the set of centres is empty. -/
@[simp]
theorem fillDistance_empty_right {domain : Set α} (h : domain.Nonempty) :
    fillDistance domain ∅ = ∞ := by
  obtain ⟨x, hx⟩ := h
  have hxle : Metric.infEDist x ∅ ≤ fillDistance domain ∅ := infEDist_le_fillDistance hx
  rw [Metric.infEDist_empty] at hxle
  exact top_le_iff.mp hxle

/-- Taking the closure of the centres does not change the fill distance. -/
@[simp]
theorem fillDistance_closure_right {domain centres : Set α} :
    fillDistance domain (closure centres) = fillDistance domain centres := by
  simp only [fillDistance_def, Metric.infEDist_closure]

/-- The fill distance vanishes exactly when the domain lies in the closure of the centres. -/
@[simp]
theorem fillDistance_eq_zero_iff {domain centres : Set α} :
    fillDistance domain centres = 0 ↔ domain ⊆ closure centres := by
  simp only [← nonpos_iff_eq_zero, fillDistance_le_iff, Set.subset_def,
    Metric.mem_closure_iff_infEDist_zero]

/-- The fill distance is zero if `centres` contains `domain`. -/
theorem fillDistance_eq_zero_of_subset {domain centres : Set α} (h : domain ⊆ centres) :
    fillDistance domain centres = 0 :=
  fillDistance_eq_zero_iff.mpr (h.trans subset_closure)

/-- If a compact set of centres has finite fill distance in `domain`, then each point of `domain`
is within the fill distance of some centre. -/
theorem _root_.IsCompact.exists_mem_dist_le_toReal_fillDistance {α : Type*} [PseudoMetricSpace α]
    {domain centres : Set α} (hc : IsCompact centres) (h : fillDistance domain centres ≠ ∞) {x : α}
    (hx : x ∈ domain) : ∃ y ∈ centres, dist x y ≤ (fillDistance domain centres).toReal := by
  have hle := infEDist_le_fillDistance (centres := centres) hx
  have hne : centres.Nonempty := by
    by_contra! hempty
    exact h (hempty ▸ fillDistance_empty_right ⟨x, hx⟩)
  obtain ⟨y, hy, hxy⟩ := hc.exists_infEDist_eq_edist hne x
  exact ⟨y, hy, dist_edist x y ▸ ENNReal.toReal_mono h (hxy ▸ hle)⟩

end TauCeti
