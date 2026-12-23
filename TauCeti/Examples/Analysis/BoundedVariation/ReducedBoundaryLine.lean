/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.ReducedBoundary
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension

/-!
# The reduced boundary of two intervals

A worked example of the reduced boundary on the line. In `ℝ`, let `s = (0, 1) ∪ (2, 3)`
(`twoIntervals`). The reduced boundary of `s` is `{0, 1, 2, 3}`
(`reducedBoundary_twoIntervals`), each of these points is a unit atom of the perimeter measure
`|Dχ_s|` (`variationMeasure_singleton_twoIntervals`), and `|Dχ_s|` has total mass `4`
(`variationMeasure_univ_twoIntervals`), the number of these points, as `H⁰` is counting measure.
Indeed `|Dχ_s|` is counting measure on `{0, 1, 2, 3}` (`variationMeasure_twoIntervals`).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti.Examples.ReducedBoundaryLine

/-- The set `(0, 1) ∪ (2, 3)`. -/
def twoIntervals : Set ℝ := Ioo 0 1 ∪ Ioo 2 3

/-- `twoIntervals` is `(0, 1) ∪ (2, 3)`. -/
theorem twoIntervals_def : twoIntervals = Ioo 0 1 ∪ Ioo 2 3 :=
  (rfl)

/-- `twoIntervals` is measurable. -/
theorem measurableSet_twoIntervals : MeasurableSet twoIntervals :=
  measurableSet_Ioo.union measurableSet_Ioo

/-- The two intervals have the essential boundary `{0, 1, 2, 3}`. -/
theorem essentialBoundary_twoIntervals :
    essentialBoundary volume twoIntervals = {0, 1, 2, 3} :=
  Real.essentialBoundary_Ioo_union_Ioo zero_lt_one one_lt_two (by norm_num)

/-- The two intervals have perimeter `4`. -/
theorem perimeter_twoIntervals : perimeter volume ⊤ twoIntervals = 4 := by
  rw [Real.perimeter_eq_encard_essentialBoundary_inter measurableSet_twoIntervals.nullMeasurableSet,
    essentialBoundary_twoIntervals, Opens.coe_top, inter_univ,
    encard_insert_of_notMem (by norm_num), encard_insert_of_notMem (by norm_num),
    encard_pair (by norm_num)]
  norm_num

/-- The two intervals have locally finite perimeter in `ℝ`. -/
private theorem locallyFinite_perimeter_twoIntervals :
    ∀ K, IsCompact K → K ⊆ (⊤ : Opens ℝ) → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U twoIntervals ≠ ⊤ :=
  fun K _ _ ↦ ⟨⊤, by rw [Opens.coe_top]; exact subset_univ K,
    by rw [perimeter_twoIntervals]; exact ENNReal.ofNat_ne_top⟩

/-- **The reduced boundary of `(0, 1) ∪ (2, 3)` is `{0, 1, 2, 3}`.** -/
theorem reducedBoundary_twoIntervals :
    reducedBoundary volume ⊤ twoIntervals = {0, 1, 2, 3} := by
  rw [reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one (Module.finrank_self ℝ).le
    measurableSet_twoIntervals.nullMeasurableSet locallyFinite_perimeter_twoIntervals,
    essentialBoundary_twoIntervals, Opens.coe_top, inter_univ]

/-- Each point of the reduced boundary of `(0, 1) ∪ (2, 3)` is a unit atom of its perimeter
measure. -/
theorem variationMeasure_singleton_twoIntervals {x : ℝ} (hx : x ∈ ({0, 1, 2, 3} : Set ℝ)) :
    variationMeasure volume ⊤ (twoIntervals.indicator 1) {⟨x, Opens.mem_top x⟩} = 1 :=
  Real.variationMeasure_singleton_eq_one measurableSet_twoIntervals.nullMeasurableSet
    locallyFinite_perimeter_twoIntervals (essentialBoundary_twoIntervals ▸ hx) (Opens.mem_top x)

/-- **The perimeter measure of `(0, 1) ∪ (2, 3)` has total mass `4`.** -/
theorem variationMeasure_univ_twoIntervals :
    variationMeasure volume ⊤ (twoIntervals.indicator 1) univ = 4 := by
  have h := Real.variationMeasure_preimage_eq_encard
    measurableSet_twoIntervals.nullMeasurableSet locallyFinite_perimeter_twoIntervals le_rfl
  rwa [← Real.perimeter_eq_encard_essentialBoundary_inter
    measurableSet_twoIntervals.nullMeasurableSet, perimeter_twoIntervals, Opens.coe_top,
    preimage_univ] at h

/-- **The perimeter measure of `(0, 1) ∪ (2, 3)` is counting measure on `{0, 1, 2, 3}`.** -/
theorem variationMeasure_twoIntervals :
    variationMeasure volume ⊤ (twoIntervals.indicator 1) =
      Measure.count.restrict (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' {0, 1, 2, 3}) := by
  rw [Real.variationMeasure_eq_count_restrict measurableSet_twoIntervals.nullMeasurableSet
    locallyFinite_perimeter_twoIntervals, essentialBoundary_twoIntervals]

end TauCeti.Examples.ReducedBoundaryLine
