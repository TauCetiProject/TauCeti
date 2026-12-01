/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.ReducedBoundary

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
    essentialBoundary volume twoIntervals = {0, 1, 2, 3} := by
  have h01 : ∀ x ∈ ({0, 1} : Set ℝ), Ioo (2 : ℝ) 3 =ᶠ[𝓝 x] (∅ : Set ℝ) := by
    intro x hx
    have hx2 : x < 2 := by rcases hx with rfl | rfl <;> norm_num
    refine eventuallyEqSet_empty.mpr ?_
    filter_upwards [Iio_mem_nhds hx2] with y hy hy'
    exact lt_asymm (mem_Iio.mp hy) (mem_Ioo.mp hy').1
  have h23 : ∀ x ∈ ({2, 3} : Set ℝ), Ioo (0 : ℝ) 1 =ᶠ[𝓝 x] (∅ : Set ℝ) := by
    intro x hx
    have hx1 : 1 < x := by rcases hx with rfl | rfl <;> norm_num
    refine eventuallyEqSet_empty.mpr ?_
    filter_upwards [Ioi_mem_nhds hx1] with y hy hy'
    exact lt_asymm (mem_Ioi.mp hy) (mem_Ioo.mp hy').2
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have := essentialBoundary_union_subset hx
    rw [Real.essentialBoundary_Ioo zero_lt_one, Real.essentialBoundary_Ioo (by norm_num)] at this
    rcases this with h | h <;> simp only [mem_insert_iff, mem_singleton_iff] at h ⊢ <;> tauto
  · have hx' : x ∈ ({0, 1} : Set ℝ) ∨ x ∈ ({2, 3} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
      tauto
    rcases hx' with hx' | hx'
    · rw [twoIntervals_def, mem_essentialBoundary_congr_of_eventuallyEq
        ((EventuallyEqSet.rfl.union (h01 x hx')).trans (union_empty _).eventuallyEqSet),
        Real.essentialBoundary_Ioo zero_lt_one]
      exact hx'
    · rw [twoIntervals_def, union_comm, mem_essentialBoundary_congr_of_eventuallyEq
        ((EventuallyEqSet.rfl.union (h23 x hx')).trans (union_empty _).eventuallyEqSet),
        Real.essentialBoundary_Ioo (by norm_num)]
      exact hx'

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
  rw [Real.reducedBoundary_eq_essentialBoundary_inter measurableSet_twoIntervals.nullMeasurableSet
    locallyFinite_perimeter_twoIntervals, essentialBoundary_twoIntervals, Opens.coe_top,
    inter_univ]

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
