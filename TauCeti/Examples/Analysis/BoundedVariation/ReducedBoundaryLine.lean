/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.ReducedBoundary
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The reduced boundary of two intervals

In `ℝ`, let `s = (0, 1) ∪ (2, 3)` (`twoIntervals`). This is the one-dimensional Check of De
Giorgi's structure theorem: the reduced boundary of `s` is `{0, 1, 2, 3}`
(`reducedBoundary_twoIntervals`), each of these points is a unit atom of the perimeter measure
`|Dχ_s|` (`variationMeasure_singleton_twoIntervals`), and `|Dχ_s|` has total mass `4`
(`variationMeasure_univ_twoIntervals`), the number of these points, as `H⁰` is counting measure.
-/

public section

open MeasureTheory Set TopologicalSpace Metric

namespace TauCeti.Examples.ReducedBoundaryLine

/-- The set `(0, 1) ∪ (2, 3)`. -/
def twoIntervals : Set ℝ := Ioo 0 1 ∪ Ioo 2 3

/-- `twoIntervals` is `(0, 1) ∪ (2, 3)`. -/
theorem twoIntervals_def : twoIntervals = Ioo 0 1 ∪ Ioo 2 3 :=
  (rfl)

/-- `twoIntervals` is measurable. -/
theorem measurableSet_twoIntervals : MeasurableSet twoIntervals :=
  measurableSet_Ioo.union measurableSet_Ioo

/-- If an interval misses the closed ball of radius `1/2` around `x`, the union agrees with the
other interval in that ball. -/
private theorem union_inter_closedBall_eq {A B : Set ℝ} {x : ℝ}
    (h : B ∩ closedBall x (1 / 2) = ∅) :
    (A ∪ B) ∩ closedBall x (1 / 2) = A ∩ closedBall x (1 / 2) := by
  rw [union_inter_distrib_right, h, union_empty]

/-- The two intervals have the essential boundary `{0, 1, 2, 3}`. -/
theorem essentialBoundary_twoIntervals :
    essentialBoundary volume twoIntervals = {0, 1, 2, 3} := by
  have h01 : ∀ x ∈ ({0, 1} : Set ℝ), Ioo (2 : ℝ) 3 ∩ closedBall x (1 / 2) = ∅ := by
    intro x hx
    refine eq_empty_of_forall_notMem fun y ⟨⟨hy2, _⟩, hy⟩ ↦ ?_
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    rcases hx with rfl | rfl <;> linarith [hy.2]
  have h23 : ∀ x ∈ ({2, 3} : Set ℝ), Ioo (0 : ℝ) 1 ∩ closedBall x (1 / 2) = ∅ := by
    intro x hx
    refine eq_empty_of_forall_notMem fun y ⟨⟨_, hy1⟩, hy⟩ ↦ ?_
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    rcases hx with rfl | rfl <;> linarith [hy.1]
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have := essentialBoundary_union_subset hx
    rw [Real.essentialBoundary_Ioo zero_lt_one, Real.essentialBoundary_Ioo (by norm_num)] at this
    rcases this with h | h <;> simp only [mem_insert_iff, mem_singleton_iff] at h ⊢ <;> tauto
  · have hx' : x ∈ ({0, 1} : Set ℝ) ∨ x ∈ ({2, 3} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
      tauto
    rcases hx' with hx' | hx'
    · rw [twoIntervals_def, mem_essentialBoundary_congr_inter_closedBall (by norm_num)
        (union_inter_closedBall_eq (h01 x hx')), Real.essentialBoundary_Ioo zero_lt_one]
      exact hx'
    · rw [twoIntervals_def, union_comm, mem_essentialBoundary_congr_inter_closedBall (by norm_num)
        (union_inter_closedBall_eq (h23 x hx')), Real.essentialBoundary_Ioo (by norm_num)]
      exact hx'

/-- The two intervals have perimeter `4`. -/
theorem perimeter_twoIntervals : perimeter volume ⊤ twoIntervals = 4 := by
  rw [Real.perimeter_eq_encard_essentialBoundary_inter measurableSet_twoIntervals.nullMeasurableSet,
    essentialBoundary_twoIntervals, Opens.coe_top, inter_univ,
    encard_insert_of_notMem (by norm_num), encard_insert_of_notMem (by norm_num),
    encard_pair (by norm_num)]
  rfl

/-- The two intervals have locally finite perimeter in `ℝ`. -/
private theorem locallyFinite_perimeter_twoIntervals :
    ∀ K, IsCompact K → K ⊆ (⊤ : Opens ℝ) → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U twoIntervals ≠ ⊤ :=
  fun _ _ _ ↦ ⟨⊤, subset_univ _, by rw [perimeter_twoIntervals]; exact ENNReal.ofNat_ne_top⟩

/-- **The reduced boundary of `(0, 1) ∪ (2, 3)` is `{0, 1, 2, 3}`.** -/
theorem reducedBoundary_twoIntervals :
    reducedBoundary volume ⊤ twoIntervals = {0, 1, 2, 3} := by
  rw [Real.reducedBoundary_eq_essentialBoundary_inter measurableSet_twoIntervals.nullMeasurableSet
    locallyFinite_perimeter_twoIntervals, essentialBoundary_twoIntervals, Opens.coe_top,
    inter_univ]

/-- Each point of the reduced boundary of `(0, 1) ∪ (2, 3)` is a unit atom of its perimeter
measure. -/
theorem variationMeasure_singleton_twoIntervals {x : ℝ} (hx : x ∈ ({0, 1, 2, 3} : Set ℝ)) :
    variationMeasure volume ⊤ (twoIntervals.indicator 1) {⟨x, mem_univ x⟩} = 1 :=
  Real.variationMeasure_singleton_eq_one measurableSet_twoIntervals.nullMeasurableSet
    locallyFinite_perimeter_twoIntervals (essentialBoundary_twoIntervals ▸ hx) (mem_univ x)

/-- **The perimeter measure of `(0, 1) ∪ (2, 3)` has total mass `4`.** -/
theorem variationMeasure_univ_twoIntervals :
    variationMeasure volume ⊤ (twoIntervals.indicator 1) univ = 4 := by
  have h := variationMeasure_preimage_coe (u := twoIntervals.indicator (1 : ℝ → ℝ))
    (Ω := ⊤) (U := ⊤) (locallyIntegrableOn_indicator_const
      (measurableSet_twoIntervals.nullMeasurableSet.mono Measure.restrict_le_self) 1)
    (fun K hK hKΩ ↦ (locallyFinite_perimeter_twoIntervals K hK hKΩ).imp fun _ hU ↦
      ⟨hU.1, by rw [← perimeter_def]; exact hU.2⟩) le_rfl
  rwa [Opens.coe_top, preimage_univ, ← perimeter_def, perimeter_twoIntervals] at h

end TauCeti.Examples.ReducedBoundaryLine
