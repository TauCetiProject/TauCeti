/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.SetSemiring
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
# The outer measure of a measure is induced by a generating semiring

Let `C` be a semiring of sets which generates the σ-algebra, and let `μ` be a measure such that `C`
contains a countable cover of the space by sets of finite measure. Then the outer measure of `μ` is
the one induced by the values of `μ` on `C`: the measure of a set `s` is the infimum of
`∑ μ (t n)` over the countable covers `t` of `s` by members of `C`. Hence an outer measure `θ`
which is at most `μ` on `C` is at most `μ` on every set. No measurability for `θ` is needed, which
is the difference with the comparison of two measures.

## Main statements

* `MeasureTheory.IsSetSemiring.inducedOuterMeasure_eq_toOuterMeasure`
* `MeasureTheory.IsSetSemiring.le_toOuterMeasure`
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.IsSetSemiring

variable {α : Type*} [mα : MeasurableSpace α] {C : Set (Set α)} {μ : Measure α}

/-- **The Carathéodory extension of a measure is the measure.** If `C` is a semiring of sets which
generates the σ-algebra and contains a countable cover by sets of finite `μ`-measure, then the outer
measure induced by the values of `μ` on `C` is the outer measure of `μ`. -/
theorem inducedOuterMeasure_eq_toOuterMeasure (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C) (hμ : μ.FiniteSpanningSetsIn C) :
    inducedOuterMeasure (fun s _ ↦ μ s) hC.empty_mem measure_empty = μ.toOuterMeasure := by
  have hCm {s : Set α} (hs : s ∈ C) : MeasurableSet s := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hs
  let m : AddContent ℝ≥0∞ C :=
    { toFun := μ
      empty' := measure_empty
      sUnion' := fun I hI hdisj _ ↦ by
        rw [sUnion_eq_biUnion]
        exact measure_biUnion_finset hdisj fun s hs ↦ hCm (hI hs) }
  have hm : m.IsSigmaSubadditive := fun f _ _ ↦ measure_iUnion_le (μ := μ) f
  have hext : μ = m.measure hC hgen.le hm :=
    hμ.ext hgen hC.isPiSystem fun s hs ↦ (m.measure_eq hC hgen hm hs).symm
  have hcar : mα ≤
      (inducedOuterMeasure (fun s _ ↦ m s) hC.empty_mem addContent_empty).caratheodory :=
    fun s hs ↦ m.isCaratheodory_inducedOuterMeasure hC s (hgen.le s hs)
  refine le_antisymm (fun s ↦ ?_) (le_inducedOuterMeasure.2 fun _ _ ↦ le_rfl)
  calc inducedOuterMeasure (fun s _ ↦ μ s) hC.empty_mem measure_empty s
    _ ≤ inducedOuterMeasure (fun s _ ↦ μ s) hC.empty_mem measure_empty (toMeasurable μ s) :=
      measure_mono (subset_toMeasurable μ s)
    _ = m.measure hC hgen.le hm (toMeasurable μ s) :=
      (trim_measurableSet_eq (μ := m.measureCaratheodory hC hm) hcar
        (measurableSet_toMeasurable μ s)).symm
    _ = μ s := by rw [← hext, measure_toMeasurable]

/-- **Comparison of an outer measure with a measure on a generating semiring.** If `C` is a semiring
of sets which generates the σ-algebra and contains a countable cover by sets of finite `μ`-measure,
then an outer measure which is at most `μ` on the members of `C` is at most `μ` on every set. -/
theorem le_toOuterMeasure (hC : IsSetSemiring C) (hgen : mα = MeasurableSpace.generateFrom C)
    (hμ : μ.FiniteSpanningSetsIn C) {θ : OuterMeasure α} (h : ∀ s ∈ C, θ s ≤ μ s) :
    θ ≤ μ.toOuterMeasure := by
  rw [← hC.inducedOuterMeasure_eq_toOuterMeasure hgen hμ]
  exact le_inducedOuterMeasure.2 h

end MeasureTheory.IsSetSemiring
