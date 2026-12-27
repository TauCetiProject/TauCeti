/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.SetSemiring
import TauCeti.MeasureTheory.Measure.Regular.SetAlgebra

/-!
# The outer measure of a measure is induced by a generating semiring

Let `C` be a semiring of sets which generates the σ-algebra, and let `μ` be a measure such that `C`
contains a countable cover of the space by sets of finite measure. Then the outer measure of `μ` is
the one induced by the values of `μ` on `C`: the measure of a set `s` is the infimum of
`∑ μ (t n)` over the countable covers `t` of `s` by members of `C`. Hence an outer measure `θ`
which is at most `μ` on `C` is at most `μ` on every set. No measurability for `θ` is needed, which
is the difference with the comparison of two measures.

## Main statements

* `MeasureTheory.IsSetSemiring.le_toOuterMeasure`
* `MeasureTheory.IsSetSemiring.inducedOuterMeasure_eq_toOuterMeasure`
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.IsSetSemiring

variable {α : Type*} [mα : MeasurableSpace α] {C : Set (Set α)} {μ : Measure α}

/-- **Comparison of an outer measure with a measure on a generating semiring.** If `C` is a semiring
of sets which generates the σ-algebra and contains a countable cover by sets of finite `μ`-measure,
then an outer measure which is at most `μ` on the members of `C` is at most `μ` on every set. -/
theorem le_toOuterMeasure (hC : IsSetSemiring C) (hgen : mα = MeasurableSpace.generateFrom C)
    (hμ : μ.FiniteSpanningSetsIn C) {θ : OuterMeasure α} (h : ∀ s ∈ C, θ s ≤ μ s) :
    θ ≤ μ.toOuterMeasure := by
  intro s
  rcases eq_or_ne (μ s) ∞ with hs | hs
  · exact le_top.trans_eq hs.symm
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨t, ht, hst, hlt⟩ :=
    hC.exists_subset_iUnion_tsum_measure_lt hgen hμ hs (ENNReal.coe_ne_zero.2 hε.ne')
  calc θ s
    _ ≤ θ (⋃ n, t n) := measure_mono hst
    _ ≤ ∑' n, θ (t n) := measure_iUnion_le t
    _ ≤ ∑' n, μ (t n) := tsum_le_tsum fun n ↦ h _ (ht n)
    _ ≤ μ s + ε := hlt.le

/-- **The Carathéodory extension of a measure is the measure.** If `C` is a semiring of sets which
generates the σ-algebra and contains a countable cover by sets of finite `μ`-measure, then the outer
measure induced by the values of `μ` on `C` is the outer measure of `μ`. -/
theorem inducedOuterMeasure_eq_toOuterMeasure (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C) (hμ : μ.FiniteSpanningSetsIn C) :
    inducedOuterMeasure (fun s _ ↦ μ s) hC.empty_mem measure_empty = μ.toOuterMeasure :=
  le_antisymm (hC.le_toOuterMeasure hgen hμ (le_inducedOuterMeasure.1 le_rfl))
    (le_inducedOuterMeasure.2 fun _ _ ↦ le_rfl)

end MeasureTheory.IsSetSemiring
