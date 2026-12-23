/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion

/-!
# Absolute continuity off a null set

Mathlib's Lebesgue decomposition of an s-finite measure `μ` relative to `ν` needs `ν` to be
`σ`-finite, because it represents the absolutely continuous part by a density. The splitting of the
space needs no hypothesis on `ν`: there is a measurable `ν`-null set off which `μ` is absolutely
continuous with respect to `ν`.

## Main results

* `MeasureTheory.Measure.exists_measurableSet_null_restrict_compl_absolutelyContinuous`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- For an s-finite measure `μ` and an arbitrary measure `ν` there is a measurable `ν`-null set `N`
such that `μ` is absolutely continuous with respect to `ν` off `N`. This is the part of the Lebesgue
decomposition that needs no finiteness of `ν`. -/
theorem exists_measurableSet_null_restrict_compl_absolutelyContinuous {X : Type*}
    [MeasurableSpace X] (μ ν : Measure X) [SFinite μ] :
    ∃ N, MeasurableSet N ∧ ν N = 0 ∧ μ.restrict Nᶜ ≪ ν := by
  -- Take for `N` a set on which `∞ • ν` is `σ`-finite, maximal with respect to `μ`.
  have hN := measurableSet_sigmaFiniteSetWRT (μ := (∞ : ℝ≥0∞) • ν) (ν := μ)
  refine ⟨((∞ : ℝ≥0∞) • ν).sigmaFiniteSetWRT μ, hN, ?_, .mk fun B hB hνB ↦ ?_⟩
  · set N := ((∞ : ℝ≥0∞) • ν).sigmaFiniteSetWRT μ
    rw [← univ_inter N, ← iUnion_spanningSets (((∞ : ℝ≥0∞) • ν).restrict N), iUnion_inter]
    refine measure_iUnion_null fun n ↦ ?_
    have h := measure_spanningSets_lt_top (((∞ : ℝ≥0∞) • ν).restrict N) n
    rw [restrict_apply' hN, _root_.smul_apply, smul_eq_mul] at h
    by_contra h0
    exact h.ne (ENNReal.top_mul h0)
  · rw [restrict_apply hB]
    by_contra h0
    have h := measure_eq_top_of_subset_compl_sigmaFiniteSetWRT inter_subset_right h0
    rw [_root_.smul_apply, smul_eq_mul, measure_mono_null inter_subset_left hνB, mul_zero] at h
    exact ENNReal.zero_ne_top h

end MeasureTheory.Measure
