/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Sobolev.Trace.Interval
import TauCeti.MeasureTheory.Integral.Bochner.BoundedOverlap
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Squared norm sampling on separated intervals

The squared values of a curve at separated points are controlled by its value and derivative
energies on an interval containing the points and a short right neighborhood of each. This is
the Sobolev step in passing from integral to discrete mean-square estimates.
-/

public section

open MeasureTheory

namespace Finset

/-- Sampling a `C¹` curve at points of `[a, b]` with mutual distances at least `δ > 0`
costs at most the value and derivative energies on `[a, b + δ]`, with coefficients
`2 / δ` and `2 * δ` respectively. The curve need not be regular outside that interval. -/
theorem sum_norm_sq_le_integral_of_separated {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (x : ι → ℝ) {a b δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc a b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|)
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Set.Icc a (b + δ))) :
    ∑ i ∈ s, ‖f (x i)‖ ^ 2 ≤
      (2 / δ) * (∫ t in Set.Icc a (b + δ), ‖f t‖ ^ 2) +
        (2 * δ) * (∫ t in Set.Icc a (b + δ), ‖deriv f t‖ ^ 2) := by
  have hlocal (i) (hi : i ∈ s) :=
    TauCeti.mul_norm_sq_le_integral_norm_sq_add_integral_norm_deriv_sq
      (hf.mono (Set.Icc_subset_Icc (hx i hi).1 (add_le_add_left (hx i hi).2 δ)))
      (t := x i) (Set.left_mem_Icc.mpr (le_add_of_nonneg_right hδ.le))
  simp only [add_sub_cancel_left, ← restrict_Ioc_eq_restrict_Icc] at hlocal
  have hsum := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hf₀ := (hf.continuousOn.norm.pow 2).integrableOn_Icc (μ := volume)
  have hf₁ := hf.integrableOn_Icc_comp_deriv le_rfl (continuous_norm.pow 2) (μ := volume)
  have hbound : _ ≤ 2 * (∫ t in Set.Icc a (b + δ), ‖f t‖ ^ 2) +
      2 * δ ^ 2 * (∫ t in Set.Icc a (b + δ), ‖deriv f t‖ ^ 2) :=
    hsum.trans (add_le_add
      (mul_le_mul_of_nonneg_left (s.sum_integral_Ioc_add_le_of_nonneg x hx hsep hf₀
        (.of_forall fun _ ↦ sq_nonneg _)) (by positivity))
      (mul_le_mul_of_nonneg_left (s.sum_integral_Ioc_add_le_of_nonneg x hx hsep hf₁
        (.of_forall fun _ ↦ sq_nonneg _)) (by positivity)))
  apply ((le_div_iff₀' hδ).mpr hbound).trans_eq
  field_simp

end Finset
