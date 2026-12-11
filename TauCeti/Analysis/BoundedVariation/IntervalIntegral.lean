/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation

/-!
# Bounded variation and interval integrals

A function of bounded variation on `[a, b]` with values in a normed group is interval integrable
(`BoundedVariationOn.intervalIntegrable`, in `Mathlib.Analysis.BoundedVariation`). Here we bound
the distance between such a function and its mean on `[a, b]` by its variation there.

## Main results

* `BoundedVariationOn.norm_sub_inv_smul_integral_le`: for `f : ℝ → E` with `E` a real Banach
  space, `a < b` and `y ∈ [a, b]`, `‖f y - (b - a)⁻¹ • ∫_a^b f‖ ≤ eVariationOn f [a, b]`.
-/

public section

open Set

/-- On an interval `[a, b]`, a function of bounded variation with values in a real Banach space
differs from its mean by at most its variation. -/
theorem BoundedVariationOn.norm_sub_inv_smul_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b y : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hab : a < b) (hy : y ∈ Icc a b) :
    ‖f y - (b - a)⁻¹ • ∫ t in a..b, f t‖ ≤ (eVariationOn f (Icc a b)).toReal := by
  have hba := sub_pos.2 hab
  have heq : f y - (b - a)⁻¹ • ∫ t in a..b, f t = (b - a)⁻¹ • ∫ t in a..b, (f y - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable (by rw [uIcc_of_le hab.le])), intervalIntegral.integral_const,
      smul_sub, inv_smul_smul₀ hba.ne']
  -- Every value `f y - f t` with `t ∈ (a, b]` is bounded by the variation on `[a, b]`.
  have hint : ‖∫ t in a..b, (f y - f t)‖ ≤ (eVariationOn f (Icc a b)).toReal * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht
      rw [← dist_eq_norm, dist_edist]
      exact ENNReal.toReal_mono hf (eVariationOn.edist_le f hy (Ioc_subset_Icc_self ht))
  rw [abs_of_pos hba] at hint
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hba), inv_mul_le_iff₀ hba]
  exact hint.trans_eq (mul_comm _ _)
