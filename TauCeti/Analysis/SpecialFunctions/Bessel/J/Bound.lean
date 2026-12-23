/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

/-!
# A bounded-interval estimate for the Bessel function

The factorization `J_ν(x) = x^ν E_ν(x²)` with `E_ν` entire gives a bound by a constant times
`x^{Re ν}` on every interval `[0, T]`. This controls the Hankel kernel near the origin.
-/

public section

open Set

namespace Complex

/-- **Small-argument bound**: on every bounded interval `[0, T]` there is `C ≥ 0` with
`‖J_ν(x)‖ ≤ C x^{Re ν}`, for every complex order `ν` (with the real power `0 ^ 0 = 1`). -/
theorem exists_norm_besselJ_ofReal_le_mul_rpow (ν : ℂ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ T → ‖besselJ ν x‖ ≤ C * x ^ ν.re := by
  have hcont : Continuous fun x : ℝ ↦ besselJEntire ν ((x : ℂ) ^ 2) :=
    (differentiable_besselJEntire ν).continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx hxT ↦ ?_⟩
  have hpow : ‖(x : ℂ) ^ ν‖ ≤ x ^ ν.re := (norm_cpow_le _ _).trans_eq <| by
    rw [arg_ofReal_of_nonneg hx, zero_mul, Real.exp_zero, div_one, norm_real,
      Real.norm_of_nonneg hx]
  rw [besselJ_eq_cpow_mul_besselJEntire, norm_mul, mul_comm (max C 0)]
  exact mul_le_mul hpow ((hC x ⟨hx, hxT⟩).trans (le_max_left _ _)) (norm_nonneg _)
    (Real.rpow_nonneg hx _)

end Complex
