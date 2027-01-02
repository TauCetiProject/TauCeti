/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Complex Gaussian normalization and domination

For a direction in the right half-plane, the principal square root cancels the
direction dependence of the Gaussian integral. A lower bound on the real part
gives a uniform real Gaussian majorant.

The normalization follows the argument in B. Braams, `lean-DLMF`,
`DLMFMathlib/Analysis/Asymptotics/LaplaceMinimum.lean`.
-/

public section

open Complex MeasureTheory
open scoped Real

namespace TauCeti

/-- Normalizing the Gaussian by the square root of its direction removes that direction.
For nonpositive `κ` the integral and the real square root both vanish by convention. -/
theorem cpow_mul_integral_cexp_neg_mul {u : ℂ} (hu : 0 < u.re) (κ : ℝ) :
    u ^ (1 / 2 : ℂ) * ∫ s : ℝ, cexp (-(u * κ) * (s : ℂ) ^ 2) = √(π / κ) := by
  by_cases hκ : 0 < κ
  · have hu0 : u ≠ 0 := ne_of_apply_ne re hu.ne'
    have harg : u.arg ≠ π := (mem_slitPlane_iff_arg.1 (.inl hu)).1
    calc
      _ = u ^ (1 / 2 : ℂ) * (π / (u * κ)) ^ (1 / 2 : ℂ) := by
        rw [integral_gaussian_complex (by rw [re_mul_ofReal]; positivity)]
      _ = u ^ (1 / 2 : ℂ) * (((π / κ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (u ^ (1 / 2 : ℂ))⁻¹) := by
        rw [show (π : ℂ) / (u * κ) = ((π / κ : ℝ) : ℂ) * u⁻¹ by push_cast; field_simp]
        rw [ofReal_mul_cpow (by positivity), inv_cpow _ _ harg]
      _ = ((π / κ : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
        rw [mul_left_comm, mul_inv_cancel₀ (cpow_ne_zero_iff.2 (.inl hu0)), mul_one]
      _ = _ := by rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; norm_num
  have hn : ¬Integrable (fun s : ℝ ↦ cexp (-(u * κ) * (s : ℂ) ^ 2)) := by
    intro hi
    have h : Integrable fun s : ℝ ↦ Real.exp (-(u.re * κ) * s ^ 2) := by
      simpa only [norm_exp, ← ofReal_pow, re_mul_ofReal, neg_re] using hi.norm
    exact hκ (pos_of_mul_pos_right (integrable_exp_neg_mul_sq_iff.mp h) hu.le)
  rw [integral_undef hn, mul_zero, Real.sqrt_eq_zero_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (le_of_not_gt hκ)), ofReal_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A lower bound on the real part of the direction gives a real Gaussian majorant. -/
theorem norm_cexp_neg_mul_sq_smul_le {u : ℂ} {κ δ : ℝ} (hκ : 0 ≤ κ) (hu : δ ≤ u.re)
    (v : E) (s : ℝ) :
    ‖cexp (-(u * κ) * (s : ℂ) ^ 2) • v‖ ≤ Real.exp (-(δ * κ) * s ^ 2) * ‖v‖ := by
  simp only [norm_smul, norm_exp, ← ofReal_pow, re_mul_ofReal, neg_re]
  gcongr

end TauCeti
