/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.EulerCosineProd
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Products and growth of hyperbolic cosines

Euler's cosine product at a purely imaginary argument gives real quadratic factors for
the hyperbolic cosine. For quotients with different scales we also record the growth
when the numerator has the larger absolute scale. These are the two ingredients for
determining which quotients are positive definite.
-/

public section

open Filter Real

/-- Euler's product for the hyperbolic cosine, with real nonnegative factor increments. -/
theorem Real.hasProd_euler_cosh_prod (x : ℝ) :
    HasProd (fun j : ℕ ↦ 1 + (2 / ((2 * j + 1) * π) * x) ^ 2) (Real.cosh x) := by
  have h := Complex.hasProd_euler_cos_prod (x * Complex.I / π)
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    Complex.cos_mul_I] at h
  apply tendsto_ofReal_iff.mp
  rw [Complex.ofReal_cosh]
  refine h.congr fun s ↦ ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  rw [div_pow, mul_pow, Complex.I_sq]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- Beyond the positive definite range, the hyperbolic cosine quotient tends to infinity. -/
theorem Real.tendsto_cosh_mul_div_cosh_mul_atTop {a b : ℝ} (h : |b| < |a|) :
    Tendsto (fun x ↦ cosh (a * x) / cosh (b * x)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    (tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have habs (t : ℝ) : cosh (t * x) = cosh (|t| * x) := by
    rw [← cosh_abs, abs_mul, abs_of_nonneg hx]
  rw [habs a, habs b, le_div_iff₀ (cosh_pos _)]
  conv_rhs => rw [← sub_add_cancel |a| |b|, add_mul, cosh_add]
  exact le_add_of_nonneg_right (mul_nonneg
    (sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr h.le) hx))
    (sinh_nonneg_iff.mpr (mul_nonneg (abs_nonneg _) hx)))
