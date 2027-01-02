/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers of weighted products

`Real.mul_rpow_mul_rpow_of_inv_eq_add` computes the power of a product weighted by
`a ^ (R * t)` when the exponents satisfy `1/P = 1/R + t`.
`Real.mul_sq_rpow_div_two` extracts the real power of the absolute value of a square factor's base.
-/

public section

namespace Real

/-- Raising a weighted product to `P` yields the power `a ^ R` when `1/P = 1/R + t`. -/
theorem mul_rpow_mul_rpow_of_inv_eq_add {P R t a b : ℝ} (hR : 0 < R)
    (h : P⁻¹ = R⁻¹ + t) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * (a ^ (R * t) * b)) ^ P = a ^ R * b ^ P := by
  have hP : P ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at h
    exact (add_pos_of_pos_of_nonneg (inv_pos.2 hR) ht).ne' h.symm
  have hexp : (1 + R * t) * P = R := by
    have : 1 + R * t = R * P⁻¹ := by rw [h, mul_add, mul_inv_cancel₀ hR.ne']
    rw [this, inv_mul_cancel_right₀ hP]
  rw [← mul_assoc, Real.mul_rpow (by positivity) hb]
  nth_rewrite 1 [← Real.rpow_one a]
  rw [← Real.rpow_add_of_nonneg ha zero_le_one (by positivity), ← Real.rpow_mul ha, hexp]

/-- A half exponent on a square factor gives the full exponent on the absolute value of its
base. The coefficient must be nonnegative. -/
theorem mul_sq_rpow_div_two {c s : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    (c * s ^ 2) ^ (r / 2) = c ^ (r / 2) * |s| ^ r := by
  rw [mul_rpow hc (sq_nonneg s), ← sq_abs s, sq_rpow_div_two (abs_nonneg s)]

end Real
