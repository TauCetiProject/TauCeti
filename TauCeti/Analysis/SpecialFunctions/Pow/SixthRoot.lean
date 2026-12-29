/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Powers and square roots in terms of the sixth root

For `x ≥ 0` and `r = x^{1/6}`, so that `x = r⁶` (`Real.rpow_inv_natCast_pow`), the numbers
`x^{1/12}`, `x^{2/3}`, `√(2x)` and `√(x / 2)` are `√r`, `r⁴`, `√2 r³` and `r³ / √2`. They occur in
the edge scaling of the Hermite functions, together with the constant `(2^{-1/4})² = 1 / √2`.
-/

public section

namespace Real

variable {x r : ℝ}

/-- `(x^{-1/4})² = 1 / √x` for `0 ≤ x`. -/
theorem rpow_neg_one_div_four_sq (hx : 0 ≤ x) : (x ^ (-(1 / 4 : ℝ))) ^ 2 = (√x)⁻¹ := by
  rw [← rpow_mul_natCast hx, sqrt_eq_rpow, ← rpow_neg hx]
  norm_num

/-- `x^{1/12} = √(x^{1/6})` for `0 ≤ x`. -/
theorem rpow_one_div_twelve_eq_sqrt_rpow_one_div_six (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 12) = √(x ^ ((1 : ℝ) / 6)) := by
  rw [sqrt_eq_rpow, ← rpow_mul hx]
  norm_num

/-- `x^{2/3} = (x^{1/6})⁴` for `0 ≤ x`. -/
theorem rpow_two_div_three_eq_rpow_one_div_six_pow_four (hx : 0 ≤ x) :
    x ^ (2 / 3 : ℝ) = (x ^ ((1 : ℝ) / 6)) ^ 4 := by
  rw [← rpow_mul_natCast hx]
  norm_num

/-- `√(2 r⁶) = √2 r³` for `0 ≤ r`. -/
theorem sqrt_two_mul_pow_six (hr : 0 ≤ r) : √(2 * r ^ 6) = √2 * r ^ 3 := by
  rw [sqrt_mul zero_le_two, show r ^ 6 = (r ^ 3) ^ 2 by ring, sqrt_sq (by positivity)]

/-- `√(r⁶ / 2) = r³ / √2` for `0 ≤ r`. -/
theorem sqrt_pow_six_div_two (hr : 0 ≤ r) : √(r ^ 6 / 2) = r ^ 3 / √2 := by
  rw [sqrt_div' _ zero_le_two, show r ^ 6 = (r ^ 3) ^ 2 by ring, sqrt_sq (by positivity)]

end Real
