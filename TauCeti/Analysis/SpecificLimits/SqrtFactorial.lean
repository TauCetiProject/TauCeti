/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summability of `rⁿ / √n!`

For every real `r` the series `∑ rⁿ / √n!` converges absolutely. This is the coefficient
sequence of an exponential family `∑ (tⁿ / √n!) eₙ` with square-summable coefficients over an
orthonormal system `(eₙ)`, such as the generating function of the Hermite functions, and its
summability bounds the integrals of such families termwise.

The proof compares with two convergent series: by `2ab ≤ a² + b²` with `a = 2ⁿ |r|ⁿ / √n!` and
`b = 1`, each term is at most `((2r²)ⁿ / n! + 2⁻ⁿ) / 2`.
-/

public section

open scoped Nat

namespace Real

/-- For every real `r`, the series `∑ rⁿ / √n!` is summable. -/
theorem summable_pow_div_sqrt_factorial (r : ℝ) :
    Summable fun n : ℕ ↦ r ^ n / Real.sqrt (n ! : ℝ) := by
  refine Summable.of_norm_bounded
    (((summable_pow_div_factorial (2 * r ^ 2)).add
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).div_const 2)
    fun n ↦ ?_
  -- `a = |r|ⁿ / √n!` satisfies `2 (2ⁿ a) ≤ (2ⁿ a)² + 1`, that is `a ≤ (2ⁿ a² + 2⁻ⁿ) / 2`.
  have hf : (0 : ℝ) < n ! := by positivity
  have hq : (0 : ℝ) < 2 ^ n := by positivity
  have ha2 : (|r| ^ n / Real.sqrt (n ! : ℝ)) ^ 2 = (r ^ 2) ^ n / n ! := by
    rw [div_pow, Real.sq_sqrt hf.le, ← pow_mul, pow_mul', sq_abs]
  have key := two_mul_le_add_sq (2 ^ n * (|r| ^ n / Real.sqrt (n ! : ℝ))) 1
  rw [mul_pow, ha2, one_pow, mul_one] at key
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    one_div_pow, le_div_iff₀ two_pos]
  have h2 : ((2 : ℝ) ^ n) ^ 2 * ((r ^ 2) ^ n / n !) = 2 ^ n * (2 ^ n * (r ^ 2) ^ n / n !) := by
    ring
  have h3 : (1 : ℝ) = 2 ^ n * (1 / 2 ^ n) := by field_simp
  rw [h2, h3, ← mul_add] at key
  nlinarith

end Real
