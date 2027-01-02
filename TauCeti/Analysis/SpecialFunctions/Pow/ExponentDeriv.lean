/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Derivatives of real powers in the exponent

For `a > 0` the function `x ↦ a ^ x` has derivative `a ^ x * log a` at every point
(`Real.hasStrictDerivAt_const_rpow`). For negative `a`, where Mathlib's power is
`a ^ x = |a| ^ x * cos (π x)` and `log a = log |a|`, the same formula holds at the integers, because
the oscillating factor is stationary there. We record this and its consequence for the weighted
geometric mean `x ↦ a ^ (1 - x) * b ^ x` at the endpoint `x = 0`.

## Main results

* `Real.hasDerivAt_const_rpow_intCast`: for `a ≠ 0`, the derivative of `x ↦ a ^ x` at an integer
  `n` is `a ^ n * log a`.
* `Real.hasDerivAt_rpow_one_sub_mul_rpow_zero`: assuming `b = 0 → a = 0`, the derivative of
  `x ↦ a ^ (1 - x) * b ^ x` at `0` is `a * (log b - log a)`.
-/

public section

namespace Real

/-- For a nonzero real `a`, possibly negative, the derivative of `x ↦ a ^ x` at an integer `n` is
`a ^ n * log a`, where `log a = log |a|`. -/
theorem hasDerivAt_const_rpow_intCast {a : ℝ} (ha : a ≠ 0) (n : ℤ) :
    HasDerivAt (fun x : ℝ ↦ a ^ x) (a ^ n * log a) n := by
  rcases ha.lt_or_gt with ha | ha
  · simpa [sin_int_mul_pi] using (hasStrictDerivAt_const_rpow_of_neg (x := n) ha).hasDerivAt
  · simpa using (hasStrictDerivAt_const_rpow ha n).hasDerivAt

/-- If `b = 0 → a = 0`, the derivative of `x ↦ a ^ (1 - x) * b ^ x` at `x = 0` is
`a * (log b - log a)`. For `a = 0` it is zero; for negative `a` or `b` the logarithm is that of the
absolute value. -/
theorem hasDerivAt_rpow_one_sub_mul_rpow_zero {a b : ℝ} (h : b = 0 → a = 0) :
    HasDerivAt (fun x : ℝ ↦ a ^ (1 - x) * b ^ x) (a * (log b - log a)) 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- Near `x = 0` the exponent `1 - x` is nonzero, so the function vanishes.
    rw [zero_mul]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds (zero_ne_one' ℝ)] with x hx
    rw [zero_rpow (sub_ne_zero.2 hx.symm), zero_mul]
  · have hb : b ≠ 0 := mt h ha
    have hA : HasDerivAt (fun x : ℝ ↦ a ^ (1 - x)) (-(a * log a)) 0 := by
      have h := hasDerivAt_const_rpow_intCast ha 1
      rw [Int.cast_one, ← sub_zero (1 : ℝ)] at h
      simpa using h.comp_const_sub 1 0
    have hB : HasDerivAt (fun x : ℝ ↦ b ^ x) (log b) 0 := by
      simpa using hasDerivAt_const_rpow_intCast hb 0
    refine (hA.fun_mul hB).congr_deriv ?_
    rw [sub_zero, rpow_one, rpow_zero]
    ring

end Real
