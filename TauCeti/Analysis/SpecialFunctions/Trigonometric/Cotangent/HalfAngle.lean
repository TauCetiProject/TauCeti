/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic

/-!
# The cotangent of a half angle

The half-angle formula for the real cotangent, `cot (x / 2) = sin x / (1 - cos x)`
(`Real.cot_half`). It holds for every real `x`: where `sin (x / 2) = 0`, both sides take the value
`0` of a division by zero. It is the cotangent counterpart of Mathlib's
`Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq`.

Where `sin x > 0`, for instance on `(0, π)`, the cosecant is `√(cot² x + 1)`, so halving the
angle adds the cosecant to the cotangent (`Real.cot_half_eq_cot_add_sqrt`). Iterated from
`cot (π / 4) = 1`, this recursion produces the constants `cot (π / 2ⁿ)`, as in Cotlar's dyadic
estimates for the Hilbert transform.

## Main statements

* `Real.cot_half`: `cot (x / 2) = sin x / (1 - cos x)`.
* `Real.cot_half_eq_cot_add_sqrt`: `cot (x / 2) = cot x + √(cot x ^ 2 + 1)` for `sin x > 0`.
-/

public section

namespace Real

/-- The half-angle formula for the cotangent: `cot (x / 2) = sin x / (1 - cos x)`. Where
`sin (x / 2) = 0` both sides are `0`, so the formula holds for every real `x`. -/
theorem cot_half (x : ℝ) : cot (x / 2) = sin x / (1 - cos x) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by ring⟩
  -- With `x = 2 y`: `sin x = 2 sin y cos y` and `1 - cos x = 2 sin y ^ 2`.
  have hden : 1 - cos (2 * y) = 2 * sin y ^ 2 := by
    rw [cos_two_mul, cos_sq']
    ring
  rw [mul_div_cancel_left₀ y two_ne_zero, cot_eq_cos_div_sin, sin_two_mul, hden, mul_assoc]
  rcases eq_or_ne (sin y) 0 with h | h
  · simp [h]
  · rw [mul_div_mul_left _ _ two_ne_zero, sq, mul_div_mul_left _ _ h]

/-- Where `sin x > 0`, halving the angle adds the cosecant `√(cot x ^ 2 + 1)` to the cotangent:
`cot (x / 2) = cot x + √(cot x ^ 2 + 1)`. -/
theorem cot_half_eq_cot_add_sqrt {x : ℝ} (hs : 0 < sin x) :
    cot (x / 2) = cot x + √(cot x ^ 2 + 1) := by
  -- The cosecant is the difference `cot (x / 2) - cot x`, and its square is `1 + cot x ^ 2`.
  have hcsc : 1 / sin x = cot (x / 2) - cot x := by
    have h := Complex.one_div_sin_two_mul (x / 2 : ℝ)
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, mul_div_cancel₀ x two_ne_zero] at h
    exact_mod_cast h
  rw [add_comm (cot x ^ 2), ← inv_sin_sq_eq_one_add_cot_sq hs.ne', sqrt_inv, sqrt_sq hs.le,
    ← one_div, hcsc, add_sub_cancel]

end Real
