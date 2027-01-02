/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Identities for powers of `Complex.I`

Since `-1 = I ^ 2` and `I ^ 4 = 1`, multiplying `I ^ (a - b)` by the sign `(-1) ^ (a + b)` reverses
the exponent: `I ^ (a - b) * (-1) ^ (a + b) = I ^ (b - a)` for natural numbers `a` and `b`. This
sign appears when the magnetic quantum numbers of a matrix element are reflected.

Multiplication by `I` is the rotation `x + i y ↦ -y + i x`, which gives the recurrences for the real
and imaginary parts of the powers `I ^ n`.

## Main results

* `Complex.I_zpow_sub_mul_neg_one_pow`: `I ^ (a - b) * (-1) ^ (a + b) = I ^ (b - a)`.
* `Complex.re_I_pow_succ`, `Complex.im_I_pow_succ`: the real and imaginary parts of `I ^ (n + 1)`.
-/

public section

namespace Complex

/-- Multiplying `I ^ (a - b)` by the sign `(-1) ^ (a + b)` reverses the exponent. -/
theorem I_zpow_sub_mul_neg_one_pow (a b : ℕ) :
    I ^ ((a : ℤ) - b) * (-1) ^ (a + b) = I ^ ((b : ℤ) - a) := by
  -- with `-1 = I ^ 2` the exponents differ by `4 a`, and `I ^ 4 = 1`
  have he : (a : ℤ) - b + ((2 * (a + b) : ℕ) : ℤ) = (b - a) + 4 * a := by
    push_cast
    ring
  rw [← I_sq, ← pow_mul, ← zpow_natCast, ← zpow_add₀ I_ne_zero, he, zpow_add₀ I_ne_zero, zpow_mul]
  simp

/-- Squaring a product with the imaginary unit changes the sign of the square. -/
theorem I_mul_sq (w : ℂ) : (I * w) ^ 2 = -w ^ 2 := by
  rw [mul_pow, I_sq, neg_one_mul]

/-- The real part of `I ^ (n + 1)` is minus the imaginary part of `I ^ n`. -/
theorem re_I_pow_succ (n : ℕ) : (I ^ (n + 1)).re = -(I ^ n).im := by
  rw [pow_succ, mul_I_re]

/-- The imaginary part of `I ^ (n + 1)` is the real part of `I ^ n`. -/
theorem im_I_pow_succ (n : ℕ) : (I ^ (n + 1)).im = (I ^ n).re := by
  rw [pow_succ, mul_I_im]

end Complex
