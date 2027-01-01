/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `sin` and `cos` shifted by integer multiples of `π`, and at half-odd multiples of `π`

Mathlib's `Real.cos_eq_cos_iff` describes the solutions of `cos x = cos y` in the form
`y = 2 k π + x` or `y = 2 k π − x` with `k : ℤ`, while its periodicity lemmas
(`Real.sin_add_int_mul_two_pi`, `Real.sin_int_mul_two_pi_sub`, …) are stated for `k (2π)`.
This file records `sin` and `cos` at `2 k π ± x` in the former shape, as simp lemmas. Shifting by
an integer multiple of `π` only changes the sign of the sine, so `|sin (x + k π)| = |sin x|`
(used for DLMF 2.1.6); that identity follows the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean`. Likewise, at a multiple `y` of `π`,
where `sin y = 0`, `cos (x - y) = cos x cos y`. Finally, `cos (k π) = (−1)ᵏ` holds for
the complex cosine as for the real one, `sin (n (2π)) = 0` for the complex sine,
and at the half-odd multiples `(k + 1/2)π` of `π`,
`cos ((k + 1/2)π) = 0` and `sin ((k + 1/2)π) = (−1)ᵏ`.

## Main results

* `Real.sin_two_mul_int_mul_pi_add`: `sin (2 k π + x) = sin x`.
* `Real.sin_two_mul_int_mul_pi_sub`: `sin (2 k π − x) = −sin x`.
* `Real.cos_two_mul_int_mul_pi_add`: `cos (2 k π + x) = cos x`.
* `Real.cos_two_mul_int_mul_pi_sub`: `cos (2 k π − x) = cos x`.
* `Real.abs_sin_add_int_mul_pi`: `|sin (x + k π)| = |sin x|`.
* `Real.cos_sub_of_sin_eq_zero`: `cos (x - y) = cos x cos y` at a multiple `y` of `π`.
* `Complex.cos_int_mul_pi`, `Complex.cos_nat_mul_pi`: `cos (k π) = (−1)ᵏ` for complex `cos`.
* `Complex.sin_nat_mul_two_pi`: `sin (n (2π)) = 0` for complex `sin`.
* `Complex.cos_intCast_add_one_half_mul_pi`, `Complex.sin_intCast_add_one_half_mul_pi`:
  `cos ((k + 1/2)π) = 0` and `sin ((k + 1/2)π) = (−1)ᵏ` for complex `cos` and `sin`.

For complex arguments, `Complex.sin_add_nat_mul_pi` multiplies the sine by `(-1) ^ n`
when the argument is shifted by `n π`.
-/

public section

namespace Real

/-- `sin (2 k π + x) = sin x` for an integer `k`. -/
@[simp]
theorem sin_two_mul_int_mul_pi_add (k : ℤ) (x : ℝ) : sin (2 * k * π + x) = sin x := by
  rw [show 2 * k * π + x = x + k * (2 * π) by ring, sin_add_int_mul_two_pi]

/-- `sin (2 k π − x) = −sin x` for an integer `k`. -/
@[simp]
theorem sin_two_mul_int_mul_pi_sub (k : ℤ) (x : ℝ) : sin (2 * k * π - x) = -sin x := by
  rw [show 2 * k * π - x = k * (2 * π) - x by ring, sin_int_mul_two_pi_sub]

/-- `cos (2 k π + x) = cos x` for an integer `k`. -/
@[simp]
theorem cos_two_mul_int_mul_pi_add (k : ℤ) (x : ℝ) : cos (2 * k * π + x) = cos x := by
  rw [show 2 * k * π + x = x + k * (2 * π) by ring, cos_add_int_mul_two_pi]

/-- `cos (2 k π − x) = cos x` for an integer `k`. -/
@[simp]
theorem cos_two_mul_int_mul_pi_sub (k : ℤ) (x : ℝ) : cos (2 * k * π - x) = cos x := by
  rw [show 2 * k * π - x = k * (2 * π) - x by ring, cos_int_mul_two_pi_sub]

/-- `|sin (x + n π)| = |sin x|` for every real `x` and integer `n`: shifting by `n π` only changes
the sign of the sine (Mathlib's `Real.sin_add_int_mul_pi`). -/
@[simp]
theorem abs_sin_add_int_mul_pi (x : ℝ) (n : ℤ) : |sin (x + n * π)| = |sin x| := by
  simp [sin_add_int_mul_pi, abs_mul]

/-- At a multiple `y` of `π`, where `sin y = 0`, `cos (x - y) = cos x cos y`: shifting by `y` keeps
or flips the sign of the cosine according to `cos y = ±1`. -/
theorem cos_sub_of_sin_eq_zero {y : ℝ} (hy : sin y = 0) (x : ℝ) : cos (x - y) = cos x * cos y := by
  rw [cos_sub, hy, mul_zero, add_zero]

end Real

namespace Complex

open scoped Real

/-- `cos (n π) = (−1)ⁿ` for an integer `n`, the complex form of Mathlib's `Real.cos_int_mul_pi`. -/
theorem cos_int_mul_pi (n : ℤ) : cos (n * π) = (-1) ^ n := by
  simpa using congrArg ((↑) : ℝ → ℂ) (Real.cos_int_mul_pi n)

/-- `cos (n π) = (−1)ⁿ` for a natural number `n`, the complex form of Mathlib's
`Real.cos_nat_mul_pi`. -/
theorem cos_nat_mul_pi (n : ℕ) : cos (n * π) = (-1) ^ n := by
  exact_mod_cast cos_int_mul_pi n

/-- `sin (n (2π)) = 0` for a natural number `n`. -/
theorem sin_nat_mul_two_pi (n : ℕ) : sin (n * (2 * π)) = 0 := by
  simpa [mul_assoc, mul_left_comm] using sin_nat_mul_pi (2 * n)

/-- `cos ((k + 1/2) π) = 0` for an integer `k`. -/
theorem cos_intCast_add_one_half_mul_pi (k : ℤ) : cos (((k : ℂ) + 1 / 2) * π) = 0 := by
  rw [add_mul, one_div_mul_eq_div, cos_add_pi_div_two, sin_int_mul_pi, neg_zero]

/-- `sin ((k + 1/2) π) = (−1)ᵏ` for an integer `k`. -/
theorem sin_intCast_add_one_half_mul_pi (k : ℤ) : sin (((k : ℂ) + 1 / 2) * π) = (-1) ^ k := by
  rw [add_mul, one_div_mul_eq_div, sin_add_pi_div_two, cos_int_mul_pi]

/-- Shifting a complex sine by a natural multiple of `π` multiplies it by `(-1) ^ n`. -/
theorem sin_add_nat_mul_pi (x : ℂ) (n : ℕ) :
    sin (x + n * π) = (-1 : ℂ) ^ n * sin x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : x + ((n + 1 : ℕ) : ℂ) * π = x + n * π + π := by push_cast; ring
    rw [this, sin_add_pi, ih, pow_succ]
    ring

end Complex
