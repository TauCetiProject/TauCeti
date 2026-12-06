/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# `sin` and `cos` at `2kπ ± x`, `|sin|` at `x + kπ`, and the complex `cos` at `kπ`

Mathlib's `Real.cos_eq_cos_iff` describes the solutions of `cos x = cos y` in the form
`y = 2 k π + x` or `y = 2 k π − x` with `k : ℤ`, while its periodicity lemmas
(`Real.sin_add_int_mul_two_pi`, `Real.sin_int_mul_two_pi_sub`, …) are stated for `k (2π)`.
This file records `sin` and `cos` at `2 k π ± x` in the former shape, as simp lemmas. Shifting by
an integer multiple of `π` only changes the sign of the sine, so `|sin (x + k π)| = |sin x|`
(used for DLMF 2.1.6); that identity follows the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean`. Finally, `cos (k π) = (−1)ᵏ` holds for
the complex cosine as for the real one.

## Main results

* `Real.sin_two_mul_int_mul_pi_add`: `sin (2 k π + x) = sin x`.
* `Real.sin_two_mul_int_mul_pi_sub`: `sin (2 k π − x) = −sin x`.
* `Real.cos_two_mul_int_mul_pi_add`: `cos (2 k π + x) = cos x`.
* `Real.cos_two_mul_int_mul_pi_sub`: `cos (2 k π − x) = cos x`.
* `Real.abs_sin_add_int_mul_pi`: `|sin (x + k π)| = |sin x|`.
* `Complex.cos_int_mul_pi`: `cos (k π) = (−1)ᵏ` for complex `cos`.
* `Complex.deriv_sin_pi_mul_intCast`: the derivative of `sin (π z)` at an integer.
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

end Real

namespace Complex

open scoped Real

/-- `cos (n π) = (−1)ⁿ` for an integer `n`, the complex form of Mathlib's `Real.cos_int_mul_pi`. -/
theorem cos_int_mul_pi (n : ℤ) : cos (n * π) = (-1) ^ n := by
  simpa using congrArg ((↑) : ℝ → ℂ) (Real.cos_int_mul_pi n)

/-- The derivative of `z ↦ sin (π z)` at an integer `n` is `π (−1)ⁿ`. -/
theorem deriv_sin_pi_mul_intCast (n : ℤ) :
    deriv (fun z : ℂ => sin (π * z)) n = π * (-1) ^ n := by
  rw [deriv_csin (by fun_prop), deriv_const_mul_id,
    mul_comm (π : ℂ) (n : ℂ), cos_int_mul_pi, mul_comm]

end Complex
