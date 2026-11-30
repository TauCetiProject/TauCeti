/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-dimensional examples for the derivatives of square roots

Scalar examples of derivative bounds for the square root of a uniformly positive family `A`:

* `A(x) = 2 + sin x`, with lower bound `1` and upper bound `3`: `(A x)^{-1/2}` has derivative
  `-½ cos x (2 + sin x)^{-3/2}`, whose absolute value is at most `½`;
* such bounds depend on the lower bound of `A`: `A(x) = sin² x + ε` has lower bound `ε` and
  derivatives bounded independently of `ε`, but the second derivative of `√(A x)` at `0` is
  `ε^{-1/2}`.
-/

public section

open Real

namespace TauCeti.SymmetricHyperbolic.SqrtDerivativeExamples

/-- The derivative of `(2 + sin x)^{-1/2}` is `-½ cos x (2 + sin x)^{-3/2}`. -/
theorem hasDerivAt_two_add_sin_rpow (x : ℝ) :
    HasDerivAt (fun x ↦ (2 + sin x) ^ (-(1 / 2) : ℝ))
      (-(1 / 2) * cos x * (2 + sin x) ^ (-(3 / 2) : ℝ)) x := by
  have hpos : 0 < 2 + sin x := by linarith [neg_one_le_sin x]
  convert ((hasDerivAt_sin x).const_add 2).rpow_const (p := -(1 / 2)) (Or.inl hpos.ne') using 1
  rw [show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num]
  ring

/-- The derivative of `(2 + sin x)^{-1/2}` has absolute value at most `½`. -/
theorem abs_deriv_two_add_sin_rpow_le (x : ℝ) :
    |deriv (fun x ↦ (2 + sin x) ^ (-(1 / 2) : ℝ)) x| ≤ 1 / 2 := by
  rw [(hasDerivAt_two_add_sin_rpow x).deriv]
  have h1 : 1 ≤ 2 + sin x := by linarith [neg_one_le_sin x]
  have hp : (2 + sin x) ^ (-(3 / 2) : ℝ) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hp0 : 0 ≤ (2 + sin x) ^ (-(3 / 2) : ℝ) := rpow_nonneg (by linarith) _
  rw [abs_mul, abs_mul, abs_of_nonneg hp0]
  have hc := abs_cos_le_one x
  calc |-(1 / 2 : ℝ)| * |cos x| * (2 + sin x) ^ (-(3 / 2) : ℝ) ≤ 1 / 2 * 1 * 1 := by
        gcongr
        norm_num
    _ = 1 / 2 := by norm_num

/-- The derivative of `√(sin² x + ε)` is `sin x cos x / √(sin² x + ε)`. -/
theorem hasDerivAt_sqrt_sin_sq_add {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun x ↦ √(sin x ^ 2 + ε)) (sin x * cos x / √(sin x ^ 2 + ε)) x := by
  have h := (((hasDerivAt_sin x).pow 2).add_const ε).sqrt
    (by simp only [Pi.pow_apply]; positivity)
  simp only [Pi.pow_apply] at h
  convert h using 1
  field_simp
  ring

/-- **The bound depends on the lower bound.** The second derivative of `√(sin² x + ε)` at `0` is
`ε^{-1/2}`, although `sin² x + ε` has derivatives bounded independently of `ε`. -/
theorem deriv_deriv_sqrt_sin_sq_add_zero {ε : ℝ} (hε : 0 < ε) :
    deriv (deriv fun x ↦ √(sin x ^ 2 + ε)) 0 = (√ε)⁻¹ := by
  have hd : deriv (fun x ↦ √(sin x ^ 2 + ε)) = fun x ↦ sin x * cos x / √(sin x ^ 2 + ε) :=
    funext fun x ↦ (hasDerivAt_sqrt_sin_sq_add hε x).deriv
  rw [hd]
  have hsq : HasDerivAt (fun x ↦ √(sin x ^ 2 + ε)) (sin 0 * cos 0 / √(sin 0 ^ 2 + ε)) 0 :=
    hasDerivAt_sqrt_sin_sq_add hε 0
  have hnum : HasDerivAt (fun x ↦ sin x * cos x) (cos 0 * cos 0 + sin 0 * -sin 0) 0 :=
    (hasDerivAt_sin 0).mul (hasDerivAt_cos 0)
  have hne : √(sin 0 ^ 2 + ε) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [(hnum.fun_div hsq hne).deriv]
  simp [sq_sqrt hε.le, sqrt_div_self]

end TauCeti.SymmetricHyperbolic.SqrtDerivativeExamples
