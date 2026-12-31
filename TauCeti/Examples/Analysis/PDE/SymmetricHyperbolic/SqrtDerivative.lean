/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# One-dimensional examples for the derivatives of square roots

Scalar examples of derivative bounds for the square root of a uniformly positive family `A`:

* `A(x) = 2 + sin x`, with lower bound `1` and upper bound `3`: `(A x)^{-1/2}` has derivative
  `-½ cos x (2 + sin x)^{-3/2}`, whose absolute value is at most `½`;
* such bounds depend on the lower bound of `A`: `A(x) = sin² x + ε` has lower bound `ε` and
  derivatives bounded independently of `ε`, but the second derivative of `√(A x)` at `0` is
  `ε^{-1/2}`, so no constant bounds it for all `0 < ε ≤ 1`, and for `ε = 0`,
  `√(sin² x) = |sin x|` is not differentiable at `0`.
-/

public section

open Real

namespace TauCeti.Examples.SymmetricHyperbolicSqrtDerivative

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

/-- No constant bounds the second derivative of `√(sin² x + ε)` at `0` for all `0 < ε ≤ 1`: a
uniform derivative bound for the square root must depend on the lower bound of the family. -/
theorem not_exists_forall_abs_deriv_deriv_sqrt_sin_sq_add_le :
    ¬ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |deriv (deriv fun x ↦ √(sin x ^ 2 + ε)) 0| ≤ C := by
  rintro ⟨C, hC⟩
  -- At `ε = (|C| + 1)⁻²` the second derivative is `|C| + 1`.
  have hpos : 0 < |C| + 1 := by positivity
  have h := hC (((|C| + 1) ^ 2)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg C])))
  rw [deriv_deriv_sqrt_sin_sq_add_zero (by positivity), sqrt_inv, inv_inv, sqrt_sq hpos.le,
    abs_of_pos hpos] at h
  linarith [le_abs_self C]

/-- For `ε = 0` the square root `√(sin² x) = |sin x|` is not differentiable at `0`. -/
theorem not_differentiableAt_sqrt_sin_sq : ¬ DifferentiableAt ℝ (fun x ↦ √(sin x ^ 2)) 0 := by
  intro hd
  have heq : (fun x ↦ √(sin x ^ 2)) = fun x ↦ |sin x| := funext fun x ↦ sqrt_sq_eq_abs _
  rw [heq] at hd
  have hmin : IsLocalMin (fun x ↦ |sin x|) 0 :=
    Filter.Eventually.of_forall fun x ↦ by simp
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have hright : HasDerivWithinAt (fun x ↦ |sin x|) 1 (Set.Icc 0 (π / 2)) 0 := by
    have h := (hasDerivAt_sin 0).hasDerivWithinAt (s := Set.Icc 0 (π / 2))
    rw [cos_zero] at h
    exact h.congr (fun x hx ↦ abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.left
      (by linarith [hx.right, pi_pos]))) (by simp)
  have h1 := (uniqueDiffOn_Icc hπ 0 ⟨le_rfl, hπ.le⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hright
  rw [hmin.deriv_eq_zero] at h1
  exact zero_ne_one h1

end TauCeti.Examples.SymmetricHyperbolicSqrtDerivative
