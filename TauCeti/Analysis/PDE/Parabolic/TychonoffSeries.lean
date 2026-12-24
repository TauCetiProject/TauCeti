/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.TychonoffSolution
import TauCeti.Analysis.SpecialFunctions.Exp.RpowMul

/-!
# Sharper bounds for Tychonoff's profile and the sum of Tychonoff's series

`TauCeti.Analysis.PDE.Parabolic.TychonoffSolution` defines Tychonoff's profile
`φ(t) = exp (-1 / t²)` (extended by `0` for `t ≤ 0`, `TauCeti.PDE.tychonoffProfile`) and
Tychonoff's series `TauCeti.PDE.tychonoffSolution`, and proves the Gevrey bound
`|φ⁽ᵏ⁾(t)| ≤ 3ᵏ k! √(k!)`. This file sharpens that bound to

`|φ⁽ᵏ⁾(t)| ≤ k! √(9k / e)ᵏ`,

by maximizing `σᵏ exp (-2σ² / 9)` over `σ = 1 / t > 0`
(`TauCeti.isGreatest_rpow_mul_exp_neg_mul_sq`) in Cauchy's estimate
`|φ⁽ᵏ⁾(t)| ≤ k! (2 / t)ᵏ exp (-2 / (9 t²))`
(`TauCeti.PDE.abs_iteratedDeriv_tychonoffProfile_le_of_pos`).
Since `kᵏ / eᵏ ≤ k!`, this improves the factor `3ᵏ √(k!)` to `3ᵏ √(kᵏ / eᵏ)`.

## Main declarations

All declarations are in the `TauCeti.PDE` namespace.

* `tychonoffProfile_nonneg`: the profile is nonnegative.
* `hasDerivAt_iteratedDeriv_tychonoffProfile`: the `k`-th derivative of the profile has the
  `(k + 1)`-st as its derivative at every point, including `0`.
* `abs_iteratedDeriv_tychonoffProfile_le_sqrt`: the sharper uniform Gevrey bound.
* `hasSum_tychonoffSolution`: Tychonoff's series sums to `tychonoffSolution`.

## References

* S. Angenent, *The Tychonov solution*, lecture notes for Math 819, University of Wisconsin,
  2016, equations (1)–(3).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open scoped Nat ContDiff

/-- Tychonoff's profile is nonnegative. -/
theorem tychonoffProfile_nonneg (t : ℝ) : 0 ≤ tychonoffProfile t := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (tychonoffProfile_pos ht).le
  · exact (tychonoffProfile_of_nonpos ht).ge

/-- The `k`-th derivative of Tychonoff's profile has derivative the `(k + 1)`-st at every point,
including `0`. -/
theorem hasDerivAt_iteratedDeriv_tychonoffProfile (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k tychonoffProfile)
      (iteratedDeriv (k + 1) tychonoffProfile t) t := by
  rw [iteratedDeriv_succ]
  exact (contDiff_tychonoffProfile.differentiable_iteratedDeriv k
    (by simp) t).hasDerivAt

/-- `σᵏ exp (-2σ² / 9) ≤ √(9k / (4e))ᵏ` for `σ ≥ 0`, the maximum over `σ ≥ 0`. -/
private theorem pow_mul_exp_neg_le (k : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    σ ^ k * Real.exp (-(2 / 9 * σ ^ 2)) ≤ √(9 * k / (4 * Real.exp 1)) ^ k := by
  have h := (isGreatest_rpow_mul_exp_neg_mul_sq (a := 2 / 9) (r := k) (by norm_num)
    k.cast_nonneg).2 ⟨σ, hσ, rfl⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast σ]
  convert h using 2 <;> ring

/-- **The sharp uniform Gevrey bound of Tychonoff's profile**: `|φ⁽ᵏ⁾(t)| ≤ k! √(9k / e)ᵏ` for
every real `t`. It improves `TauCeti.PDE.abs_iteratedDeriv_tychonoffProfile_le`, since
`kᵏ / eᵏ ≤ k!`. -/
theorem abs_iteratedDeriv_tychonoffProfile_le_sqrt (k : ℕ) (t : ℝ) :
    |iteratedDeriv k tychonoffProfile t| ≤ k ! * √(9 * k / Real.exp 1) ^ k := by
  rcases lt_or_ge 0 t with ht | ht
  · have h2 : 2 * √(9 * k / (4 * Real.exp 1)) = √(9 * k / Real.exp 1) := by
      rw [show (2 : ℝ) = √(2 ^ 2) by simp, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
      ring
    have heq : (2 / t) ^ k * Real.exp (-2 / (9 * t ^ 2)) =
        2 ^ k * (t⁻¹ ^ k * Real.exp (-(2 / 9 * t⁻¹ ^ 2))) := by
      rw [show -2 / (9 * t ^ 2) = -(2 / 9 * t⁻¹ ^ 2) by ring, div_pow, div_eq_mul_inv, inv_pow]
      ring
    calc |iteratedDeriv k tychonoffProfile t|
        ≤ k ! * ((2 / t) ^ k * Real.exp (-2 / (9 * t ^ 2))) := by
          rw [← mul_assoc]
          exact abs_iteratedDeriv_tychonoffProfile_le_of_pos k ht
      _ = k ! * (2 ^ k * (t⁻¹ ^ k * Real.exp (-(2 / 9 * t⁻¹ ^ 2)))) := by rw [heq]
      _ ≤ k ! * (2 ^ k * √(9 * k / (4 * Real.exp 1)) ^ k) := by
          gcongr
          exact pow_mul_exp_neg_le k (inv_nonneg.2 ht.le)
      _ = k ! * √(9 * k / Real.exp 1) ^ k := by rw [← h2, mul_pow]
  · rw [iteratedDeriv_tychonoffProfile_of_nonpos k ht, abs_zero]
    positivity

/-- Tychonoff's series sums to `TauCeti.PDE.tychonoffSolution` at every point `(t, x)`. -/
theorem hasSum_tychonoffSolution (t x : ℝ) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k tychonoffProfile t * (x ^ (2 * k) / (2 * k)!))
      (tychonoffSolution t x) := by
  rw [tychonoffSolution_eq_tsum]
  exact (summable_tychonoffSolution t x).hasSum

end PDE

end TauCeti
