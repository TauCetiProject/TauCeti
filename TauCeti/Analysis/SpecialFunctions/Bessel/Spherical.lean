/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument

/-!
# Spherical Bessel functions

We define `Complex.sphericalBesselJ` and `Complex.sphericalBesselY` by regularized
hypergeometric series. The square-argument evaluations in
`TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument` give
`Complex.sphericalBesselJ_zero_eq_sin_div` and `Complex.sphericalBesselY_zero_eq_neg_cos_div`.
-/

public section

namespace Complex

/-- The spherical Bessel function of the first kind, normalized by
`j_n(z) = (√π/2) (z/2)^n ₀F₁(; n + 3/2; −(z/2)^2)` with regularized `₀F₁`
(DLMF 10.47.3 and 10.53.1). -/
noncomputable def sphericalBesselJ (n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ n *
    regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-(z / 2) ^ 2)

/-- The spherical Bessel function of the second kind, normalized by
`y_n(z) = (−1)^(n+1) (√π/2) (z/2)^(−n−1) ₀F₁(; 1/2 − n; −(z/2)^2)` with regularized
`₀F₁` (DLMF 10.47.4). The integer power is totalized at `z = 0`. -/
noncomputable def sphericalBesselY (n : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ (-((n : ℤ) + 1)) *
    regularizedHGFun 0 {1 / 2 - (n : ℂ)} (-(z / 2) ^ 2)

/-- The regularized `₀F₁` expression for `sphericalBesselJ n z`. -/
theorem sphericalBesselJ_def (n : ℕ) (z : ℂ) :
    sphericalBesselJ n z = (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ n *
      regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-(z / 2) ^ 2) := by rfl

/-- The regularized `₀F₁` expression for `sphericalBesselY n z`. -/
theorem sphericalBesselY_def (n : ℕ) (z : ℂ) :
    sphericalBesselY n z =
      (-1 : ℂ) ^ (n + 1) * (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ (-((n : ℤ) + 1)) *
        regularizedHGFun 0 {1 / 2 - (n : ℂ)} (-(z / 2) ^ 2) := by rfl

/-- For `z ≠ 0`, the order-zero spherical Bessel function of the first kind is `sin z / z`
(DLMF 10.49.3). -/
@[simp] theorem sphericalBesselJ_zero_eq_sin_div {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ 0 z = sin z / z := by
  have harg : (z * I) ^ 2 / 4 = -(z / 2) ^ 2 := by
    rw [mul_pow, I_sq]
    ring
  have h := Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four (z * I)
  rw [sinh_mul_I, harg, Gamma_one_half_eq_sqrt] at h
  rw [eq_div_iff hz]
  rw [sphericalBesselJ_def, Nat.cast_zero, zero_add]
  exact mul_right_cancel₀ I_ne_zero (by linear_combination h)

/-- The order-zero spherical Bessel function of the second kind is `-cos z / z`
(DLMF 10.49.5), with both sides totalized to zero at `z = 0`. -/
@[simp] theorem sphericalBesselY_zero_eq_neg_cos_div (z : ℂ) :
    sphericalBesselY 0 z = -cos z / z := by
  have harg : (z * I) ^ 2 / 4 = -(z / 2) ^ 2 := by
    rw [mul_pow, I_sq]
    ring
  have h := Gamma_one_half_mul_regularizedHGFun_sq_div_four (z * I)
  rw [cosh_mul_I, harg, Gamma_one_half_eq_sqrt] at h
  simp only [sphericalBesselY_def, zero_add, pow_one, Nat.cast_zero, sub_zero, zpow_neg,
    zpow_one, ← h, div_eq_mul_inv]
  ring

end Complex
