/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder

/-!
# Spherical Bessel functions

We define `Complex.sphericalBesselJ` and `Complex.sphericalBesselY` by regularized
hypergeometric series. The evaluations in `TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder`
give `Complex.sphericalBesselJ_zero_eq_sin_div` and
`Complex.sphericalBesselY_zero_eq_neg_cos_div`.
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
@[simp] theorem sphericalBesselJ_apply (n : ℕ) (z : ℂ) :
    sphericalBesselJ n z = (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ n *
      regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-(z / 2) ^ 2) := by rfl

/-- The regularized `₀F₁` expression for `sphericalBesselY n z`. -/
@[simp] theorem sphericalBesselY_apply (n : ℕ) (z : ℂ) :
    sphericalBesselY n z =
      (-1 : ℂ) ^ (n + 1) * (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ (-((n : ℤ) + 1)) *
        regularizedHGFun 0 {1 / 2 - (n : ℂ)} (-(z / 2) ^ 2) := by rfl

/-- For `z ≠ 0`, the order-zero spherical Bessel function of the first kind is `sin z / z`
(DLMF 10.49.3). -/
theorem sphericalBesselJ_zero_eq_sin_div {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ 0 z = sin z / z := by
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz two_ne_zero))
  have hsq : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, Nat.cast_ofNat, pow_two] using
      cpow_nat_inv_pow (z / 2) (n := 2) (by decide)
  have h : besselJ (1 / 2) z * ((Real.sqrt Real.pi : ℂ) * (z / 2) ^ (1 / 2 : ℂ)) =
      sin z :=
    (eq_div_iff (mul_ne_zero hπ hq)).mp (besselJ_one_half_eq_sin_div z)
  have horder : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  simp only [besselJ_def, horder] at h
  rw [eq_div_iff hz]
  norm_num only [sphericalBesselJ_apply, pow_zero, mul_one, Nat.cast_zero, zero_add]
  linear_combination h -
    ((Real.sqrt Real.pi : ℂ) * regularizedHGFun 0 {3 / 2} (-(z / 2) ^ 2)) * hsq

/-- The order-zero spherical Bessel function of the second kind is `-cos z / z`
(DLMF 10.49.5), with both sides totalized to zero at `z = 0`. -/
theorem sphericalBesselY_zero_eq_neg_cos_div (z : ℂ) : sphericalBesselY 0 z = -cos z / z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sphericalBesselY_apply]
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz two_ne_zero))
  have h : besselJ (-(1 / 2)) z * ((Real.sqrt Real.pi : ℂ) * (z / 2) ^ (1 / 2 : ℂ)) =
      cos z :=
    (eq_div_iff (mul_ne_zero hπ hq)).mp (besselJ_neg_one_half_eq_cos_div z)
  have horder : -(1 / 2 : ℂ) + 1 = 1 / 2 := by norm_num
  simp only [besselJ_def, horder, cpow_neg] at h
  rw [← h]
  norm_num only [sphericalBesselY_apply, zero_add, pow_one, Nat.cast_zero, sub_zero, zpow_neg,
    zpow_one]
  field_simp

end Complex
