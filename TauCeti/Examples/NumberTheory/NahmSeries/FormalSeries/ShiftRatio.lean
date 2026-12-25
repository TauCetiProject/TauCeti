/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.ShiftRatio
import Mathlib.Tactic.FinCases

/-!
# Shift ratios of the formal Nahm series for small matrices

* For `A = 0` the shift ratio at a unit vector is `1 - t j`, and the one at its negative is the
  inverse of `1 - q⁻¹ t j`. For `q = -1` the orbit of length `2` is
  `(1 - t j)(1 + t j) = 1 - t j ^ 2`.
* For `A = 1` the shift ratio at a unit vector is the inverse of `1 - q t j`, and for `q = -1` the
  orbit of length `2` is the inverse of `1 - t j ^ 2`.
* For `A = !![2, 1; 1, 1]` the coefficient of `t₀ t₁` in the shift ratio at the first unit vector
  is `-q ^ 3`. It would be `0` if the `q`-difference equation shifted by the diagonal entry of `A`
  alone instead of by a whole column.

## Main results

* `TauCeti.Examples.nahmShiftRatio_isSymm_zero_single`,
  `TauCeti.Examples.nahmShiftRatio_isSymm_zero_neg_single_mul`,
  `TauCeti.Examples.nahmShiftRatio_isSymm_zero_two_nsmul_single`: the case `A = 0`.
* `TauCeti.Examples.nahmShiftRatio_isSymm_one_single_mul`,
  `TauCeti.Examples.nahmShiftRatio_isSymm_one_two_nsmul_single_mul`: the case `A = 1`.
* `TauCeti.Examples.coeff_nahmShiftRatio_two_one_one_one`: the mixed coefficient.
-/

public section

open Matrix MvPowerSeries

namespace TauCeti.Examples

variable {ι R : Type*} [DecidableEq ι] [Finite ι] [CommRing R]

/-- For `A = 0` the shift ratio at a unit vector is `1 - t j`. -/
theorem nahmShiftRatio_isSymm_zero_single (q : Rˣ) (j : ι) :
    (isSymm_zero : (0 : Matrix ι ι ℤ).IsSymm).nahmShiftRatio q (Pi.single j 1) = 1 - X j := by
  have h := (isSymm_zero : (0 : Matrix ι ι ℤ).IsSymm).one_sub_nahmShiftRatio_single q j
  have hcol : (0 : Matrix ι ι ℤ).col j = 0 := by ext; simp
  rw [hcol, IsSymm.nahmShiftRatio_zero, Matrix.zero_apply, _root_.zpow_zero, Units.val_one, map_one,
    one_mul, mul_one] at h
  rw [← h, sub_sub_cancel]

/-- For `A = 0` the shift ratio at the negative of a unit vector is the inverse of
`1 - q⁻¹ * t j`. -/
theorem nahmShiftRatio_isSymm_zero_neg_single_mul (q : Rˣ) (j : ι) :
    (isSymm_zero : (0 : Matrix ι ι ℤ).IsSymm).nahmShiftRatio q (-Pi.single j 1) *
      (1 - C ((q⁻¹ : Rˣ) : R) * X j) = 1 := by
  have h := (isSymm_zero : (0 : Matrix ι ι ℤ).IsSymm).nahmShiftRatio_mul_torusScale_neg q
    (-Pi.single j 1)
  rw [neg_neg, nahmShiftRatio_isSymm_zero_single, map_sub, map_one, torusScale_X] at h
  simpa using h

/-- For `A = 0` and `q = -1` the orbit of length `2` is `1 - t j ^ 2`. -/
theorem nahmShiftRatio_isSymm_zero_two_nsmul_single (j : ι) :
    (isSymm_zero : (0 : Matrix ι ι ℤ).IsSymm).nahmShiftRatio (-1 : Rˣ) (2 • Pi.single j 1) =
      1 - X j ^ 2 := by
  rw [IsSymm.nahmShiftRatio_nsmul, Finset.prod_range_succ, Finset.prod_range_one,
    nahmShiftRatio_isSymm_zero_single]
  simp only [zero_smul, torusScale_zero, RingHom.id_apply, one_smul, map_sub, map_one, torusScale_X,
    Pi.single_eq_same, zpow_one, Units.val_neg, Units.val_one, map_neg]
  ring

/-- For `A = 1` the shift ratio at a unit vector is the inverse of `1 - q * t j`. -/
theorem nahmShiftRatio_isSymm_one_single_mul (q : Rˣ) (j : ι) :
    (isSymm_one : (1 : Matrix ι ι ℤ).IsSymm).nahmShiftRatio q (Pi.single j 1) *
      (1 - C (q : R) * X j) = 1 := by
  have h := (isSymm_one : (1 : Matrix ι ι ℤ).IsSymm).one_sub_nahmShiftRatio_single q j
  have hcol : (1 : Matrix ι ι ℤ).col j = Pi.single j 1 := by
    ext i
    simp [Matrix.one_apply, Pi.single_apply]
  rw [hcol, Matrix.one_apply_eq, zpow_one, Units.val_neg, map_neg] at h
  linear_combination -h

/-- For `A = 1` and `q = -1` the orbit of length `2` is the inverse of `1 - t j ^ 2`. -/
theorem nahmShiftRatio_isSymm_one_two_nsmul_single_mul (j : ι) :
    (isSymm_one : (1 : Matrix ι ι ℤ).IsSymm).nahmShiftRatio (-1 : Rˣ) (2 • Pi.single j 1) *
      (1 - X j ^ 2) = 1 := by
  have h := nahmShiftRatio_isSymm_one_single_mul (-1 : Rˣ) j
  have h' := congrArg (torusScale (-1 : Rˣ) (Pi.single j 1)) h
  rw [IsSymm.nahmShiftRatio_nsmul, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [map_mul, map_sub, map_one, torusScale_X, Pi.single_eq_same, zpow_one,
    Units.val_neg, Units.val_one, map_neg, zero_smul, one_smul, torusScale_zero,
    RingHom.id_apply] at h h' ⊢
  linear_combination h' + torusScale (-1 : Rˣ) (Pi.single j 1)
    ((isSymm_one : (1 : Matrix ι ι ℤ).IsSymm).nahmShiftRatio (-1 : Rˣ) (Pi.single j 1)) *
      (1 - X j) * h

/-- The matrix `!![2, 1; 1, 1]` is symmetric. -/
theorem isSymm_two_one_one_one : !![(2 : ℤ), 1; 1, 1].IsSymm := by decide

/-- A multiple of `t₀` has no term `t₁`. -/
private theorem coeff_single_one_C_mul_X_zero_mul (c : R) (f : MvPowerSeries (Fin 2) R) :
    coeff (Finsupp.single 1 1) (C c * X 0 * f) = 0 :=
  X_dvd_iff.1 ((dvd_mul_left _ _).mul_right _) _ (by simp)

/-- For `A = !![2, 1; 1, 1]` the coefficient of `t₀ t₁` in the shift ratio at the first unit vector
is `-q ^ 3`. -/
theorem coeff_nahmShiftRatio_two_one_one_one (q : Rˣ) :
    coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (isSymm_two_one_one_one.nahmShiftRatio q (Pi.single 0 1)) = -(q : R) ^ 3 := by
  have h₀ := isSymm_two_one_one_one.one_sub_nahmShiftRatio_single q 0
  have h₁ := isSymm_two_one_one_one.nahmShiftRatio_add_single q (2 • Pi.single 0 1) 1
  have h₂ := isSymm_two_one_one_one.nahmShiftRatio_add_single q (Pi.single 0 1) 0
  have hcol : !![(2 : ℤ), 1; 1, 1].col 0 = 2 • Pi.single 0 1 + Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  -- The coefficients of `t₁` in the shift ratios at `(1, 0)`, `(2, 0)` and `(2, 1)`.
  have c₀ : coeff (Finsupp.single 1 1)
      (isSymm_two_one_one_one.nahmShiftRatio q (Pi.single 0 1)) = 0 := by
    rw [← sub_sub_cancel 1 (IsSymm.nahmShiftRatio _ q (Pi.single 0 1)), h₀, map_sub,
      coeff_single_one_C_mul_X_zero_mul, sub_zero, coeff_one, ite_eq_right (by simp)]
  have c₁ : coeff (Finsupp.single 1 1)
      (isSymm_two_one_one_one.nahmShiftRatio q (2 • Pi.single 0 1)) = 0 := by
    rw [two_nsmul, h₂, map_sub, c₀, coeff_single_one_C_mul_X_zero_mul, sub_zero]
  have c₂ : coeff (Finsupp.single 1 1)
      (isSymm_two_one_one_one.nahmShiftRatio q (2 • Pi.single 0 1 + Pi.single 1 1)) = q := by
    have hX (f : MvPowerSeries (Fin 2) R) :
        coeff (Finsupp.single 1 1) (X 1 * f) = constantCoeff f := by
      simpa [X_def] using coeff_add_monomial_mul (Finsupp.single 1 1) 0 f 1
    rw [h₁, map_sub, c₁, mul_assoc, coeff_C_mul, hX, IsSymm.constantCoeff_nahmShiftRatio]
    simp
  rw [← sub_sub_cancel 1 (IsSymm.nahmShiftRatio _ q (Pi.single 0 1)), h₀, hcol, map_sub, mul_assoc,
    coeff_C_mul, X_def, coeff_add_monomial_mul, c₂, coeff_one, ite_eq_right (by simp)]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one, zpow_ofNat, even_two,
    Even.neg_pow, Units.val_pow_eq_pow_val]
  ring

end TauCeti.Examples
