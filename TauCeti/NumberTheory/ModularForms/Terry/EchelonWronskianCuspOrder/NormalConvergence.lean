/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.GlobalBlockEchelon
public import Mathlib.RingTheory.LaurentSeries

/-!
# The formal Laurent determinant at a cusp

This file isolates the algebraic part of the normally convergent Laurent expansion argument.
After the integral leading power in each row has been removed, the determinant has exactly the
sum of those powers.  The only remaining input is nonvanishing of the constant determinant of
the normalized power-series matrix.
-/

public noncomputable section

namespace TauCeti.EchelonWronskian

open scoped Matrix

/-- Multiply row `i` of a power-series matrix by the Laurent monomial `X ^ nu i`. -/
@[expose]
public def shiftedLaurentMatrix {n : ℕ} (nu : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ)) :
    Matrix (Fin n) (Fin n) (LaurentSeries ℂ) :=
  Matrix.of fun i j ↦ HahnSeries.single (nu i) 1 *
    HahnSeries.ofPowerSeries ℤ ℂ (B i j)

@[simp]
theorem shiftedLaurentMatrix_apply {n : ℕ} (nu : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ)) (i j : Fin n) :
    shiftedLaurentMatrix nu B i j = HahnSeries.single (nu i) 1 *
      HahnSeries.ofPowerSeries ℤ ℂ (B i j) := rfl

private theorem prod_laurent_single {n : ℕ} (nu : Fin n → ℤ) :
    (∏ i, HahnSeries.single (nu i) (1 : ℂ)) =
      HahnSeries.single (∑ i, nu i) (1 : ℂ) := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih]
      rw [HahnSeries.single_mul_single, one_mul]

/-- Factoring the integral leading monomial from every row factors their product from the
determinant. -/
theorem det_shiftedLaurentMatrix {n : ℕ} (nu : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ)) :
    (shiftedLaurentMatrix nu B).det =
      HahnSeries.single (∑ i, nu i) 1 *
        HahnSeries.ofPowerSeries ℤ ℂ B.det := by
  let f := HahnSeries.ofPowerSeries ℤ ℂ
  calc
    (shiftedLaurentMatrix nu B).det =
        (∏ i, HahnSeries.single (nu i) (1 : ℂ)) * (f.mapMatrix B).det := by
      exact Matrix.det_mul_column (fun i ↦ HahnSeries.single (nu i) 1) (f.mapMatrix B)
    _ = HahnSeries.single (∑ i, nu i) 1 * (f.mapMatrix B).det := by
      rw [prod_laurent_single]
    _ = HahnSeries.single (∑ i, nu i) 1 * f B.det := by
      rw [RingHom.map_det]

/-- A power series with nonzero constant coefficient has order zero in the Laurent series ring. -/
theorem order_ofPowerSeries_eq_zero (P : PowerSeries ℂ)
    (hconst : P.constantCoeff ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ P).order = 0 := by
  have hP : P ≠ 0 := by
    intro hzero
    apply hconst
    rw [hzero]
    simp
  have hcoe : HahnSeries.ofPowerSeries ℤ ℂ P ≠ 0 := by
    intro hzero
    apply hP
    apply HahnSeries.ofPowerSeries_injective (R := ℂ) (Γ := ℤ)
    simpa using hzero
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    have hc : (HahnSeries.ofPowerSeries ℤ ℂ P).coeff ((0 : ℕ) : ℤ) ≠ 0 := by
      rw [HahnSeries.ofPowerSeries_apply_coeff (R := ℂ) (Γ := ℤ) P 0,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hconst
    simpa using hc
  · apply (HahnSeries.le_order_iff_forall hcoe).2
    intro j hj
    rw [PowerSeries.coeff_coe]
    simp [hj]

/-- If the determinant of the normalized power-series matrix has nonzero constant term, then
the shifted Laurent determinant has exactly the sum of the integral row orders. -/
theorem order_det_shiftedLaurentMatrix {n : ℕ} (nu : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ))
    (hconst : B.det.constantCoeff ≠ 0) :
    (shiftedLaurentMatrix nu B).det.order = ∑ i, nu i := by
  have hdet : B.det ≠ 0 := by
    intro hzero
    apply hconst
    rw [hzero]
    simp
  have hcoe : HahnSeries.ofPowerSeries ℤ ℂ B.det ≠ 0 := by
    intro hzero
    apply hdet
    apply HahnSeries.ofPowerSeries_injective (R := ℂ) (Γ := ℤ)
    simpa using hzero
  rw [det_shiftedLaurentMatrix]
  rw [HahnSeries.order_mul_of_ne_zero]
  · rw [HahnSeries.order_single one_ne_zero,
      order_ofPowerSeries_eq_zero B.det hconst, add_zero]
  · exact mul_ne_zero (by simp) (HahnSeries.leadingCoeff_ne_zero.mpr hcoe)

/-- The coefficient at the sum of the row shifts is the constant determinant of the normalized
power-series matrix. -/
theorem coeff_sum_det_shiftedLaurentMatrix {n : ℕ} (nu : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ)) :
    (shiftedLaurentMatrix nu B).det.coeff (∑ i, nu i) = B.det.constantCoeff := by
  rw [det_shiftedLaurentMatrix, HahnSeries.coeff_single_mul, sub_self, one_mul]
  change ((B.det : LaurentSeries ℂ).coeff 0) = B.det.constantCoeff
  rw [PowerSeries.coeff_coe]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The constant term of a power-series determinant is the determinant of the entrywise constant
terms. -/
theorem constantCoeff_det {n : ℕ} (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ)) :
    B.det.constantCoeff =
      (Matrix.of fun i j ↦ (B i j).constantCoeff).det := by
  exact PowerSeries.constantCoeff.map_det B

/-- Exact order and exact leading coefficient after the analytic/recurrence layer identifies the
entrywise constants with the changing-weight Serre leading matrix.  Nonvanishing is derived from
the Vandermonde hypotheses; it is not an extra determinant assumption. -/
theorem exact_det_shiftedLaurentMatrix_of_serreLeading {n : ℕ} (nu : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ)) (width weight : ℂ)
    (alpha c : Fin n → ℂ)
    (hleading : ∀ i j, (B i j).constantCoeff =
      c i * (serreLeadingPolynomial weight j).eval (alpha i / width))
    (hwidth : width ≠ 0) (halpha : Function.Injective alpha) (hc : ∀ i, c i ≠ 0) :
    (shiftedLaurentMatrix nu B).det.order = ∑ i, nu i ∧
      (shiftedLaurentMatrix nu B).det.coeff (∑ i, nu i) =
        width⁻¹ ^ n.choose 2 * (∏ i, c i) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i) := by
  have hmatrix : (Matrix.of fun i j ↦ (B i j).constantCoeff) =
      serreLeadingMatrix n width weight alpha c := by
    ext i j
    rw [serreLeadingMatrix_apply]
    exact hleading i j
  have hconst : B.det.constantCoeff ≠ 0 := by
    rw [constantCoeff_det, hmatrix]
    exact det_serreLeadingMatrix_ne_zero n hwidth halpha hc
  constructor
  · exact order_det_shiftedLaurentMatrix nu B hconst
  · rw [coeff_sum_det_shiftedLaurentMatrix, constantCoeff_det, hmatrix,
      det_serreLeadingMatrix_exact]

end TauCeti.EchelonWronskian

end
