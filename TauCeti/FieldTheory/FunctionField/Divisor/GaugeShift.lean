/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Determinant divisors of the right-factor gauge

If the characteristic polynomial of `B` splits with roots `aⱼ` counted with multiplicity,
the determinant of `I - X⁻¹ B` has divisor `(∑ j, [aⱼ]) - n [0]`. For a right-factor gauge
shift by `q`, the divisor of the determinant ratio records the displacement
`∑ j, ([q⁻¹ aⱼ] - [aⱼ])`.
-/

public noncomputable section

open Polynomial TauCeti

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The principal divisor of `det (I - X⁻¹ B)` when `B.charpoly = ∏ j, (X - C (a j))`. -/
theorem principal_det_rightFactorGaugeRatFunc (B : Matrix n n K) {a : n → K}
    (hB : B.charpoly = ∏ j, (X - C (a j))) :
    Divisor.principal (IsFunctionField.ratFunc K)
        (Units.mk0 (rightFactorGaugeRatFunc B).det (det_rightFactorGaugeRatFunc_ne_zero B)) =
      (∑ j : n, AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X_sub_C (a j)))) -
        (Fintype.card n : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X (R := K))) := by
  let f (j : n) : (RatFunc K)ˣ := Units.mk0 (algebraMap K[X] (RatFunc K) (X - C (a j)))
    (RatFunc.algebraMap_ne_zero (irreducible_X_sub_C (a j)).ne_zero)
  have hunit : Units.mk0 (rightFactorGaugeRatFunc B).det (det_rightFactorGaugeRatFunc_ne_zero B) =
      (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) ^ (-(Fintype.card n : ℤ)) *
        ∏ j : n, f j := by
    apply Units.ext
    simp [det_rightFactorGaugeRatFunc, hB, map_prod, f, inv_pow]
  have hprod : Divisor.principal (IsFunctionField.ratFunc K) (∏ j : n, f j) =
      ∑ j : n, Divisor.principal (IsFunctionField.ratFunc K) (f j) := by
    rw [← Divisor.principalHom_ofMul, ofMul_prod, map_sum]
    simp_rw [Divisor.principalHom_ofMul]
  have hsum : ∑ j : n, Divisor.principal (IsFunctionField.ratFunc K) (f j) =
      (∑ j : n, AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X_sub_C (a j)))) -
        (Fintype.card n : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty K) := by
    simp_rw [f, Divisor.principal_irreducible (irreducible_X_sub_C _), natDegree_X_sub_C,
      one_nsmul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul]
  rw [hunit, Divisor.principal_mul, Divisor.principal_zpow, hprod, hsum,
    Divisor.principal_X, neg_smul, smul_sub]
  abel

/-- Let `A = M (X I - B)` and `A' = (X I - q⁻¹ B) M`. If `det M ≠ 0` and
`B.charpoly = ∏ j, (X - C (a j))`, then the principal divisor of `det A' / det A` in `K(X)`
is `∑ j, ([q⁻¹ aⱼ] - [aⱼ])`. -/
theorem principal_det_charmatrix_mul_div_det_mul_charmatrix (q : Kˣ)
    (M : Matrix n n K[X]) (B : Matrix n n K)
    {a : n → K} (hB : B.charpoly = ∏ j, (X - C (a j))) (hM : M.det ≠ 0) :
    Divisor.principal (IsFunctionField.ratFunc K)
      (Units.mk0 _ (det_map_charmatrix_mul_ne_zero ((q : K)⁻¹ • B) hM) /
        Units.mk0 _ (det_map_mul_charmatrix_ne_zero B hM)) =
      ∑ j : n, (AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X_sub_C ((q : K)⁻¹ * a j))) -
        AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X_sub_C (a j)))) := by
  have hratio : Units.mk0 _ (det_map_charmatrix_mul_ne_zero ((q : K)⁻¹ • B) hM) /
      Units.mk0 _ (det_map_mul_charmatrix_ne_zero B hM) =
      Units.mk0 (rightFactorGaugeRatFunc ((q : K)⁻¹ • B)).det
        (det_rightFactorGaugeRatFunc_ne_zero _) /
        Units.mk0 (rightFactorGaugeRatFunc B).det (det_rightFactorGaugeRatFunc_ne_zero B) := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mk0, Matrix.map_mul, det_mul,
      det_map_charmatrix_ratFunc, det_rightFactorGaugeRatFunc]
    simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [mul_comm (algebraMap K[X] (RatFunc K) M.det),
      mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hM),
      mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))]
  rw [hratio, Divisor.principal_div,
    principal_det_rightFactorGaugeRatFunc _ (charpoly_smul_eq_prod_X_sub_C hB (q : K)⁻¹),
    principal_det_rightFactorGaugeRatFunc B hB, Finset.sum_sub_distrib]
  abel

end Matrix
