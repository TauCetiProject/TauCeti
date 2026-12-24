/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Elementary rational gauges for matrix difference systems

The diagonal gauge with entry `(X - a)^m` at coordinate `i` acts by
`G(qX) A G(X)⁻¹`. For fixed `i` and `a` these transformations compose by adding
exponents. Their determinant multiplier is the corresponding ratio of linear factors.

## Main results

* `TauCeti.RatFunc.elementaryGaugeTransform_elementaryGaugeTransform` adds exponents.
* `TauCeti.RatFunc.det_elementaryGaugeTransform` computes the determinant.
-/

public noncomputable section

open Matrix TauCeti Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open _root_.Polynomial

variable {K : Type*} [Field K] {n : ℕ} (i : Fin n) (q : Kˣ) (a : K) (m : ℤ)
  (A : GL (Fin n) (RatFunc K))

local notation "D" => Matrix.GeneralLinearGroup.diagonal

local notation "U" => polyUnit (_root_.Polynomial.X - _root_.Polynomial.C a)
  (_root_.Polynomial.X_sub_C_ne_zero a)

/-- The gauge transform `G(qX) A G(X)⁻¹` of `A`, where `G` is diagonal with `(X - a)^m`
in coordinate `i` and ones elsewhere. -/
def elementaryGaugeTransform : GL (Fin n) (RatFunc K) :=
  (MatrixDifferenceSystem.gauge
    (σ := (rescale q).toRingHom) ⟨n, A⟩ (D (Pi.mulSingle i (U ^ m)))).matrix

/-- The elementary transform is the matrix of the diagonal gauge on the difference system. -/
theorem elementaryGaugeTransform_eq_gauge_matrix :
    elementaryGaugeTransform i q a m A =
      (MatrixDifferenceSystem.gauge
        (σ := (rescale q).toRingHom) ⟨n, A⟩ (D (Pi.mulSingle i (U ^ m)))).matrix := by rfl

/-- The two diagonal factors of the elementary gauge in the chosen coordinate. -/
theorem elementaryGaugeTransform_eq_diagGL_mul_mul_inv :
    elementaryGaugeTransform i q a m A =
      D (Pi.mulSingle i (Units.map (rescale q : RatFunc K →* RatFunc K) (U ^ m))) * A *
        (D (Pi.mulSingle i (U ^ m)))⁻¹ := by
  rw [elementaryGaugeTransform_eq_gauge_matrix, MatrixDifferenceSystem.gauge_matrix,
    RingHom.unitsMap_mapMatrix_diagGL]
  -- Both coercions to monoid homomorphisms evaluate by applying the same algebra equivalence.
  have h : ((rescale q).toRingHom : RatFunc K →* RatFunc K) =
      (rescale q : RatFunc K →* RatFunc K) :=
    MonoidHom.ext fun _ ↦ rfl
  let f := Units.map (rescale q : RatFunc K →* RatFunc K)
  rw [h, ← Pi.mulSingle_op (fun _ : Fin n ↦ f) (fun _ ↦ map_one f)]
  -- The diagonal entries reduce to the pointwise map on units on both sides.
  rfl

@[simp] theorem elementaryGaugeTransform_zero : elementaryGaugeTransform i q a 0 A = A := by
  simp [elementaryGaugeTransform_eq_diagGL_mul_mul_inv]

/-- Successive transformations at the same coordinate and point add their exponents. -/
@[simp] theorem elementaryGaugeTransform_elementaryGaugeTransform (m' : ℤ) :
    elementaryGaugeTransform i q a m (elementaryGaugeTransform i q a m' A) =
      elementaryGaugeTransform i q a (m + m') A := by
  simp only [elementaryGaugeTransform_eq_diagGL_mul_mul_inv, _root_.zpow_add, map_mul,
    Pi.mulSingle_mul, _root_.mul_inv_rev, mul_assoc]

/-- The determinant acquires the factor `((qX - a)/(X - a))^m`. -/
theorem det_elementaryGaugeTransform :
    (elementaryGaugeTransform i q a m A).val.det =
      ((_root_.RatFunc.C (q : K) * _root_.RatFunc.X - _root_.RatFunc.C a) /
        (_root_.RatFunc.X - _root_.RatFunc.C a)) ^ m * A.val.det := by
  -- The size of the gauged system reduces to the original matrix size.
  erw [elementaryGaugeTransform_eq_gauge_matrix, ← val_det_apply, ← val_det_apply,
    MatrixDifferenceSystem.det_gauge_matrix, det_diagGL_mulSingle, div_zpow]
  simp [Units.coe_map, coe_polyUnit, _root_.RatFunc.algebraMap_X, _root_.RatFunc.algebraMap_C,
    div_eq_mul_inv, val_det_apply]
  ring

end TauCeti.RatFunc
