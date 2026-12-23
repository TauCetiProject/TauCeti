/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Cartan
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Moving a local Smith type by an elementary rational gauge

For `G` diagonal with `(X - a)^m` in one position and ones elsewhere, the new matrix is
`G(qX) A G(X)⁻¹`. Suppose `A G(X)⁻¹` at `a` and `A` at the point `a/q` are integral
isomorphisms. The local Smith type at `a` moves to `a/q`. All other finite places retain
their types. The cases `m = 1` and `m = -1` move a simple zero and a simple pole, respectively.

Use `TauCeti.Place.cartanExponents_mul_diagGL_mulSingle_inv_eq_zero` to check the frame
condition from the determinant order and integrality of the divided column and the other columns.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016** (2016).
-/

public noncomputable section

open Matrix TauCeti Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open Polynomial Place

variable {K : Type*} [Field K] {n : ℕ} (i : Fin n) (q : Kˣ) (a : K) (m : ℤ)
  (A : GL (Fin n) (RatFunc K))

local notation "D" => Matrix.GeneralLinearGroup.diagonal
/-- The linear factor at a rational point as a unit in the function field. -/
def XSubCUnit : (RatFunc K)ˣ :=
  Units.mk0 (_root_.RatFunc.X - _root_.RatFunc.C a) (X_sub_C_ne_zero a)

@[simp] theorem val_XSubCUnit :
    (XSubCUnit a : RatFunc K) = _root_.RatFunc.X - _root_.RatFunc.C a :=
  Units.val_mk0 _

/-- Dilation on the multiplicative group of the function field. -/
def rescaleUnits : (RatFunc K)ˣ →* (RatFunc K)ˣ :=
  Units.map (rescale q : RatFunc K →* RatFunc K)

/-- The finite rational place with coordinate `a`. -/
abbrev finitePlace : Place K (RatFunc K) := adicOfIrreducible (irreducible_X_sub_C a)

private theorem val_rescaleUnits_XSubCUnit :
    (rescaleUnits q (XSubCUnit a) : RatFunc K) =
      _root_.RatFunc.C (q : K) * _root_.RatFunc.X - _root_.RatFunc.C a := by
  simp [rescaleUnits, Units.coe_map, rescale_X, rescale_C]

/-- Dilation moves the divisor of the integer power of a linear factor. -/
theorem ord_rescale_X_sub_C_zpow (P : Place K (RatFunc K)) :
    P.ord (rescaleUnits q (XSubCUnit a ^ m) : RatFunc K) =
      m * P.ord (_root_.RatFunc.X - _root_.RatFunc.C (a / q)) := by
  have he : (rescaleUnits q (XSubCUnit a) : RatFunc K) =
      algebraMap K (RatFunc K) q * (_root_.RatFunc.X - _root_.RatFunc.C (a / q)) := by
    rw [val_rescaleUnits_XSubCUnit, mul_sub, _root_.RatFunc.algebraMap_eq_C,
      ← map_mul, mul_div_cancel₀ _ q.ne_zero]
  rw [map_zpow, Units.val_zpow_eq_zpow_val, P.ord_zpow, he, P.ord_mul
    ((_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr q.ne_zero)
    (X_sub_C_ne_zero _), P.ord_algebraMap, zero_add]

/-- The gauge transform `G(qX) A G(X)⁻¹` of `A`, where `G` is diagonal with `(X - a)^m`
in coordinate `i` and ones elsewhere. -/
def elementaryGaugeTransform : GL (Fin n) (RatFunc K) :=
  D (Pi.mulSingle i (rescaleUnits q (XSubCUnit a ^ m))) * A *
    (D (Pi.mulSingle i (XSubCUnit a ^ m)))⁻¹

/-- The elementary transformation has the form `G(qX) A G(X)⁻¹`. -/
theorem elementaryGaugeTransform_eq_map_mul_mul_inv :
    let G := D (Pi.mulSingle i (XSubCUnit a ^ m))
    elementaryGaugeTransform i q a m A =
      GeneralLinearGroup.map (AlgEquiv.toRingEquiv (rescale q)).toRingHom G * A * G⁻¹ := by
  dsimp only [elementaryGaugeTransform]
  rw [map_diagGL]
  congr 3
  ext j : 1
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    exact Units.ext (by simp [rescaleUnits, Units.coe_map])
  simp [h]

@[simp] theorem elementaryGaugeTransform_zero : elementaryGaugeTransform i q a 0 A = A := by
  simp [elementaryGaugeTransform]

/-- Successive transformations at the same coordinate and point add their exponents. -/
theorem elementaryGaugeTransform_elementaryGaugeTransform (m' : ℤ) :
    elementaryGaugeTransform i q a m (elementaryGaugeTransform i q a m' A) =
      elementaryGaugeTransform i q a (m + m') A := by
  simp only [elementaryGaugeTransform, _root_.zpow_add, map_mul, Pi.mulSingle_mul,
    _root_.mul_inv_rev, mul_assoc]

@[simp] theorem elementaryGaugeTransform_neg_elementaryGaugeTransform :
    elementaryGaugeTransform i q a (-m) (elementaryGaugeTransform i q a m A) = A := by
  rw [elementaryGaugeTransform_elementaryGaugeTransform, neg_add_cancel,
    elementaryGaugeTransform_zero]

@[simp] theorem elementaryGaugeTransform_elementaryGaugeTransform_neg :
    elementaryGaugeTransform i q a m (elementaryGaugeTransform i q a (-m) A) = A := by
  rw [elementaryGaugeTransform_elementaryGaugeTransform, add_neg_cancel,
    elementaryGaugeTransform_zero]

/-- The determinant acquires the factor `((qX - a)/(X - a))^m`. -/
theorem det_elementaryGaugeTransform :
    (elementaryGaugeTransform i q a m A).val.det =
      ((_root_.RatFunc.C (q : K) * _root_.RatFunc.X - _root_.RatFunc.C a) /
        (_root_.RatFunc.X - _root_.RatFunc.C a)) ^ m * A.val.det := by
  unfold elementaryGaugeTransform
  rw [← val_det_apply, map_mul, map_mul, map_inv, det_diagGL_mulSingle, det_diagGL_mulSingle,
    map_zpow, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, val_det_apply]
  rw [val_rescaleUnits_XSubCUnit, val_XSubCUnit, div_zpow, div_eq_mul_inv, mul_right_comm]

/-- The Smith type is unchanged at every finite place away from the two affected points. -/
theorem cartanExponents_elementaryGaugeTransform_of_ne (P : Place K (RatFunc K))
    (ha : P ≠ (finitePlace a)) (hb : P ≠ (finitePlace (a / q))) (hi : P ≠ infty K) :
    (elementaryGaugeTransform i q a m A).cartanExponents P.integers =
      A.cartanExponents P.integers := by
  apply P.cartanExponents_diagGL_mulSingle_mul_mul_inv_of_ord_eq_zero
  · rw [Units.val_zpow_eq_zpow_val, P.ord_zpow, val_XSubCUnit,
      ord_X_sub_C_eq_zero_of_ne a ha hi, mul_zero]
  · rw [ord_rescale_X_sub_C_zpow, ord_X_sub_C_eq_zero_of_ne _ hb hi, mul_zero]

/-- The elementary transformation moves the Smith type from `a` to `a/q` provided
`A G(X)⁻¹` at `a` and `A` at `a/q` are integral isomorphisms.
If the points coincide these conditions force the exponent to vanish. -/
theorem cartanExponents_elementaryGaugeTransform
    (hA : (A * (D (Pi.mulSingle i (XSubCUnit a ^ m)))⁻¹).cartanExponents
      (finitePlace a).integers = 0)
    (hB : A.cartanExponents (finitePlace (a / q)).integers = 0) :
    (elementaryGaugeTransform i q a m A).cartanExponents (finitePlace a).integers = 0 ∧
      (elementaryGaugeTransform i q a m A).cartanExponents (finitePlace (a / q)).integers =
        A.cartanExponents (finitePlace a).integers := by
  by_cases h : (finitePlace a) = (finitePlace (a / q))
  · rw [← h] at hB
    have hm : m = 0 := by
      have hd := (finitePlace a).sum_cartanExponents_eq_ord_det A
      have he := (finitePlace a).sum_cartanExponents_eq_ord_det
        (A * (D (Pi.mulSingle i (XSubCUnit a ^ m)))⁻¹)
      simp only [hB, Pi.zero_apply, Finset.sum_const_zero] at hd
      simp only [hA, Pi.zero_apply, Finset.sum_const_zero] at he
      rw [ord_det_mul_diagGL_mulSingle_inv, ← hd, Units.val_zpow_eq_zpow_val,
        val_XSubCUnit, ord_zpow, ord_adicOfIrreducible_X_sub_C_self] at he
      omega
    rw [← h]
    simp [hm, hB]
  refine cartanExponents_diagGL_mulSingle_mul_mul_inv_eq_zero_and_eq _ _ _ _ _ _ ?_ ?_ ?_ hA hB
  · rw [Units.val_zpow_eq_zpow_val, val_XSubCUnit, ord_zpow, ord_X_sub_C_eq_zero_of_ne _
      (Ne.symm h) (adicOfIrreducible_ne_infty _), mul_zero]
  · rw [ord_rescale_X_sub_C_zpow, ord_X_sub_C_eq_zero_of_ne _ h
      (adicOfIrreducible_ne_infty _), mul_zero]
  · rw [ord_rescale_X_sub_C_zpow, Units.val_zpow_eq_zpow_val, val_XSubCUnit, ord_zpow,
      ord_adicOfIrreducible_X_sub_C_self, ord_adicOfIrreducible_X_sub_C_self]

end TauCeti.RatFunc
