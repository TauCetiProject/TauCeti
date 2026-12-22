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
local notation "U" => Units.mk0 (_root_.RatFunc.X - _root_.RatFunc.C a) (X_sub_C_ne_zero a)
local notation "σ" => Units.map (rescale q : RatFunc K →* RatFunc K)
local notation "pt(" b ")" => adicOfIrreducible (irreducible_X_sub_C b)

/-- Dilation moves the divisor of the integer power of a linear factor. -/
theorem ord_rescale_X_sub_C_zpow (P : Place K (RatFunc K)) :
    P.ord (σ (U ^ m) : RatFunc K) = m * P.ord (_root_.RatFunc.X - _root_.RatFunc.C (a / q)) := by
  have he : (σ U : RatFunc K) =
      algebraMap K (RatFunc K) q * (_root_.RatFunc.X - _root_.RatFunc.C (a / q)) := by
    change rescale q (_root_.RatFunc.X - _root_.RatFunc.C a) = _
    rw [map_sub, rescale_X, rescale_C, mul_sub, _root_.RatFunc.algebraMap_eq_C,
      ← map_mul, mul_div_cancel₀ _ q.ne_zero]
  rw [map_zpow, Units.val_zpow_eq_zpow_val, P.ord_zpow, he, P.ord_mul
    ((_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr q.ne_zero)
    (X_sub_C_ne_zero _), P.ord_algebraMap, zero_add]

/-- The gauge transformation scaling coordinate `i` by `(X - a)^m`. -/
def elementaryGauge : GL (Fin n) (RatFunc K) :=
  D (Pi.mulSingle i (σ (U ^ m))) * A * (D (Pi.mulSingle i (U ^ m)))⁻¹

/-- The elementary transformation has the form `G(qX) A G(X)⁻¹`. -/
theorem elementaryGauge_eq_map_mul_mul_inv :
    let G := D (Pi.mulSingle i (U ^ m))
    elementaryGauge i q a m A =
      GeneralLinearGroup.map (AlgEquiv.toRingEquiv (rescale q)).toRingHom G * A * G⁻¹ := by
  dsimp only [elementaryGauge]
  rw [map_diagGL]
  congr 3
  ext j : 1
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    rfl
  simp [h]

/-- The opposite exponent gives the inverse transformation. -/
@[simp] theorem elementaryGauge_neg_elementaryGauge :
    elementaryGauge i q a (-m) (elementaryGauge i q a m A) = A := by
  unfold elementaryGauge
  rw [_root_.zpow_neg, map_inv, Pi.mulSingle_inv, Pi.mulSingle_inv, map_inv, map_inv, inv_inv,
    ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]

/-- The determinant acquires the factor `((qX - a)/(X - a))^m`. -/
theorem det_elementaryGauge :
    (elementaryGauge i q a m A).val.det =
      ((_root_.RatFunc.C (q : K) * _root_.RatFunc.X - _root_.RatFunc.C a) /
        (_root_.RatFunc.X - _root_.RatFunc.C a)) ^ m * A.val.det := by
  unfold elementaryGauge
  rw [← val_det_apply, map_mul, map_mul, map_inv, det_diagGL_mulSingle, det_diagGL_mulSingle,
    map_zpow, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, val_det_apply]
  have he : (σ U : RatFunc K) = _root_.RatFunc.C (q : K) * _root_.RatFunc.X -
      _root_.RatFunc.C a := by
    change rescale q (_root_.RatFunc.X - _root_.RatFunc.C a) = _
    rw [map_sub, rescale_X, rescale_C]
  rw [he, Units.val_mk0, div_zpow, div_eq_mul_inv, mul_right_comm]

/-- The Smith type is unchanged at every finite place away from the two affected points. -/
theorem cartanExponents_elementaryGauge_of_ne (P : Place K (RatFunc K))
    (ha : P ≠ pt(a)) (hb : P ≠ pt(a / q)) (hi : P ≠ infty K) :
    (elementaryGauge i q a m A).cartanExponents P.integers = A.cartanExponents P.integers := by
  apply P.cartanExponents_diagGL_mulSingle_mul_mul_inv_of_ord_eq_zero
  · rw [Units.val_zpow_eq_zpow_val, P.ord_zpow, Units.val_mk0,
      ord_X_sub_C_eq_zero_of_ne a ha hi, mul_zero]
  · rw [ord_rescale_X_sub_C_zpow, ord_X_sub_C_eq_zero_of_ne _ hb hi, mul_zero]

/-- In a compatible frame the elementary transformation removes the Smith type at `a`
and reproduces it at `a/q`, provided the matrix at `a/q` is an integral isomorphism.
If the points coincide these conditions force the exponent to vanish. -/
theorem cartanExponents_elementaryGauge
    (hA : (A * (D (Pi.mulSingle i (U ^ m)))⁻¹).cartanExponents (pt(a)).integers = 0)
    (hB : A.cartanExponents (pt(a / q)).integers = 0) :
    (elementaryGauge i q a m A).cartanExponents (pt(a)).integers = 0 ∧
      (elementaryGauge i q a m A).cartanExponents (pt(a / q)).integers =
        A.cartanExponents (pt(a)).integers := by
  by_cases h : pt(a) = pt(a / q)
  · rw [← h] at hB
    have hm : m = 0 := by
      have hd := (pt(a)).sum_cartanExponents_eq_ord_det A
      have he := (pt(a)).sum_cartanExponents_eq_ord_det (A * (D (Pi.mulSingle i (U ^ m)))⁻¹)
      simp only [hB, Pi.zero_apply, Finset.sum_const_zero] at hd
      simp only [hA, Pi.zero_apply, Finset.sum_const_zero] at he
      rw [← val_det_apply, map_mul, map_inv, det_diagGL_mulSingle,
        Units.val_mul, Units.val_inv_eq_inv_val, val_det_apply, (pt(a)).ord_mul A.det_ne_zero
          (inv_ne_zero (Units.ne_zero _)), ← hd, ord_inv, Units.val_zpow_eq_zpow_val,
        Units.val_mk0, ord_zpow, ord_adicOfIrreducible_X_sub_C_self] at he
      omega
    rw [← h]
    simp [hm, elementaryGauge, hB]
  refine cartanExponents_diagGL_mulSingle_transfer _ _ _ _ _ _ ?_ ?_ ?_ hA hB
  · rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ord_zpow, ord_X_sub_C_eq_zero_of_ne _
      (Ne.symm h) (adicOfIrreducible_ne_infty _), mul_zero]
  · rw [ord_rescale_X_sub_C_zpow, ord_X_sub_C_eq_zero_of_ne _ h
      (adicOfIrreducible_ne_infty _), mul_zero]
  · rw [ord_rescale_X_sub_C_zpow, Units.val_zpow_eq_zpow_val, Units.val_mk0, ord_zpow,
      ord_adicOfIrreducible_X_sub_C_self, ord_adicOfIrreducible_X_sub_C_self]

end TauCeti.RatFunc
