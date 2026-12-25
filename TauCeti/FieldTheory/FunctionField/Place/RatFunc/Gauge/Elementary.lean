/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.ElementaryGauge
public import TauCeti.FieldTheory.FunctionField.Place.Cartan.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Rescale

/-!
# Moving a local Smith type by an elementary rational gauge

For `G` diagonal with `(X - a)^m` in one position and ones elsewhere, the new matrix is
`G(qX) A G(X)⁻¹`. Suppose `A G(X)⁻¹` at `a` and `A` at the point `a/q` are integral
isomorphisms. The local Smith type at `a` moves to `a/q`. All other finite places retain
their types. The cases `m = 1` and `m = -1` move a simple zero and a simple pole, respectively.

Use `TauCeti.Place.cartanExponents_mul_diagGL_mulSingle_inv_eq_zero` to check the frame
condition from the determinant order and integrality of the divided column and the other columns.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954.
-/

public noncomputable section

open Matrix TauCeti Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open _root_.Polynomial Place

variable {K : Type*} [Field K] {n : ℕ} (i : Fin n) (q : Kˣ) (a : K) (m : ℤ)
  (A : GL (Fin n) (RatFunc K))

local notation "D" => Matrix.GeneralLinearGroup.diagonal
local notation "pt(" b ")" => adicOfIrreducible (irreducible_X_sub_C b)

local notation "U" => polyUnit (_root_.Polynomial.X - _root_.Polynomial.C a)
  (_root_.Polynomial.X_sub_C_ne_zero a)

/-- The Smith type is unchanged at every finite place away from the two affected points. -/
theorem cartanExponents_elementaryGaugeTransform_of_ne (P : Place K (RatFunc K))
    (ha : P ≠ pt(a)) (hb : P ≠ pt(a / q)) (hi : P ≠ infty K) :
    (elementaryGaugeTransform i q a m A).cartanExponents P.integers =
      A.cartanExponents P.integers := by
  rw [elementaryGaugeTransform_eq_diagGL_mul_mul_inv]
  apply P.cartanExponents_diagGL_mulSingle_mul_mul_inv_of_ord_eq_zero
  · rw [ord_polyUnit_X_sub_C_zpow,
      ord_X_sub_C_eq_zero_of_ne a ha hi, mul_zero]
  · rw [ord_rescale_polyUnit_X_sub_C_zpow, ord_X_sub_C_eq_zero_of_ne _ hb hi, mul_zero]

/-- The elementary transformation moves the Smith type from `a` to `a/q` provided
`A G(X)⁻¹` at `a` and `A` at `a/q` are integral isomorphisms.
If the points coincide these conditions force the exponent to vanish. -/
theorem cartanExponents_adicOfIrreducible_elementaryGaugeTransform_eq_zero_and_eq
    (hA : (A * (D (Pi.mulSingle i (U ^ m)))⁻¹).cartanExponents
      pt(a).integers = 0)
    (hB : A.cartanExponents pt(a / q).integers = 0) :
    (elementaryGaugeTransform i q a m A).cartanExponents pt(a).integers = 0 ∧
      (elementaryGaugeTransform i q a m A).cartanExponents pt(a / q).integers =
        A.cartanExponents pt(a).integers := by
  by_cases h : pt(a) = pt(a / q)
  · rw [← h] at hB
    have hm : m = 0 := by
      have hd := pt(a).sum_cartanExponents_eq_ord_det A
      have he := pt(a).sum_cartanExponents_eq_ord_det
        (A * (D (Pi.mulSingle i (U ^ m)))⁻¹)
      simp only [hB, Pi.zero_apply, Finset.sum_const_zero] at hd
      simp only [hA, Pi.zero_apply, Finset.sum_const_zero] at he
      rw [ord_det_mul_diagGL_mulSingle_inv, ← hd, ord_polyUnit_X_sub_C_zpow,
        ord_adicOfIrreducible_X_sub_C_self] at he
      omega
    rw [← h]
    simp [hm, hB]
  rw [elementaryGaugeTransform_eq_diagGL_mul_mul_inv]
  refine ⟨cartanExponents_diagGL_mulSingle_mul_mul_inv_eq_zero i ?_ hA,
    cartanExponents_diagGL_mulSingle_mul_mul_inv_eq i ?_ ?_ hA hB⟩
  · rw [ord_rescale_polyUnit_X_sub_C_zpow, ord_X_sub_C_eq_zero_of_ne _ h
      (adicOfIrreducible_ne_infty _), mul_zero]
  · rw [ord_polyUnit_X_sub_C_zpow,
      ord_X_sub_C_eq_zero_of_ne _
      (Ne.symm h) (adicOfIrreducible_ne_infty _), mul_zero]
  · rw [ord_rescale_polyUnit_X_sub_C_zpow, ord_polyUnit_X_sub_C_zpow,
      ord_adicOfIrreducible_X_sub_C_self, ord_adicOfIrreducible_X_sub_C_self]

end TauCeti.RatFunc
