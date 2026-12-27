/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.ModularData.Nondegenerate

/-!
# Concrete consumers of pointed modular data

This file checks the ordinary, symmetric, `sVec`, and conditional semion specializations of the
canonical pointed modular-data formulas.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.VecTwisted

section Consumers

/-- The trivial abelian cocycle, describing the ordinary symmetric pointed category. -/
def ordinaryAbelianCocycle (k H : Type u) [CommRing k] [CommGroup H] :
    GradedObject.AbelianCocycle (Additive H) k :=
  GradedObject.AbelianCocycle.ofBicharacter 1

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommGroup H]
  [DecidableEq H] [Fintype H]

omit [Fintype H] in
/-- The ordinary symmetric pointed category has the all-ones S-matrix. -/
theorem ordinary_pointedSMatrix_apply [Finite H] (g h : H) :
    pointedSMatrix (ordinaryAbelianCocycle k H) g h = 1 := by
  rw [pointedSMatrix_apply]
  simp [ordinaryAbelianCocycle, GradedObject.AbelianCocycle.bicharacter_apply_apply]

omit [Fintype H] in
/-- More generally, a symmetric pointed category has the all-ones S-matrix. -/
theorem symmetric_pointedSMatrix_apply [Finite H]
    (τ : GradedObject.AbelianCocycle (Additive H) k)
    (hsym : ∀ g h : H, (τ.bicharacter (.ofMul g) (.ofMul h) : k) = 1)
    (g h : H) : pointedSMatrix τ g h = 1 := by
  rw [pointedSMatrix_apply, hsym]

/-- For the trivial grading group, the ordinary S-, forward-twist, inverse-twist, and
charge-conjugation entries are all one. -/
theorem ordinary_pUnit_modularData :
    pointedSMatrix (ordinaryAbelianCocycle k PUnit) PUnit.unit PUnit.unit = 1 ∧
    pointedThetaMatrix (ordinaryAbelianCocycle k PUnit) PUnit.unit PUnit.unit = 1 ∧
    pointedTMatrix (ordinaryAbelianCocycle k PUnit) PUnit.unit PUnit.unit = 1 ∧
    pointedDualMatrix (ordinaryAbelianCocycle k PUnit) PUnit.unit PUnit.unit = 1 := by
  constructor
  · exact ordinary_pointedSMatrix_apply _ _
  constructor
  · rw [pointedThetaMatrix_apply]
    simp [ordinaryAbelianCocycle]
  constructor
  · rw [pointedTMatrix_apply]
    simp [ordinaryAbelianCocycle]
  · rw [pointedDualMatrix_apply]
    simp

/-- Removing the two multiplicative/additive type synonyms recovers the original additive
group. -/
def doubleAdditiveToAdd (A : Type*) [AddGroup A] :
    Additive (Multiplicative A) →+ A where
  toFun a := a.toMul.toAdd
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The sign character of `ZMod 2`, valued in nonzero field scalars. -/
def zmodTwoSign (k : Type u) [CommRing k] : AddChar (ZMod 2) kˣ :=
  AddChar.zmodChar 2 (ζ := (-1 : kˣ)) (by norm_num)

/-- Every value of the sign character has square one. -/
theorem zmodTwoSign_mul_self (k : Type u) [CommRing k] (a : ZMod 2) :
    zmodTwoSign k a * zmodTwoSign k a = 1 := by
  have hlt := ZMod.val_lt a
  have ha : a.val = 0 ∨ a.val = 1 := by omega
  rcases ha with ha | ha <;>
    simp [zmodTwoSign, AddChar.zmodChar_apply, ha]

/-- The symmetric sign bicharacter on `ZMod 2`. -/
def zmodTwoSignBicharacter (k : Type u) [CommRing k] :
    AddChar (ZMod 2) (AddChar (ZMod 2) kˣ) where
  toFun a := ((zmodTwoSign k).mulShift a)
  map_zero_eq_one' := (zmodTwoSign k).mulShift_zero
  map_add_eq_mul' a b := ((zmodTwoSign k).mulShift_mul a b).symm

/-- The sign bicharacter transported to the grading convention `Additive (Multiplicative
(ZMod 2))`. -/
def sVecBicharacter (k : Type u) [CommRing k] :
    AddChar (Additive (Multiplicative (ZMod 2)))
      (AddChar (Additive (Multiplicative (ZMod 2))) kˣ) where
  toFun a := (zmodTwoSignBicharacter k (doubleAdditiveToAdd (ZMod 2) a)).compAddMonoidHom
    (doubleAdditiveToAdd (ZMod 2))
  map_zero_eq_one' := by
    apply AddChar.ext
    intro b
    simp [zmodTwoSignBicharacter, doubleAdditiveToAdd]
  map_add_eq_mul' a b := by
    apply AddChar.ext
    intro x
    change (zmodTwoSign k)
        ((a.toMul.toAdd + b.toMul.toAdd) * x.toMul.toAdd) =
      (zmodTwoSign k) (a.toMul.toAdd * x.toMul.toAdd) *
        (zmodTwoSign k) (b.toMul.toAdd * x.toMul.toAdd)
    rw [add_mul, (zmodTwoSign k).map_add_eq_mul]

/-- The actual `sVec` abelian cocycle: trivial associator and sign braiding on `C₂`. -/
def sVecAbelianCocycle (k : Type u) [CommRing k] :
    GradedObject.AbelianCocycle (Additive (Multiplicative (ZMod 2))) k :=
  GradedObject.AbelianCocycle.ofBicharacter (sVecBicharacter k)

/-- The odd line of `sVec` has forward twist `-1`. -/
theorem sVec_quadraticForm_nontrivial {K : Type u} [CommRing K] :
    (sVecAbelianCocycle K).quadraticForm
      (.ofMul (.ofAdd (1 : ZMod 2))) = (-1 : Kˣ) := by
  apply Units.ext
  norm_num [sVecAbelianCocycle, sVecBicharacter, zmodTwoSignBicharacter,
    zmodTwoSign, doubleAdditiveToAdd, AddChar.zmodChar_apply, ZMod.val_one]

/-- The actual `sVec` S-matrix is all ones: its sign braiding squares to the trivial double
braiding. -/
theorem sVec_pointedSMatrix_apply {K : Type} [Field K] [IsAlgClosed K]
    (g h : Multiplicative (ZMod 2)) :
    pointedSMatrix (sVecAbelianCocycle K) g h = 1 := by
  rw [pointedSMatrix_apply]
  rw [GradedObject.AbelianCocycle.bicharacter_apply_apply]
  simp only [sVecAbelianCocycle, GradedObject.AbelianCocycle.ofBicharacter_c]
  change (((zmodTwoSign K) (g.toAdd * h.toAdd) : Kˣ) : K) *
      (((zmodTwoSign K) (h.toAdd * g.toAdd) : Kˣ) : K) = 1
  rw [mul_comm h.toAdd g.toAdd]
  exact congrArg Units.val (zmodTwoSign_mul_self K (g.toAdd * h.toAdd))

/-- In characteristic zero, the all-ones `sVec` S-matrix is singular. -/
theorem sVec_pointedSMatrix_not_isUnit {K : Type} [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsUnit (pointedSMatrix (sVecAbelianCocycle K)) := by
  rw [isUnit_pointedSMatrix_iff]
  intro hinj
  let x : Multiplicative (ZMod 2) := .ofAdd 1
  have hrow : (sVecAbelianCocycle K).bicharacter (.ofMul x) =
      (sVecAbelianCocycle K).bicharacter 0 := by
    apply AddChar.ext
    intro y
    apply Units.ext
    have hx := (pointedSMatrix_apply (sVecAbelianCocycle K) x y).symm.trans
      (sVec_pointedSMatrix_apply x y)
    have h0 := (pointedSMatrix_apply (sVecAbelianCocycle K) 1 y).symm.trans
      (sVec_pointedSMatrix_apply 1 y)
    exact hx.trans h0.symm
  have hx0 := hinj hrow
  have : (1 : ZMod 2) = 0 := congrArg (fun a : Additive (Multiplicative (ZMod 2)) ↦
    a.toMul.toAdd) hx0
  norm_num at this

/-- Conditional semion check. If an existing abelian cocycle on `C₂` has odd quadratic value
`i` with `i² = -1`, then its actual categorical matrices have the expected entries. This does
not assert existence or classify such cocycles. -/
theorem conditionalSemion_modularData {K : Type} [Field K] [IsAlgClosed K]
    (τ : GradedObject.AbelianCocycle (Additive (Multiplicative (ZMod 2))) K)
    (i : Kˣ)
    (hq : τ.quadraticForm (.ofMul (.ofAdd (1 : ZMod 2))) = i)
    (hi : (i : K) ^ 2 = -1) :
    let e : Multiplicative (ZMod 2) := 1
    let x : Multiplicative (ZMod 2) := .ofAdd 1
    (pointedSMatrix τ e e = 1 ∧ pointedSMatrix τ e x = 1 ∧
      pointedSMatrix τ x e = 1 ∧ pointedSMatrix τ x x = -1) ∧
    (pointedThetaMatrix τ e e = 1 ∧ pointedThetaMatrix τ e x = 0 ∧
      pointedThetaMatrix τ x e = 0 ∧ pointedThetaMatrix τ x x = (i : K)) ∧
    (pointedTMatrix τ e e = 1 ∧ pointedTMatrix τ e x = 0 ∧
      pointedTMatrix τ x e = 0 ∧ pointedTMatrix τ x x = -(i : K)) := by
  dsimp only
  have hex : (1 : Multiplicative (ZMod 2)) ≠ .ofAdd 1 := by
    intro h
    have := congrArg Multiplicative.toAdd h
    norm_num at this
  have hi_inv : (((i⁻¹ : Kˣ) : K)) = -(i : K) := by
    apply (mul_left_cancel₀ i.ne_zero)
    rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ i.ne_zero, mul_neg, ← pow_two, hi, neg_neg]
  have hS00 : pointedSMatrix τ 1 1 = 1 := by
    rw [pointedSMatrix_apply]
    simp
  have hS01 : pointedSMatrix τ 1 (.ofAdd 1) = 1 := by
    rw [pointedSMatrix_apply]
    simp
  have hS10 : pointedSMatrix τ (.ofAdd 1) 1 = 1 := by
    rw [pointedSMatrix_apply]
    simp
  have hS11 : pointedSMatrix τ (.ofAdd 1) (.ofAdd 1) = -1 := by
    rw [pointedSMatrix_apply, τ.bicharacter_apply_self, hq]
    change (i : K) ^ 2 = -1
    exact hi
  have hΘ00 : pointedThetaMatrix τ 1 1 = 1 := by
    rw [pointedThetaMatrix_apply]
    simp
  have hΘ01 : pointedThetaMatrix τ 1 (.ofAdd 1) = 0 := by
    rw [pointedThetaMatrix_apply, ite_eq_right hex]
  have hΘ10 : pointedThetaMatrix τ (.ofAdd 1) 1 = 0 := by
    rw [pointedThetaMatrix_apply, ite_eq_right hex.symm]
  have hΘ11 : pointedThetaMatrix τ (.ofAdd 1) (.ofAdd 1) = (i : K) := by
    rw [pointedThetaMatrix_apply, ite_eq_left rfl, hq]
  have hT00 : pointedTMatrix τ 1 1 = 1 := by
    rw [pointedTMatrix_apply]
    simp
  have hT01 : pointedTMatrix τ 1 (.ofAdd 1) = 0 := by
    rw [pointedTMatrix_apply, ite_eq_right hex]
  have hT10 : pointedTMatrix τ (.ofAdd 1) 1 = 0 := by
    rw [pointedTMatrix_apply, ite_eq_right hex.symm]
  have hT11 : pointedTMatrix τ (.ofAdd 1) (.ofAdd 1) = -(i : K) := by
    rw [pointedTMatrix_apply, ite_eq_left rfl, hq, hi_inv]
  exact ⟨⟨hS00, hS01, hS10, hS11⟩, ⟨hΘ00, hΘ01, hΘ10, hΘ11⟩,
    ⟨hT00, hT01, hT10, hT11⟩⟩

end Consumers

end TauCeti.VecTwisted
