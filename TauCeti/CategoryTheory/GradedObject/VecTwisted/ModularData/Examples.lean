/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.ModularData.Nondegenerate
public import TauCeti.Algebra.Group.AddChar.Equiv
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo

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

/-- The sign bicharacter on `C₂`, transported to the grading convention
`Additive (Multiplicative (ZMod 2))`.  It is the existing cyclic-two sign character and its
powers, `TauCeti.cyclicTwoSignPowHom`, read as an additive character on both arguments. -/
def sVecBicharacter (k : Type u) [CommRing k] :
    AddChar (Additive (Multiplicative (ZMod 2)))
      (AddChar (Additive (Multiplicative (ZMod 2))) kˣ) :=
  AddChar.congrLeft (AddEquiv.additiveMultiplicative (ZMod 2))
    (((AddChar.congrLeft (M := kˣ)
          (AddEquiv.additiveMultiplicative (ZMod 2))).toMonoidHom.comp
        (AddChar.toMonoidHomMulEquiv (A := ZMod 2) (M := kˣ)).symm.toMonoidHom).compAddChar
      (AddChar.toMonoidHomEquiv.symm (cyclicTwoSignPowHom kˣ)))

@[simp]
theorem sVecBicharacter_apply (k : Type u) [CommRing k]
    (a b : Additive (Multiplicative (ZMod 2))) :
    sVecBicharacter k a b = cyclicTwoSign kˣ b.toMul ^ (a.toMul.toAdd).val := by
  simp only [sVecBicharacter, AddChar.congrLeft_apply, MonoidHom.coe_compAddChar,
    Function.comp_apply, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    AddChar.toMonoidHomEquiv_symm_apply, cyclicTwoSignPowHom_apply]
  rfl

/-- The sign bicharacter is symmetric: both sides are `(-1)` to the product of the two values. -/
theorem sVecBicharacter_comm (k : Type u) [CommRing k]
    (a b : Additive (Multiplicative (ZMod 2))) :
    sVecBicharacter k a b = sVecBicharacter k b a := by
  simp only [sVecBicharacter_apply, cyclicTwoSign_apply, ← pow_mul]
  rw [Nat.mul_comm]

/-- The actual `sVec` abelian cocycle: trivial associator and sign braiding on `C₂`. -/
def sVecAbelianCocycle (k : Type u) [CommRing k] :
    GradedObject.AbelianCocycle (Additive (Multiplicative (ZMod 2))) k :=
  GradedObject.AbelianCocycle.ofBicharacter (sVecBicharacter k)

/-- The odd line of `sVec` has forward twist `-1`. -/
theorem sVec_quadraticForm_nontrivial {K : Type u} [CommRing K] :
    (sVecAbelianCocycle K).quadraticForm
      (.ofMul (.ofAdd (1 : ZMod 2))) = (-1 : Kˣ) := by
  apply Units.ext
  norm_num [sVecAbelianCocycle, cyclicTwoSign_apply, ZMod.val_one]

/-- The actual `sVec` S-matrix is all ones: its sign braiding squares to the trivial double
braiding. -/
theorem sVec_pointedSMatrix_apply {K : Type} [Field K] [IsAlgClosed K]
    (g h : Multiplicative (ZMod 2)) :
    pointedSMatrix (sVecAbelianCocycle K) g h = 1 := by
  have hsq : ∀ y : Multiplicative (ZMod 2), (cyclicTwoSign Kˣ y) ^ 2 = 1 := fun y ↦ by
    simpa using congrFun (congrArg DFunLike.coe (cyclicTwoSign_sq Kˣ)) y
  rw [pointedSMatrix_apply]
  rw [GradedObject.AbelianCocycle.bicharacter_apply_apply]
  simp only [sVecAbelianCocycle, GradedObject.AbelianCocycle.ofBicharacter_c]
  rw [sVecBicharacter_comm K (.ofMul h) (.ofMul g)]
  simp only [sVecBicharacter_apply]
  rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, hsq, one_pow, Units.val_one]

/-- The all-ones `sVec` S-matrix is singular: its two rows coincide.  Reading the singularity off
the rows needs no characteristic assumption. -/
theorem sVec_pointedSMatrix_not_isUnit {K : Type} [Field K] [IsAlgClosed K] :
    ¬ IsUnit (pointedSMatrix (sVecAbelianCocycle K)) := by
  intro hB
  have hrow : (pointedSMatrix (sVecAbelianCocycle K)).row (Multiplicative.ofAdd 1) =
      (pointedSMatrix (sVecAbelianCocycle K)).row 1 := by
    funext y
    simp only [Matrix.row_def, sVec_pointedSMatrix_apply]
  have hx0 : (Multiplicative.ofAdd (1 : ZMod 2)) = (1 : Multiplicative (ZMod 2)) :=
    (Matrix.linearIndependent_rows_of_isUnit hB).injective hrow
  have h1 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hx0
  norm_num at h1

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
