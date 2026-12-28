/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Primitive integral bottom rows

The primitive rows index modular-group elements up to left translation. Completions into the
modular group and the right action use the level-one row machinery of Mathlib's Eisenstein series.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

/-- A primitive integral bottom row indexes the right cosets `⟨T⟩ γ`, the orbits under left
multiplication by translations. -/
abbrev PrimitiveBottomRow :=
  {cd : Fin 2 → ℤ // IsCoprime (cd 0) (cd 1)}

/-- The positive horizontal primitive row. -/
def primitiveBottomRowOne : PrimitiveBottomRow :=
  ⟨![0, 1], by simpa using (isCoprime_one_right : IsCoprime (0 : ℤ) 1)⟩

/-- The negative horizontal primitive row. -/
def primitiveBottomRowNegOne : PrimitiveBottomRow :=
  ⟨![0, -1], by
    simpa using (isCoprime_one_right : IsCoprime (0 : ℤ) 1).neg_right⟩

@[simp]
theorem primitiveBottomRowOne_val : primitiveBottomRowOne.val = ![0, 1] := by rfl

@[simp]
theorem primitiveBottomRowNegOne_val : primitiveBottomRowNegOne.val = ![0, -1] := by rfl

/-- The only primitive rows with vanishing lower-left entry are the two horizontal rows. -/
theorem PrimitiveBottomRow.eq_one_or_negOne_of_apply_zero (cd : PrimitiveBottomRow)
    (hc : cd.val 0 = 0) : cd = primitiveBottomRowOne ∨ cd = primitiveBottomRowNegOne := by
  have hd : IsUnit (cd.val 1) := by
    apply isCoprime_zero_left.mp
    rw [← hc]
    exact cd.property
  rcases Int.isUnit_iff.mp hd with hd | hd
  · left
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [primitiveBottomRowOne, hc, hd]
  · right
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [primitiveBottomRowNegOne, hc, hd]

/-- The norm of a primitive bottom row is positive. -/
theorem PrimitiveBottomRow.norm_pos (cd : PrimitiveBottomRow) : 0 < ‖cd.val‖ :=
  norm_pos_iff.mpr cd.property.ne_zero

/-- A fixed determinant-one completion of a primitive bottom row. -/
noncomputable def PrimitiveBottomRow.completion (cd : PrimitiveBottomRow) : SL(2, ℤ) :=
  Classical.choose (cd.property.exists_SL2_row 1)

@[simp]
theorem PrimitiveBottomRow.completion_apply_one_zero (cd : PrimitiveBottomRow) :
    cd.completion 1 0 = cd.val 0 :=
  (Classical.choose_spec (cd.property.exists_SL2_row 1)).left

@[simp]
theorem PrimitiveBottomRow.completion_apply_one_one (cd : PrimitiveBottomRow) :
    cd.completion 1 1 = cd.val 1 :=
  (Classical.choose_spec (cd.property.exists_SL2_row 1)).right

/-- The automorphy denominator of the chosen completion only depends on its primitive bottom
row. -/
theorem PrimitiveBottomRow.denom_completion (cd : PrimitiveBottomRow) (τ : ℍ) :
    denom cd.completion τ = (cd.val 0 : ℂ) * (τ : ℂ) + cd.val 1 := by
  simp [denom]

/-- Right multiplication by a modular-group element permutes primitive bottom rows. -/
def PrimitiveBottomRow.rightMul (γ : SL(2, ℤ)) : PrimitiveBottomRow ≃ PrimitiveBottomRow :=
  let e : PrimitiveBottomRow ≃ EisensteinSeries.gammaSet 1 1 0 :=
    Equiv.subtypeEquivRight fun v ↦ (EisensteinSeries.mem_gammaSet_one v).symm
  e.trans ((EisensteinSeries.gammaSetEquiv 0 γ).trans
    ((EisensteinSeries.gammaSet_one_equiv 1 _ 0).trans e.symm))

/-- Right reindexing acts on the row by vector-matrix multiplication. -/
@[simp]
theorem PrimitiveBottomRow.rightMul_val (γ : SL(2, ℤ)) (cd : PrimitiveBottomRow) :
    (rightMul γ cd).val = cd.val ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  simp only [rightMul, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    EisensteinSeries.gammaSet_one_equiv, Set.equivOfEq_apply]
  rfl

@[simp]
theorem PrimitiveBottomRow.rightMul_one (cd : PrimitiveBottomRow) :
    rightMul 1 cd = cd := by
  apply Subtype.ext
  simp

theorem PrimitiveBottomRow.rightMul_mul (γ δ : SL(2, ℤ)) (cd : PrimitiveBottomRow) :
    rightMul (γ * δ) cd = rightMul δ (rightMul γ cd) := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.vecMul_vecMul]

/-- The chosen completion of the positive horizontal row is a translation. -/
theorem primitiveBottomRowOne_exists_completion_eq_T_zpow :
    ∃ n : ℤ, primitiveBottomRowOne.completion = T ^ n := by
  simpa using
    (exists_eq_T_zpow_mul_of_bottom_row_eq primitiveBottomRowOne.completion 1
      (by simp [primitiveBottomRowOne]) (by simp [primitiveBottomRowOne]))

/-- The chosen completion of the negative horizontal row is a translation followed by the
central element. -/
theorem primitiveBottomRowNegOne_exists_completion_eq_T_zpow_mul_negOne :
    ∃ n : ℤ, primitiveBottomRowNegOne.completion = T ^ n * (-1) := by
  exact exists_eq_T_zpow_mul_of_bottom_row_eq primitiveBottomRowNegOne.completion (-1)
    (by simp [primitiveBottomRowNegOne]) (by simp [primitiveBottomRowNegOne])

/-- The chosen completion after right reindexing agrees with the naively multiplied completion,
up to a translation on the left. -/
theorem PrimitiveBottomRow.exists_completion_rightMul_eq (cd : PrimitiveBottomRow)
    (γ : SL(2, ℤ)) :
    ∃ n : ℤ, (PrimitiveBottomRow.rightMul γ cd).completion =
      T ^ n * (cd.completion * γ) := by
  have hcomp (r : PrimitiveBottomRow) : r.completion.val 1 = r.val := by
    funext i
    fin_cases i <;> simp
  have hrow : (PrimitiveBottomRow.rightMul γ cd).completion.val 1 =
      (cd.completion * γ).val 1 := by
    rw [hcomp, PrimitiveBottomRow.rightMul_val, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply_eq_vecMul, hcomp]
  exact (PrimitiveBottomRow.rightMul γ cd).completion.exists_eq_T_zpow_mul_of_bottom_row_eq
    (cd.completion * γ) (congrFun hrow 0) (congrFun hrow 1)

end TauCeti
