/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals in the monoidal opposite

The monoidal opposite `Cᴹᵒᵖ` reverses the tensor product of `C`, so it exchanges left and right
duals. An exact pairing of `X` and `Y` in `C`, with coevaluation `𝟙_ ⟶ X ⊗ Y` and evaluation
`Y ⊗ X ⟶ 𝟙_`, is an exact pairing of `mop Y` and `mop X` in `Cᴹᵒᵖ`, with the same coevaluation
`𝟙_ ⟶ mop Y ⊗ mop X = mop (X ⊗ Y)` and evaluation `mop X ⊗ mop Y = mop (Y ⊗ X) ⟶ 𝟙_`: the two
zigzag identities of one pairing are those of the other, exchanged.

Consequently the right dual of `mop X` is `mop ᘁX` and its left dual is `mop Xᘁ`, so `Cᴹᵒᵖ` is
right rigid when `C` is left rigid, left rigid when `C` is right rigid, and rigid when `C` is
rigid. Under `unmop`, right adjoint mates in `Cᴹᵒᵖ` are left adjoint mates in `C`, and left
adjoint mates in `Cᴹᵒᵖ` are right adjoint mates in `C`.

## Main declarations

* `CategoryTheory.MonoidalOpposite.exactPairing`: the exact pairing of `mop Y` and `mop X`
  given by an exact pairing of `X` and `Y`, with `MonoidalOpposite.mop_coevaluation` and
  `MonoidalOpposite.mop_evaluation`;
* the instances `HasRightDual X` and `HasLeftDual X` for `X : Cᴹᵒᵖ`, with
  `MonoidalOpposite.rightDual_mop`, `MonoidalOpposite.leftDual_mop` and the pairings
  `MonoidalOpposite.unmop_coevaluation_rightDual`, `MonoidalOpposite.unmop_evaluation_rightDual`
  and their left analogues;
* the instances `RightRigidCategory Cᴹᵒᵖ`, `LeftRigidCategory Cᴹᵒᵖ` and `RigidCategory Cᴹᵒᵖ`;
* `MonoidalOpposite.unmop_rightAdjointMate` and `MonoidalOpposite.unmop_leftAdjointMate`, with
  their `mop` forms `MonoidalOpposite.mop_leftAdjointMate` and
  `MonoidalOpposite.mop_rightAdjointMate`: the adjoint mates of `Cᴹᵒᵖ` are the adjoint mates of
  `C` on the other side.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalOpposite

universe v u

namespace CategoryTheory.MonoidalOpposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exact pairing of `X` and `Y` in `C` is an exact pairing of `mop Y` and `mop X` in `Cᴹᵒᵖ`,
with the same coevaluation and evaluation. -/
instance exactPairing (X Y : C) [ExactPairing X Y] : ExactPairing (mop Y) (mop X) where
  coevaluation' := (η_ X Y).mop
  evaluation' := (ε_ X Y).mop
  coevaluation_evaluation' :=
    Quiver.Hom.unmop_inj (by simp)
  evaluation_coevaluation' :=
    Quiver.Hom.unmop_inj (by simp)

/-- The coevaluation of the exact pairing of `mop Y` and `mop X` is that of `X` and `Y`. -/
@[simp]
theorem mop_coevaluation (X Y : C) [ExactPairing X Y] : (η_ X Y).mop = η_ (mop Y) (mop X) :=
  (rfl)

/-- The evaluation of the exact pairing of `mop Y` and `mop X` is that of `X` and `Y`. -/
@[simp]
theorem mop_evaluation (X Y : C) [ExactPairing X Y] : (ε_ X Y).mop = ε_ (mop Y) (mop X) :=
  (rfl)

/-- The coevaluation of the exact pairing of `mop Y` and `mop X`, as a morphism of `C`. -/
@[simp]
theorem unmop_coevaluation (X Y : C) [ExactPairing X Y] : (η_ (mop Y) (mop X)).unmop = η_ X Y :=
  (rfl)

/-- The evaluation of the exact pairing of `mop Y` and `mop X`, as a morphism of `C`. -/
@[simp]
theorem unmop_evaluation (X Y : C) [ExactPairing X Y] : (ε_ (mop Y) (mop X)).unmop = ε_ X Y :=
  (rfl)

/-- An object of `Cᴹᵒᵖ` whose underlying object has a left dual has a right dual, the monoidal
opposite of that left dual. -/
instance hasRightDual (X : Cᴹᵒᵖ) [HasLeftDual (unmop X)] : HasRightDual X where
  rightDual := mop ᘁ(unmop X)
  exact := exactPairing ᘁ(unmop X) (unmop X)

/-- An object of `Cᴹᵒᵖ` whose underlying object has a right dual has a left dual, the monoidal
opposite of that right dual. -/
instance hasLeftDual (X : Cᴹᵒᵖ) [HasRightDual (unmop X)] : HasLeftDual X where
  leftDual := mop (unmop X)ᘁ
  exact := exactPairing (unmop X) (unmop X)ᘁ

/-- The right dual of `mop X` is the monoidal opposite of the left dual of `X`. -/
@[simp]
theorem rightDual_mop (X : C) [HasLeftDual X] : (mop X)ᘁ = mop ᘁX :=
  (rfl)

/-- The left dual of `mop X` is the monoidal opposite of the right dual of `X`. -/
@[simp]
theorem leftDual_mop (X : C) [HasRightDual X] : (ᘁ(mop X) : Cᴹᵒᵖ) = mop Xᘁ :=
  (rfl)

/-- The right dual of `X : Cᴹᵒᵖ` has underlying object the left dual of `unmop X`. -/
@[simp]
theorem unmop_rightDual (X : Cᴹᵒᵖ) [HasLeftDual (unmop X)] : unmop Xᘁ = ᘁ(unmop X) :=
  (rfl)

/-- The left dual of `X : Cᴹᵒᵖ` has underlying object the right dual of `unmop X`. -/
@[simp]
theorem unmop_leftDual (X : Cᴹᵒᵖ) [HasRightDual (unmop X)] : unmop (ᘁX) = (unmop X)ᘁ :=
  (rfl)

/-- The coevaluation of the right dual of `X : Cᴹᵒᵖ` is the coevaluation of the left dual of
`unmop X`. -/
@[simp]
theorem unmop_coevaluation_rightDual (X : Cᴹᵒᵖ) [HasLeftDual (unmop X)] :
    (η_ X Xᘁ).unmop = η_ ᘁ(unmop X) (unmop X) :=
  (rfl)

/-- The evaluation of the right dual of `X : Cᴹᵒᵖ` is the evaluation of the left dual of
`unmop X`. -/
@[simp]
theorem unmop_evaluation_rightDual (X : Cᴹᵒᵖ) [HasLeftDual (unmop X)] :
    (ε_ X Xᘁ).unmop = ε_ ᘁ(unmop X) (unmop X) :=
  (rfl)

/-- The coevaluation of the left dual of `X : Cᴹᵒᵖ` is the coevaluation of the right dual of
`unmop X`. -/
@[simp]
theorem unmop_coevaluation_leftDual (X : Cᴹᵒᵖ) [HasRightDual (unmop X)] :
    (η_ (ᘁX) X).unmop = η_ (unmop X) (unmop X)ᘁ :=
  (rfl)

/-- The evaluation of the left dual of `X : Cᴹᵒᵖ` is the evaluation of the right dual of
`unmop X`. -/
@[simp]
theorem unmop_evaluation_leftDual (X : Cᴹᵒᵖ) [HasRightDual (unmop X)] :
    (ε_ (ᘁX) X).unmop = ε_ (unmop X) (unmop X)ᘁ :=
  (rfl)

/-- The monoidal opposite of a left rigid category is right rigid. -/
instance rightRigidCategory [LeftRigidCategory C] : RightRigidCategory Cᴹᵒᵖ where

/-- The monoidal opposite of a right rigid category is left rigid. -/
instance leftRigidCategory [RightRigidCategory C] : LeftRigidCategory Cᴹᵒᵖ where

/-- The monoidal opposite of a rigid category is rigid. -/
instance rigidCategory [RigidCategory C] : RigidCategory Cᴹᵒᵖ where

/-- The right adjoint mate of a morphism of `Cᴹᵒᵖ` is the left adjoint mate of the underlying
morphism of `C`. -/
@[simp]
theorem unmop_rightAdjointMate {X Y : Cᴹᵒᵖ} [HasLeftDual (unmop X)] [HasLeftDual (unmop Y)]
    (f : X ⟶ Y) : (fᘁ).unmop = ᘁ(f.unmop) :=
  (rfl)

/-- The left adjoint mate of a morphism of `Cᴹᵒᵖ` is the right adjoint mate of the underlying
morphism of `C`. -/
@[simp]
theorem unmop_leftAdjointMate {X Y : Cᴹᵒᵖ} [HasRightDual (unmop X)] [HasRightDual (unmop Y)]
    (f : X ⟶ Y) : (ᘁf).unmop = (f.unmop)ᘁ :=
  (rfl)

/-- The monoidal opposite of the left adjoint mate of a morphism of `C` is the right adjoint mate
of its monoidal opposite. -/
@[simp]
theorem mop_leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    (ᘁf).mop = (f.mop)ᘁ :=
  (rfl)

/-- The monoidal opposite of the right adjoint mate of a morphism of `C` is the left adjoint mate
of its monoidal opposite. -/
@[simp]
theorem mop_rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    (fᘁ).mop = ᘁ(f.mop) :=
  (rfl)

end CategoryTheory.MonoidalOpposite
