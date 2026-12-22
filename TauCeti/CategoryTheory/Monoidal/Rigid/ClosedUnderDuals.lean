/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory

/-!
# Full monoidal subcategories closed under duals

Let `P` be a property of the objects of a rigid monoidal category that holds for the unit and is
closed under tensor products. If `P` is closed under right and left duals, then the full subcategory
on `P` is rigid, with the ambient duals, evaluations and coevaluations.

## Main declarations

* `CategoryTheory.ObjectProperty.IsClosedUnderRightDuals`,
  `CategoryTheory.ObjectProperty.IsClosedUnderLeftDuals`: closure under duals.
* `CategoryTheory.ObjectProperty.rigidFullSubcategory`: the full subcategory on a monoidal property
  closed under duals is rigid.
* `CategoryTheory.ObjectProperty.rightAdjointMate_hom`,
  `CategoryTheory.ObjectProperty.leftAdjointMate_hom`: the dual of a morphism is the ambient one.
-/

public section

noncomputable section

namespace CategoryTheory.ObjectProperty

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C}

/-- A property of objects is closed under right duals if it holds for `Xᘁ` whenever it holds for
`X`. -/
class IsClosedUnderRightDuals (P : ObjectProperty C) [RightRigidCategory C] : Prop where
  /-- The right dual of an object with the property has the property. -/
  prop_rightDual {X : C} (hX : P X) : P Xᘁ

/-- A property of objects is closed under left duals if it holds for `ᘁX` whenever it holds for
`X`. -/
class IsClosedUnderLeftDuals (P : ObjectProperty C) [LeftRigidCategory C] : Prop where
  /-- The left dual of an object with the property has the property. -/
  prop_leftDual {X : C} (hX : P X) : P (ᘁX)

/-- The right dual of an object with a property closed under right duals has the property. -/
theorem prop_rightDual [RightRigidCategory C] [P.IsClosedUnderRightDuals] {X : C} (hX : P X) :
    P Xᘁ :=
  IsClosedUnderRightDuals.prop_rightDual hX

/-- The left dual of an object with a property closed under left duals has the property. -/
theorem prop_leftDual [LeftRigidCategory C] [P.IsClosedUnderLeftDuals] {X : C} (hX : P X) :
    P (ᘁX) :=
  IsClosedUnderLeftDuals.prop_leftDual hX

variable (P) [P.IsMonoidal]

/-- A full monoidal subcategory closed under right duals is right rigid, with the ambient duals. -/
instance rightRigidFullSubcategory [RightRigidCategory C] [P.IsClosedUnderRightDuals] :
    RightRigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, prop_rightDual X.property⟩
      exact := exactPairingFullSubcategory _ _ }

/-- A full monoidal subcategory closed under left duals is left rigid, with the ambient duals. -/
instance leftRigidFullSubcategory [LeftRigidCategory C] [P.IsClosedUnderLeftDuals] :
    LeftRigidCategory P.FullSubcategory where
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, prop_leftDual X.property⟩
      exact := exactPairingFullSubcategory _ _ }

/-- **A full monoidal subcategory closed under duals is rigid**, with the ambient duals. -/
instance rigidFullSubcategory [RigidCategory C] [P.IsClosedUnderRightDuals]
    [P.IsClosedUnderLeftDuals] : RigidCategory P.FullSubcategory where

/-- The right dual in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem rightDual_obj [RightRigidCategory C] [P.IsClosedUnderRightDuals] (X : P.FullSubcategory) :
    (Xᘁ : P.FullSubcategory).obj = X.objᘁ := (rfl)

/-- The left dual in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem leftDual_obj [LeftRigidCategory C] [P.IsClosedUnderLeftDuals] (X : P.FullSubcategory) :
    (ᘁX : P.FullSubcategory).obj = ᘁX.obj := (rfl)

/-- The evaluation of the right dual in a full monoidal subcategory is the ambient one. -/
theorem evaluation_rightDual_hom [RightRigidCategory C] [P.IsClosedUnderRightDuals]
    (X : P.FullSubcategory) : (ε_ X Xᘁ).hom = ε_ X.obj X.objᘁ :=
  exactPairingFullSubcategory_evaluation_hom X ⟨X.objᘁ, prop_rightDual X.property⟩

/-- The coevaluation of the right dual in a full monoidal subcategory is the ambient one. -/
theorem coevaluation_rightDual_hom [RightRigidCategory C] [P.IsClosedUnderRightDuals]
    (X : P.FullSubcategory) : (η_ X Xᘁ).hom = η_ X.obj X.objᘁ :=
  exactPairingFullSubcategory_coevaluation_hom X ⟨X.objᘁ, prop_rightDual X.property⟩

/-- The evaluation of the left dual in a full monoidal subcategory is the ambient one. -/
theorem evaluation_leftDual_hom [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    (X : P.FullSubcategory) : (ε_ (ᘁX) X).hom = ε_ (ᘁX.obj) X.obj :=
  exactPairingFullSubcategory_evaluation_hom ⟨ᘁX.obj, prop_leftDual X.property⟩ X

/-- The coevaluation of the left dual in a full monoidal subcategory is the ambient one. -/
theorem coevaluation_leftDual_hom [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    (X : P.FullSubcategory) : (η_ (ᘁX) X).hom = η_ (ᘁX.obj) X.obj :=
  exactPairingFullSubcategory_coevaluation_hom ⟨ᘁX.obj, prop_leftDual X.property⟩ X

/-- The right dual of a morphism in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem rightAdjointMate_hom [RightRigidCategory C] [P.IsClosedUnderRightDuals]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : (fᘁ).hom = f.homᘁ := by
  simp only [rightAdjointMate, rightUnitor_def, isoMk_inv, tensorObj_obj, tensorUnit_obj,
    whiskerLeft_def, whiskerRight_def, homMk_hom, associator_def, leftUnitor_def, isoMk_hom,
    FullSubcategory.comp_hom, exactPairingFullSubcategory_coevaluation_hom,
    exactPairingFullSubcategory_evaluation_hom]
  -- The two sides differ by `rightDual_obj`, which holds by definition; the exact pairings depend
  -- on the objects, so it cannot be used for rewriting.
  rfl

/-- The left dual of a morphism in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem leftAdjointMate_hom [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : (ᘁf).hom = ᘁf.hom := by
  simp only [leftAdjointMate, leftUnitor_def, isoMk_inv, tensorObj_obj, tensorUnit_obj,
    whiskerRight_def, whiskerLeft_def, homMk_hom, associator_def, isoMk_hom, rightUnitor_def,
    FullSubcategory.comp_hom, exactPairingFullSubcategory_coevaluation_hom,
    exactPairingFullSubcategory_evaluation_hom]
  -- As above, the two sides differ by `leftDual_obj`.
  rfl

end CategoryTheory.ObjectProperty
