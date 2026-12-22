/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.FullyFaithful
public import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory

/-!
# Full monoidal subcategories closed under duals

Let `P` be a property of the objects of a monoidal category `C` that holds for the unit and is
closed under tensor products. If `C` is rigid and `P` is closed under duals, then the full
subcategory on `P` is rigid, with the duals, evaluations and coevaluations of `C`. If `C` is
braided and balanced, then the full subcategory is balanced, with the twists of `C`. If `C` is
ribbon and `P` is closed under duals, then the full subcategory is ribbon.

If `C` is pivotal, then right and left duals are isomorphic, so a property closed under
isomorphisms and right duals is closed under left duals.

## Main definitions

* `CategoryTheory.ObjectProperty.IsClosedUnderRightDuals`,
  `CategoryTheory.ObjectProperty.IsClosedUnderLeftDuals`: closure under duals.
* `CategoryTheory.ObjectProperty.rigidFullSubcategory`: the full subcategory is rigid, if `P` is
  closed under duals.
* `CategoryTheory.ObjectProperty.balancedFullSubcategory`: the full subcategory is balanced.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderLeftDuals_of_pivotal`: in a pivotal category, closure
  under isomorphisms and right duals implies closure under left duals.
* `CategoryTheory.ObjectProperty.ribbonFullSubcategory`: a full monoidal subcategory of a ribbon
  category is ribbon, if it is closed under duals.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C)

/-- A property of objects is closed under right duals if it holds for `Xᘁ` whenever it holds for
`X`. -/
class IsClosedUnderRightDuals [RightRigidCategory C] : Prop where
  /-- The right dual of an object with the property has the property. -/
  prop_rightDual {X : C} (hX : P X) : P Xᘁ

/-- A property of objects is closed under left duals if it holds for `ᘁX` whenever it holds for
`X`. -/
class IsClosedUnderLeftDuals [LeftRigidCategory C] : Prop where
  /-- The left dual of an object with the property has the property. -/
  prop_leftDual {X : C} (hX : P X) : P (ᘁX)

variable {P} in
/-- The right dual of an object with a property closed under right duals has the property. -/
theorem prop_rightDual [RightRigidCategory C] [P.IsClosedUnderRightDuals] {X : C} (hX : P X) :
    P Xᘁ :=
  IsClosedUnderRightDuals.prop_rightDual hX

variable {P} in
/-- The left dual of an object with a property closed under left duals has the property. -/
theorem prop_leftDual [LeftRigidCategory C] [P.IsClosedUnderLeftDuals] {X : C} (hX : P X) :
    P (ᘁX) :=
  IsClosedUnderLeftDuals.prop_leftDual hX

/-- In a pivotal category, a property closed under isomorphisms and right duals is closed under left
duals, since `ᘁX ≅ Xᘁ`. -/
theorem isClosedUnderLeftDuals_of_pivotal [RigidCategory C] [PivotalCategory C]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderRightDuals] : P.IsClosedUnderLeftDuals where
  prop_leftDual hX := P.prop_of_iso (leftDualIsoRightDual _).symm (prop_rightDual hX)

variable [P.IsMonoidal]

section Rigid

/-- A full monoidal subcategory closed under right duals is right rigid, with the ambient duals. -/
noncomputable instance rightRigidFullSubcategory [RightRigidCategory C]
    [P.IsClosedUnderRightDuals] : RightRigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, prop_rightDual X.property⟩
      exact := exactPairingFullSubcategory _ _ }

/-- A full monoidal subcategory closed under left duals is left rigid, with the ambient duals. -/
noncomputable instance leftRigidFullSubcategory [LeftRigidCategory C] [P.IsClosedUnderLeftDuals] :
    LeftRigidCategory P.FullSubcategory where
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, prop_leftDual X.property⟩
      exact := exactPairingFullSubcategory _ _ }

/-- **A full monoidal subcategory closed under duals is rigid**, with the ambient duals. -/
noncomputable instance rigidFullSubcategory [RigidCategory C] [P.IsClosedUnderRightDuals]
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
  change (ρ_ Y.objᘁ).inv ≫ Y.objᘁ ◁ (η_ X Xᘁ).hom ≫ Y.objᘁ ◁ f.hom ▷ X.objᘁ ≫
    (α_ Y.objᘁ Y.obj X.objᘁ).inv ≫ (ε_ Y Yᘁ).hom ▷ X.objᘁ ≫ (λ_ X.objᘁ).hom = _
  rw [evaluation_rightDual_hom, coevaluation_rightDual_hom]
  rfl

/-- The left dual of a morphism in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem leftAdjointMate_hom [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : (ᘁf).hom = ᘁf.hom := by
  change (λ_ (ᘁY.obj)).inv ≫ (η_ (ᘁX) X).hom ▷ (ᘁY.obj) ≫ ((ᘁX.obj) ◁ f.hom) ▷ (ᘁY.obj) ≫
    (α_ (ᘁX.obj) Y.obj (ᘁY.obj)).hom ≫ (ᘁX.obj) ◁ (ε_ (ᘁY) Y).hom ≫ (ρ_ (ᘁX.obj)).hom = _
  rw [evaluation_leftDual_hom, coevaluation_leftDual_hom]
  rfl

end Rigid

section Balanced

variable [BraidedCategory C] [BalancedCategory C]

/-- **A full monoidal subcategory of a balanced category is balanced**, with the ambient twists. -/
noncomputable instance balancedFullSubcategory : BalancedCategory P.FullSubcategory :=
  P.ι.balancedCategoryOfFullyFaithful

/-- The inclusion of a full monoidal subcategory of a balanced category is balanced. -/
instance isBalanced_ι : P.ι.IsBalanced :=
  P.ι.isBalanced_balancedCategoryOfFullyFaithful

/-- The twist of a full monoidal subcategory is the ambient one. -/
@[simp]
theorem twist_hom_app_hom (X : P.FullSubcategory) :
    (BalancedCategory.twist.hom.app X).hom = BalancedCategory.twist.hom.app X.obj :=
  Functor.IsBalanced.map_twist_hom_app (F := P.ι) X

/-- The inverse twist of a full monoidal subcategory is the ambient one. -/
@[simp]
theorem twist_inv_app_hom (X : P.FullSubcategory) :
    (BalancedCategory.twist.inv.app X).hom = BalancedCategory.twist.inv.app X.obj :=
  P.ι.map_twist_inv_app X

/-- **A full monoidal subcategory of a ribbon category closed under duals is ribbon.** -/
instance ribbonFullSubcategory [RigidCategory C] [RibbonCategory C] [P.IsClosedUnderRightDuals]
    [P.IsClosedUnderLeftDuals] : RibbonCategory P.FullSubcategory :=
  P.ι.ribbonCategory_of_faithful

end Balanced

end CategoryTheory.ObjectProperty
