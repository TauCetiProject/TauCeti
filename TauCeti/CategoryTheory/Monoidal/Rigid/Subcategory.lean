/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Duality in full monoidal subcategories

An exact pairing between two objects of a monoidal category restricts to any full monoidal
subcategory containing both objects: it is pulled back along the fully faithful monoidal
inclusion by `CategoryTheory.ExactPairing.ofFullyFaithful`. Its evaluation and coevaluation are
the ambient ones on underlying objects. Consequently an object and a chosen dual that both
satisfy a monoidal property remain dual to one another after imposing that property.

If the ambient category is rigid and the property is closed under right and left duals, then the
full subcategory is rigid, with the ambient duals, evaluations and coevaluations.

## Main declarations

* `CategoryTheory.ObjectProperty.exactPairingFullSubcategory`: an ambient exact pairing induces
  one in a full monoidal subcategory.
* `CategoryTheory.ObjectProperty.IsClosedUnderRightDuals`,
  `CategoryTheory.ObjectProperty.IsClosedUnderLeftDuals`: closure under duals.
* `CategoryTheory.ObjectProperty.fullRigidSubcategory`: the full subcategory on a monoidal property
  closed under duals is rigid.
* `CategoryTheory.ObjectProperty.rightDual_evaluation_hom`,
  `CategoryTheory.ObjectProperty.rightDual_coevaluation_hom`,
  `CategoryTheory.ObjectProperty.leftDual_evaluation_hom`,
  `CategoryTheory.ObjectProperty.leftDual_coevaluation_hom`: the evaluations and coevaluations are
  the ambient ones.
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

export IsClosedUnderRightDuals (prop_rightDual)
export IsClosedUnderLeftDuals (prop_leftDual)

variable [P.IsMonoidal]

/-- An exact pairing between the underlying objects of a full monoidal subcategory is an exact
pairing in that subcategory, obtained by pulling back along the inclusion `P.ι`. -/
instance exactPairingFullSubcategory (X Y : P.FullSubcategory) [ExactPairing X.obj Y.obj] :
    ExactPairing X Y :=
  letI : ExactPairing (P.ι.obj X) (P.ι.obj Y) := inferInstanceAs (ExactPairing X.obj Y.obj)
  .ofFullyFaithful P.ι X Y

/-- The coevaluation of an ambient exact pairing, restricted to a full monoidal subcategory, is
the ambient coevaluation on underlying objects. -/
@[simp]
theorem exactPairingFullSubcategory_coevaluation_hom (X Y : P.FullSubcategory)
    [ExactPairing X.obj Y.obj] : (η_ X Y).hom = η_ X.obj Y.obj :=
  -- By definition of `ExactPairing.ofFullyFaithful`, the coevaluation is the preimage under `P.ι`
  -- of the ambient one composed with the (identity) monoidal constraints of `P.ι`.
  (P.ι.map_preimage _).trans (by simp [← Functor.Monoidal.inv_ε])

/-- The evaluation of an ambient exact pairing, restricted to a full monoidal subcategory, is
the ambient evaluation on underlying objects. -/
@[simp]
theorem exactPairingFullSubcategory_evaluation_hom (X Y : P.FullSubcategory)
    [ExactPairing X.obj Y.obj] : (ε_ X Y).hom = ε_ X.obj Y.obj :=
  -- As above, the evaluation is by definition a preimage under `P.ι`.
  (P.ι.map_preimage _).trans (by simp)

variable (P)

/-- A full monoidal subcategory closed under right duals is right rigid, with the ambient duals. -/
instance fullRightRigidSubcategory [RightRigidCategory C] [P.IsClosedUnderRightDuals] :
    RightRigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, prop_rightDual X.property⟩
      exact := exactPairingFullSubcategory _ _ }

/-- A full monoidal subcategory closed under left duals is left rigid, with the ambient duals. -/
instance fullLeftRigidSubcategory [LeftRigidCategory C] [P.IsClosedUnderLeftDuals] :
    LeftRigidCategory P.FullSubcategory where
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, prop_leftDual X.property⟩
      exact := exactPairingFullSubcategory _ _ }

/-- **A full monoidal subcategory closed under duals is rigid**, with the ambient duals. -/
instance fullRigidSubcategory [RigidCategory C] [P.IsClosedUnderRightDuals]
    [P.IsClosedUnderLeftDuals] : RigidCategory P.FullSubcategory where

/-- The right dual in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem rightDual_obj [RightRigidCategory C] [P.IsClosedUnderRightDuals] (X : P.FullSubcategory) :
    (Xᘁ : P.FullSubcategory).obj = X.objᘁ := (rfl)

/-- The left dual in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem leftDual_obj [LeftRigidCategory C] [P.IsClosedUnderLeftDuals] (X : P.FullSubcategory) :
    (ᘁX : P.FullSubcategory).obj = ᘁX.obj := (rfl)

-- The next four lemmas have high priority because `exactPairingFullSubcategory_evaluation_hom` and
-- `exactPairingFullSubcategory_coevaluation_hom` also apply, and give terms with `(Xᘁ).obj`
-- instead of `X.objᘁ`, which `rightDual_obj` cannot rewrite.

/-- The evaluation of the right dual in a full monoidal subcategory is the ambient one. -/
@[simp high]
theorem rightDual_evaluation_hom [RightRigidCategory C] [P.IsClosedUnderRightDuals]
    (X : P.FullSubcategory) : (ε_ X Xᘁ).hom = ε_ X.obj X.objᘁ :=
  exactPairingFullSubcategory_evaluation_hom X ⟨X.objᘁ, prop_rightDual X.property⟩

/-- The coevaluation of the right dual in a full monoidal subcategory is the ambient one. -/
@[simp high]
theorem rightDual_coevaluation_hom [RightRigidCategory C] [P.IsClosedUnderRightDuals]
    (X : P.FullSubcategory) : (η_ X Xᘁ).hom = η_ X.obj X.objᘁ :=
  exactPairingFullSubcategory_coevaluation_hom X ⟨X.objᘁ, prop_rightDual X.property⟩

/-- The evaluation of the left dual in a full monoidal subcategory is the ambient one. -/
@[simp high]
theorem leftDual_evaluation_hom [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    (X : P.FullSubcategory) : (ε_ (ᘁX) X).hom = ε_ (ᘁX.obj) X.obj :=
  exactPairingFullSubcategory_evaluation_hom ⟨ᘁX.obj, prop_leftDual X.property⟩ X

/-- The coevaluation of the left dual in a full monoidal subcategory is the ambient one. -/
@[simp high]
theorem leftDual_coevaluation_hom [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    (X : P.FullSubcategory) : (η_ (ᘁX) X).hom = η_ (ᘁX.obj) X.obj :=
  exactPairingFullSubcategory_coevaluation_hom ⟨ᘁX.obj, prop_leftDual X.property⟩ X

/-- The right dual of a morphism in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem rightAdjointMate_hom [RightRigidCategory C] [P.IsClosedUnderRightDuals]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : (fᘁ).hom = f.homᘁ := by
  simp only [rightAdjointMate, rightUnitor_def, isoMk_inv, tensorObj_obj, tensorUnit_obj,
    whiskerLeft_def, whiskerRight_def, homMk_hom, associator_def, leftUnitor_def, isoMk_hom,
    FullSubcategory.comp_hom, rightDual_coevaluation_hom, rightDual_evaluation_hom]
  -- The two sides now differ by `rightDual_obj`, which holds by definition. The types of the
  -- morphisms depend on these objects, so it cannot be used for rewriting.
  rfl

/-- The left dual of a morphism in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem leftAdjointMate_hom [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : (ᘁf).hom = ᘁf.hom := by
  simp only [leftAdjointMate, leftUnitor_def, isoMk_inv, tensorObj_obj, tensorUnit_obj,
    whiskerRight_def, whiskerLeft_def, homMk_hom, associator_def, isoMk_hom, rightUnitor_def,
    FullSubcategory.comp_hom, leftDual_coevaluation_hom, leftDual_evaluation_hom]
  -- As above, the two sides differ by `leftDual_obj`.
  rfl

end CategoryTheory.ObjectProperty
