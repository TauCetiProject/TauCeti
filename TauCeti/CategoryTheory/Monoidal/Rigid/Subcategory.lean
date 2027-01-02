/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Duality in full monoidal subcategories

An exact pairing between two objects of a monoidal category restricts to any full monoidal
subcategory containing both objects: it is pulled back along the fully faithful monoidal
inclusion by `CategoryTheory.ExactPairing.ofFullyFaithful`. Its evaluation and coevaluation are
the ambient ones on underlying objects. Consequently an object and a chosen dual that both
satisfy a monoidal property remain dual to one another after imposing that property.
Conversely, the inclusion carries an exact pairing in the subcategory to one in the ambient
category, again with the same evaluation and coevaluation.

If the ambient category is rigid and the property is closed under right and left duals, then the
full subcategory is rigid, with the ambient duals, evaluations and coevaluations.

The ambient category need not be rigid: if every object with the property has a right dual that also
has the property, then the full subcategory is right rigid, for a choice of such duals.

## Main declarations

* `CategoryTheory.ObjectProperty.exactPairingFullSubcategory`: an ambient exact pairing induces
  one in a full monoidal subcategory.
* `CategoryTheory.ObjectProperty.ι_mapExactPairing_evaluation` and
  `CategoryTheory.ObjectProperty.ι_mapExactPairing_coevaluation`: the image under the inclusion of
  an exact pairing in the subcategory has the same evaluation and coevaluation.
* `CategoryTheory.ObjectProperty.rightRigidCategoryOfExists`: the full subcategory on a monoidal
  property is right rigid if each of its objects has a right dual in it.
* `CategoryTheory.ObjectProperty.rightMate_hom` and `CategoryTheory.ObjectProperty.leftMate_hom`
  identify mates for restricted pairings with the ambient mates, without assuming rigidity.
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

-- The next two lemmas are not `simp` lemmas: they would rewrite the left sides of the `simp` lemmas
-- `ExactPairing.coevaluation_evaluation` and `ExactPairing.evaluation_coevaluation`.
variable (P) in
/-- The evaluation of the image under the inclusion `P.ι` of an exact pairing in a full monoidal
subcategory is the underlying morphism of the original evaluation. -/
theorem ι_mapExactPairing_evaluation (X Y : P.FullSubcategory) [ExactPairing X Y] :
    @ExactPairing.evaluation C _ _ X.obj Y.obj (P.ι.mapExactPairing X Y) = (ε_ X Y).hom :=
  -- The comparisons of `P.ι` are identities.
  (Functor.mapExactPairing_evaluation (F := P.ι) X Y).trans (by simp)

variable (P) in
/-- The coevaluation of the image under the inclusion `P.ι` of an exact pairing in a full monoidal
subcategory is the underlying morphism of the original coevaluation. -/
theorem ι_mapExactPairing_coevaluation (X Y : P.FullSubcategory) [ExactPairing X Y] :
    @ExactPairing.coevaluation C _ _ X.obj Y.obj (P.ι.mapExactPairing X Y) = (η_ X Y).hom :=
  -- As above, the comparisons of `P.ι` are identities.
  (Functor.mapExactPairing_coevaluation (F := P.ι) X Y).trans (by simp)

/-- Taking the right mate for two restricted exact pairings gives the ambient right mate
on underlying morphisms. -/
@[simp] theorem rightMate_hom {X X' Y Y' : P.FullSubcategory}
    [pX : ExactPairing X.obj X'.obj] [pY : ExactPairing Y.obj Y'.obj] (f : X ⟶ Y) :
    (ExactPairing.rightMate (exactPairingFullSubcategory X X')
      (exactPairingFullSubcategory Y Y') f).hom = ExactPairing.rightMate pX pY f.hom :=
  P.ι.map_rightMate_of_evaluation (𝟙 _) (exactPairingFullSubcategory X X')
    (exactPairingFullSubcategory Y Y') pX pY
    (by simp) (by simp) f

/-- Taking the left mate for two restricted exact pairings gives the ambient left mate
on underlying morphisms. -/
@[simp] theorem leftMate_hom {X X' Y Y' : P.FullSubcategory}
    [pX : ExactPairing X'.obj X.obj] [pY : ExactPairing Y'.obj Y.obj] (f : X ⟶ Y) :
    (ExactPairing.leftMate (exactPairingFullSubcategory X' X)
      (exactPairingFullSubcategory Y' Y) f).hom = ExactPairing.leftMate pX pY f.hom :=
  P.ι.map_leftMate_of_evaluation (𝟙 _) (exactPairingFullSubcategory X' X)
    (exactPairingFullSubcategory Y' Y) pX pY
    (by simp) (by simp) f

/-- If every object with the monoidal property `P` has a right dual with the property, then the full
subcategory of these objects is right rigid. The ambient category need not be rigid. The duals are
chosen, so this is not an instance. The pairing of `X` with its chosen dual gives an exact pairing
of the underlying objects, with the same evaluation and coevaluation, by
`CategoryTheory.Functor.mapExactPairing` for the inclusion `P.ι`. -/
@[implicit_reducible]
def rightRigidCategoryOfExists (h : ∀ X, P X → ∃ Y, P Y ∧ Nonempty (ExactPairing X Y)) :
    RightRigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨_, (h X.obj X.property).choose_spec.1⟩
      exact :=
        letI := (h X.obj X.property).choose_spec.2.some
        exactPairingFullSubcategory _ _ }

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
  rw [TauCeti.rightAdjointMate_eq_rightMate, TauCeti.rightAdjointMate_eq_rightMate]
  exact rightMate_hom (X' := ⟨X.objᘁ, prop_rightDual X.property⟩)
    (Y' := ⟨Y.objᘁ, prop_rightDual Y.property⟩) f

/-- The left dual of a morphism in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem leftAdjointMate_hom [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : (ᘁf).hom = ᘁf.hom := by
  rw [TauCeti.leftAdjointMate_eq_leftMate, TauCeti.leftAdjointMate_eq_leftMate]
  exact leftMate_hom (X' := ⟨ᘁX.obj, prop_leftDual X.property⟩)
    (Y' := ⟨ᘁY.obj, prop_leftDual Y.property⟩) f

end CategoryTheory.ObjectProperty
