/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.SingleObj

/-!
# Braiding the endomorphisms of the tensor unit

The endomorphisms of the tensor unit in a semistrict monoidal bicategory form a braided category.
Its tensor product is composition, and its braiding is the tensorator with the two inputs reversed.
The strict tensor-unit laws transport both fixed-slot tensor actions to the identity functor, while
the two tensorator composition laws become the two braided hexagons.

For the one-object semistrict monoidal bicategory associated to a strict braided monoidal category,
this construction recovers the original braiding.
-/

public section

universe w v u u' v'

namespace TauCeti.SemistrictMonoidal

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B]

private abbrev TensorPair (X : B) :=
  Σ Y : B, ((X ⟶ X) ⥤ (Y ⟶ Y)) × ((X ⟶ X) ⥤ (Y ⟶ Y))

private abbrev TensorPair.left {X : B} (P : TensorPair X) := P.2.1

private abbrev TensorPair.right {X : B} (P : TensorPair X) := P.2.2

private structure Crossing {X : B} (P : TensorPair X) where
  iso (f g : X ⟶ X) :
    P.left.obj g ≫ P.right.obj f ≅ P.right.obj f ≫ P.left.obj g
  natural_left {f f' : X ⟶ X} (η : f ⟶ f') (g : X ⟶ X) :
    (P.left.obj g ◁ P.right.map η) ≫ (iso f' g).hom =
      (iso f g).hom ≫ (P.right.map η ▷ P.left.obj g)
  natural_right (f : X ⟶ X) {g g' : X ⟶ X} (η : g ⟶ g') :
    (P.left.map η ▷ P.right.obj f) ≫ (iso f g').hom =
      (iso f g).hom ≫ (P.right.obj f ◁ P.left.map η)
  comp_left (f₁ f₂ g : X ⟶ X) :
    (iso (f₁ ≫ f₂) g).hom ≍
      (iso f₁ g).hom ▷ P.right.obj f₂ ≫
        (α_ (P.right.obj f₁) (P.left.obj g) (P.right.obj f₂)).hom ≫
        P.right.obj f₁ ◁ (iso f₂ g).hom
  comp_right (f g₁ g₂ : X ⟶ X) :
    (iso f (g₁ ≫ g₂)).hom ≍
      P.left.obj g₁ ◁ (iso f g₂).hom ≫
        (α_ (P.left.obj g₁) (P.right.obj f) (P.left.obj g₂)).inv ≫
        (iso f g₁).hom ▷ P.left.obj g₂

omit [SemistrictMonoidal B] in
private theorem tensorPair_eq {X Y Z : B} (e : Y = Z)
    {F G : (X ⟶ X) ⥤ (Y ⟶ Y)} {F' G' : (X ⟶ X) ⥤ (Z ⟶ Z)}
    (hF : F ≍ F') (hG : G ≍ G') :
    (⟨Y, (F, G)⟩ : TensorPair X) = ⟨Z, (F', G')⟩ := by
  subst Z
  exact congrArg (Sigma.mk Y) (Prod.ext (eq_of_heq hF) (eq_of_heq hG))

private abbrev unitTensorPair : TensorPair (tensorUnit : B) :=
  ⟨tensorUnit ⊠ tensorUnit,
    ((tensorLeft tensorUnit).mapFunctor tensorUnit tensorUnit,
      (tensorRight tensorUnit).mapFunctor tensorUnit tensorUnit)⟩

private abbrev identityTensorPair (X : B) : TensorPair X :=
  ⟨X, (𝟭 (X ⟶ X), 𝟭 (X ⟶ X))⟩

private theorem unitTensorPair_eq_identity :
    unitTensorPair (B := B) = identityTensorPair tensorUnit :=
  tensorPair_eq (tensorUnit_tensorObj tensorUnit)
    (congr_arg_heq (fun F : StrictPseudofunctor B B ↦
      F.mapFunctor tensorUnit tensorUnit) tensorLeft_tensorUnit)
    (congr_arg_heq (fun F : StrictPseudofunctor B B ↦
      F.mapFunctor tensorUnit tensorUnit) tensorRight_tensorUnit)

private def unitCrossing : Crossing (unitTensorPair (B := B)) where
  iso := tensorator
  natural_left := tensorator_hom_naturality_left
  natural_right := tensorator_hom_naturality_right
  comp_left := tensorator_hom_comp_left_heq
  comp_right := tensorator_hom_comp_right_heq

private def identityCrossing : Crossing (identityTensorPair (tensorUnit : B)) :=
  (unitTensorPair_eq_identity (B := B)) ▸ (unitCrossing (B := B))

/-- The braiding isomorphism on endomorphisms of the tensor unit, obtained from the tensorator. -/
def unitBraidIso (f g : EndMonoidal (tensorUnit : B)) : f ≫ g ≅ g ≫ f :=
  (identityCrossing (B := B)).iso g f

/-- The forward unit-endomorphism braiding is the forward tensorator with reversed inputs, up to
the strict tensor-unit transports. -/
theorem unitBraidIso_hom_heq (f g : EndMonoidal (tensorUnit : B)) :
    (unitBraidIso f g).hom ≍ (tensorator g f).hom := by
  let P := unitTensorPair (B := B)
  let Q := identityTensorPair (tensorUnit : B)
  have e : P = Q := unitTensorPair_eq_identity (B := B)
  let U : Crossing P := unitCrossing (B := B)
  change ((e ▸ U : Crossing Q).iso g f).hom ≍ (U.iso g f).hom
  generalize hQ : Q = Q' at e ⊢
  cases e
  rfl

/-- The inverse unit-endomorphism braiding is the inverse tensorator with reversed inputs, up to
the strict tensor-unit transports. -/
theorem unitBraidIso_inv_heq (f g : EndMonoidal (tensorUnit : B)) :
    (unitBraidIso f g).inv ≍ (tensorator g f).inv := by
  let P := unitTensorPair (B := B)
  let Q := identityTensorPair (tensorUnit : B)
  have e : P = Q := unitTensorPair_eq_identity (B := B)
  let U : Crossing P := unitCrossing (B := B)
  change ((e ▸ U : Crossing Q).iso g f).inv ≍ (U.iso g f).inv
  generalize hQ : Q = Q' at e ⊢
  cases e
  rfl

private theorem unitBraid_naturality_right (f : EndMonoidal (tensorUnit : B))
    {g h : EndMonoidal tensorUnit} (η : g ⟶ h) :
    (f ◁ η) ≫ (unitBraidIso f h).hom = (unitBraidIso f g).hom ≫ (η ▷ f) :=
  (identityCrossing (B := B)).natural_left η f

/-- The endomorphisms of the tensor unit of a semistrict monoidal bicategory form a braided
category under composition. -/
@[instance_reducible, instance]
def endUnitBraided : BraidedCategory (EndMonoidal (tensorUnit : B)) where
  braiding := unitBraidIso
  braiding_naturality_right := unitBraid_naturality_right
  braiding_naturality_left η g := (identityCrossing (B := B)).natural_right g η
  hexagon_forward X Y Z := by
    change (α_ X Y Z).hom ≫ (unitBraidIso X (Y ≫ Z)).hom ≫ (α_ Y Z X).hom =
      ((unitBraidIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (unitBraidIso X Z).hom)
    apply eq_of_heq
    rw [Strict.associator_eqToIso X Y Z, Strict.associator_eqToIso Y Z X]
    simp only [eqToIso.hom, eqToHom_comp_heq_iff]
    simp only [comp_eqToHom_heq_iff]
    exact (identityCrossing (B := B)).comp_left Y Z X
  hexagon_reverse X Y Z := by
    change (α_ X Y Z).inv ≫ (unitBraidIso (X ≫ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (unitBraidIso Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((unitBraidIso X Z).hom ▷ Y)
    apply eq_of_heq
    rw [Strict.associator_eqToIso X Y Z, Strict.associator_eqToIso Z X Y]
    simp only [eqToIso.inv, eqToHom_comp_heq_iff]
    simp only [comp_eqToHom_heq_iff]
    exact (identityCrossing (B := B)).comp_right Z X Y

/-- The braided structure uses the tensorator-derived unit braiding.
This component formula also identifies the braiding after an ordinary module import. -/
@[simp]
theorem endUnitBraided_braiding (f g : EndMonoidal (tensorUnit : B)) :
    (endUnitBraided (B := B)).braiding f g = unitBraidIso f g := by rfl

section SingleObj

open MonoidalCategory

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [BraidedCategory C]
  [Bicategory.Strict (MonoidalSingleObj C)]

/-- On a strict braided monoidal category regarded as a one-object semistrict monoidal
bicategory, the induced forward unit-endomorphism braiding is the original braiding. -/
theorem unitBraidIso_monoidalSingleObj_hom (f g : C) :
    (unitBraidIso (B := MonoidalSingleObj C) f g).hom = (β_ f g).hom :=
  eq_of_heq (unitBraidIso_hom_heq (B := MonoidalSingleObj C) f g)

/-- On a strict braided monoidal category regarded as a one-object semistrict monoidal
bicategory, the induced inverse unit-endomorphism braiding is the original inverse braiding. -/
theorem unitBraidIso_monoidalSingleObj_inv (f g : C) :
    (unitBraidIso (B := MonoidalSingleObj C) f g).inv = (β_ f g).inv :=
  eq_of_heq (unitBraidIso_inv_heq (B := MonoidalSingleObj C) f g)

end SingleObj

end TauCeti.SemistrictMonoidal
