/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.EnrichedRestriction
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.BraidExponent
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Type-enriched restriction to even strand counts

The full subcategory of even strand counts retains every exponent on its objects. Its
one-object Gray monoid is a locally fully faithful sub-bicategory of the braid-exponent
example.
-/

public section

namespace TauCeti.BraidExponent

open CategoryTheory MonoidalCategory SemistrictMonoidal

/-- The object property selecting even strand counts. -/
def evenStrands : ObjectProperty BraidExponent := fun n ↦ Even n.strands

instance : evenStrands.IsMonoidal where
  prop_unit := ⟨0, rfl⟩
  prop_tensor _ _ hm hn := hm.add hn

private abbrev EvenStrands := evenStrands.FullSubcategory

private abbrev S := MonoidalSingleObj EvenStrands
private abbrev B := MonoidalSingleObj BraidExponent

private lemma evenEqToHom_exponent {f g : EvenStrands} (h : f = g) :
    Hom.exponent ((eqToHom h : f ⟶ g).hom) = 0 := by
  subst h
  rfl

instance : CategoryTheory.Bicategory.Strict (MonoidalSingleObj evenStrands.FullSubcategory) where
  id_comp f := ObjectProperty.FullSubcategory.ext
    (BraidExponent.ext (Nat.zero_add (f : EvenStrands).obj.strands))
  comp_id _ := rfl
  assoc f g h := ObjectProperty.FullSubcategory.ext
    (BraidExponent.ext (Nat.add_assoc (f : EvenStrands).obj.strands
      (g : EvenStrands).obj.strands (h : EvenStrands).obj.strands))
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply evenStrands.ι.map_injective
    apply hom_ext
    exact (evenEqToHom_exponent _).symm
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply evenStrands.ι.map_injective
    apply hom_ext
    exact (evenEqToHom_exponent _).symm
  associator_eqToIso f g h := by
    apply Iso.ext
    apply evenStrands.ι.map_injective
    apply hom_ext
    exact (evenEqToHom_exponent _).symm

/-- The one-object semistrict inclusion of even strand counts. -/
def evenInclusion :
    SemistrictMonoidalFunctor (MonoidalSingleObj evenStrands.FullSubcategory)
      (MonoidalSingleObj BraidExponent) where
  toStrictPseudofunctor := .mk''
    { obj := fun _ ↦ MonoidalSingleObj.star BraidExponent
      map := fun f ↦ (f : EvenStrands).obj
      map₂ := fun η ↦ η.hom }
  obj_tensorObj _ _ := rfl
  obj_tensorUnit := rfl
  map_tensorLeftMap _ _ _ _ := HEq.rfl
  map_tensorRightMap _ _ := HEq.rfl
  map₂_tensorLeftMap₂ _ _ _ _ _ _ := HEq.rfl
  map₂_tensorRightMap₂ _ _ := HEq.rfl
  map₂_tensorator_hom _ _ := HEq.rfl

/-- All exponents between retained strand counts are kept. -/
def evenInclusionFullyFaithful (a b : MonoidalSingleObj evenStrands.FullSubcategory) :
    (evenInclusion.mapFunctor a b).FullyFaithful :=
  evenStrands.fullyFaithfulι

private def two : MonoidalSingleObj.star EvenStrands ⟶ MonoidalSingleObj.star EvenStrands :=
  ⟨⟨2⟩, ⟨1, rfl⟩⟩

example : Hom.exponent (evenInclusion.map₂ (tensorator two two).hom) = 4 := rfl
example : Hom.exponent (evenInclusion.map₂ (tensorator two two).inv) = -4 := rfl
example : Hom.exponent (evenInclusion.map₂
    ((tensorator two two).hom ≫ (tensorator two two).inv)) = 0 := rfl

private instance typeEnrichment (a b : B) : EnrichedOrdinaryCategory (Type) (a ⟶ b) where
  toEnrichedCategory := enrichedCategoryTypeOfCategory _
  homEquiv :=
    { toFun := fun η ↦ ↾fun _ ↦ η
      invFun := fun p ↦ p PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by ext ⟨⟩; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

@[reducible]
private def typeEnrichedTensor (a b c d : B)
    (K : (a ⟶ b) × (c ⟶ d) ⥤ ((a ⊠ c) ⟶ (b ⊠ d))) :
    EnrichedFunctor (Type) ((a ⟶ b) × (c ⟶ d)) ((a ⊠ c) ⟶ (b ⊠ d)) where
  obj := K.obj
  map _ _ := ↾fun p ↦ K.map p
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro _
    exact K.map_id x
  map_comp x y z := by
    apply ConcreteCategory.hom_ext
    intro p
    exact K.map_comp p.1 p.2

private abbrev ambientStar := MonoidalSingleObj.star BraidExponent

private noncomputable abbrev ambientForward :=
  typeEnrichedTensor ambientStar ambientStar ambientStar ambientStar
    (tensorHomFunctor ambientStar ambientStar ambientStar ambientStar)

private noncomputable abbrev ambientReverse :=
  typeEnrichedTensor ambientStar ambientStar ambientStar ambientStar
    (tensorHomFunctorReverse ambientStar ambientStar ambientStar ambientStar)

private abbrev evenStar := MonoidalSingleObj.star EvenStrands

private abbrev AmbientPair :=
  (ambientStar ⟶ ambientStar) × (ambientStar ⟶ ambientStar)

private theorem ambientForward_obj (x : AmbientPair) :
    ambientForward.obj x =
      tensorLeftMap (evenInclusion.obj evenStar) x.2 ≫
        tensorRightMap x.1 (evenInclusion.obj evenStar) := by
  exact tensorHomFunctor_obj ambientStar ambientStar ambientStar ambientStar x

private theorem ambientReverse_obj (x : AmbientPair) :
    ambientReverse.obj x =
      tensorRightMap x.1 (evenInclusion.obj evenStar) ≫
        tensorLeftMap (evenInclusion.obj evenStar) x.2 := by
  exact tensorHomFunctorReverse_obj ambientStar ambientStar ambientStar ambientStar x

private noncomputable def ambientComparison (x : AmbientPair) :
    ambientForward.obj x ≅ ambientReverse.obj x :=
  evenInclusion.ambientTensorator (a := evenStar) (b := evenStar) (c := evenStar) (d := evenStar)
    ambientForward ambientReverse ambientForward_obj ambientReverse_obj x

private theorem ambientComparison_hom (x : AmbientPair) :
    (ambientComparison x).hom ≍ (tensorator x.1 x.2).hom := by
  exact evenInclusion.ambientTensorator_hom_heq
    (a := evenStar) (b := evenStar) (c := evenStar) (d := evenStar)
    ambientForward ambientReverse ambientForward_obj ambientReverse_obj x

private theorem ambientWholeNaturality (x y : AmbientPair) :
    ambientForward.map x y ≫
        eHomWhiskerLeft (Type) (ambientForward.obj x) (ambientComparison y).hom =
      ambientReverse.map x y ≫
        eHomWhiskerRight (Type) (ambientComparison x).hom (ambientReverse.obj y) := by
  apply ConcreteCategory.hom_ext
  intro p
  let α := (tensoratorNatIso ambientStar ambientStar ambientStar ambientStar).hom
  have happ (z : AmbientPair) : (ambientComparison z).hom = α.app z := by
    apply eq_of_heq
    exact (ambientComparison_hom z).trans
      (tensoratorNatIso_hom_app ambientStar ambientStar ambientStar ambientStar z).symm
  change (tensorHomFunctor ambientStar ambientStar ambientStar ambientStar).map p ≫
      (ambientComparison y).hom =
    (ambientComparison x).hom ≫
      (tensorHomFunctorReverse ambientStar ambientStar ambientStar ambientStar).map p
  rw [happ y, happ x]
  exact α.naturality p

private theorem ambientWholeNaturalityInv (x y : AmbientPair) :
    ambientReverse.map x y ≫
        eHomWhiskerLeft (Type) (ambientReverse.obj x) (ambientComparison y).inv =
      ambientForward.map x y ≫
        eHomWhiskerRight (Type) (ambientComparison x).inv (ambientForward.obj y) := by
  have cancel (z : AmbientPair) : inv (ambientComparison z).hom = (ambientComparison z).inv :=
    IsIso.inv_eq_of_hom_inv_id (ambientComparison z).hom_inv_id
  simpa only [cancel] using
    comp_eHomWhiskerLeft_inv_eq_comp_eHomWhiskerRight_inv (V := Type)
      (ambientForward.map x y) (ambientReverse.map x y)
      (ambientComparison x).hom (ambientComparison y).hom (ambientWholeNaturality x y)

private noncomputable def evenTensorator :=
  evenInclusion.restrictTensoratorHom evenInclusionFullyFaithful
    (a := evenStar) (b := evenStar) (c := evenStar) (d := evenStar) ambientForward ambientReverse
    ambientForward_obj ambientReverse_obj ambientWholeNaturality

private noncomputable def evenTensoratorInv :=
  evenInclusion.restrictTensoratorInv evenInclusionFullyFaithful
    (a := evenStar) (b := evenStar) (c := evenStar) (d := evenStar) ambientForward ambientReverse
    ambientForward_obj ambientReverse_obj ambientWholeNaturalityInv

example :
    letI := evenInclusion.restrictLocal evenInclusionFullyFaithful evenStar evenStar (V := Type)
    evenTensorator.app (two, two) ≍ eHomEquiv (Type) (tensorator two two).hom := by
  exact evenInclusion.restrictTensoratorHom_app evenInclusionFullyFaithful
    (a := evenStar) (b := evenStar) (c := evenStar) (d := evenStar)
    ambientForward ambientReverse ambientForward_obj ambientReverse_obj ambientWholeNaturality
    (two, two)

example :
    letI := evenInclusion.restrictLocal evenInclusionFullyFaithful evenStar evenStar (V := Type)
    evenTensoratorInv.app (two, two) ≍ eHomEquiv (Type) (tensorator two two).inv := by
  exact evenInclusion.restrictTensoratorInv_app evenInclusionFullyFaithful
    (a := evenStar) (b := evenStar) (c := evenStar) (d := evenStar)
    ambientForward ambientReverse ambientForward_obj ambientReverse_obj ambientWholeNaturalityInv
    (two, two)

end TauCeti.BraidExponent
