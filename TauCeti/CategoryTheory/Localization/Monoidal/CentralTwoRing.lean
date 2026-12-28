/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.LocalizerMorphism
public import TauCeti.CategoryTheory.Localization.Monoidal.Twist

/-!
# Homogeneous multiplicative systems in central 2-rings

A *central 2-ring* of a monoidal category `C` is a full subcategory `R` of invertible objects that
contains the unit and is closed under tensor products and inverses. It is a many-object version of
the central ring `End (𝟙_ C)`, which is the case where the objects of `R` are isomorphic to the
unit. A *homogeneous multiplicative system* `S` in `R` is a class of morphisms between objects of
`R` that contains the isomorphisms and is closed under composition and under tensor products with
objects of `R`.

Every member `s : X ⟶ Y` of `S` is the twist by `X` of a member `𝟙_ C ⟶ X⁻¹ ⊗ Y`, so `S` is twist
multiplicative and the calculus of fractions of
`TauCeti.CategoryTheory.Localization.Monoidal.Twist` applies. No new denominators appear between
objects of `R`, so the localization `S⁻¹R` is a full subcategory of the localization of `C` at the
twists of `S`.

## Main definitions

* `CategoryTheory.ObjectProperty.IsCentralTwoRing`: central 2-rings.
* `CategoryTheory.MorphismProperty.IsHomogeneousMultiplicativeSystem`: homogeneous multiplicative
  systems.

## Main results

* `CategoryTheory.MorphismProperty.IsHomogeneousMultiplicativeSystem.of_isMonoidal`: the morphisms
  of a central 2-ring that lie in a monoidal class of morphisms form such a system.
* `CategoryTheory.MorphismProperty.IsHomogeneousMultiplicativeSystem.isTwistMultiplicative`: such a
  system is twist multiplicative.
* `isLocalization_of_fullyFaithful`, in the same namespace: the full subcategory of the localization
  of `C` on the objects of `R` is the localization of `R`.

## References

* I. Dell'Ambrogio, G. Stevenson, *Even more spectra: tensor triangular comparison maps via graded
  commutative 2-rings*, Appl. Categ. Structures 22 (2014), Definitions 2.27 and 3.1, Example 3.2
  and Theorem 3.6.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A class `R` of objects is a *central 2-ring* if it contains the unit and is closed under tensor
products, and if every object of `R` has an inverse in `R`
(Dell'Ambrogio–Stevenson 2014, Definition 3.1). -/
class ObjectProperty.IsCentralTwoRing (R : ObjectProperty C) : Prop extends R.IsMonoidal where
  /-- Every object has an inverse in the class. -/
  exists_tensorIso {X : C} : R X → ∃ Y, R Y ∧ Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

/-- The objects of a central 2-ring are invertible. -/
lemma ObjectProperty.IsCentralTwoRing.isInvertible {R : ObjectProperty C} [R.IsCentralTwoRing]
    {X : C} (hX : R X) : IsInvertible X := by
  obtain ⟨Y, -, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_tensorIso hX
  exact .of_tensorIso e₁ e₂

/-- The invertible objects form a central 2-ring, the largest one
(Dell'Ambrogio–Stevenson 2014, Example 3.2). -/
instance : ObjectProperty.IsCentralTwoRing fun X : C ↦ IsInvertible X where
  prop_unit := .tensorUnit
  prop_tensor _ _ _ _ := .tensorObj
  exists_tensorIso {X} _ := by
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
    exact ⟨Y, .of_tensorIso e₂ e₁, ⟨e₁⟩, ⟨e₂⟩⟩

namespace MorphismProperty

/-- A *homogeneous multiplicative system* in a class `R` of objects is a class of morphisms between
objects of `R` that contains the isomorphisms and is closed under composition and under tensor
products with objects of `R` (Dell'Ambrogio–Stevenson 2014, Definition 2.27). -/
structure IsHomogeneousMultiplicativeSystem (S : MorphismProperty C) (R : ObjectProperty C) :
    Prop where
  /-- The members start at objects of `R`. -/
  prop_source {X Y : C} (f : X ⟶ Y) : S f → R X
  /-- The members end at objects of `R`. -/
  prop_target {X Y : C} (f : X ⟶ Y) : S f → R Y
  /-- The isomorphisms between objects of `R` are members. -/
  of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : R X → R Y → S f
  /-- The class is closed under composition. -/
  comp_mem {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : S f → S g → S (f ≫ g)
  /-- The class is closed under tensoring with objects of `R` on the left. -/
  whiskerLeft {X Y Z : C} (f : Y ⟶ Z) : R X → S f → S (X ◁ f)
  /-- The class is closed under tensoring with objects of `R` on the right. -/
  whiskerRight {X Y Z : C} (f : X ⟶ Y) : S f → R Z → S (f ▷ Z)

namespace IsHomogeneousMultiplicativeSystem

variable {S : MorphismProperty C} {R : ObjectProperty C}

/-- The morphisms between objects of `R` that lie in a monoidal class of morphisms form a
homogeneous multiplicative system. The smallest example consists of the isomorphisms, and the
largest one of all morphisms between objects of `R`. -/
theorem of_isMonoidal [R.IsMonoidal] (W : MorphismProperty C) [W.IsMonoidal] [W.RespectsIso] :
    IsHomogeneousMultiplicativeSystem (fun X Y f ↦ R X ∧ R Y ∧ W f) R where
  prop_source _ h := h.1
  prop_target _ h := h.2.1
  of_isIso f _ hX hY := ⟨hX, hY, W.of_isIso f⟩
  comp_mem f g hf hg := ⟨hf.1, hg.2.1, W.comp_mem f g hf.2.2 hg.2.2⟩
  whiskerLeft f hX hf :=
    ⟨R.prop_tensor hX hf.1, R.prop_tensor hX hf.2.1, W.whiskerLeft_mem _ f hf.2.2⟩
  whiskerRight f hf hZ :=
    ⟨R.prop_tensor hf.1 hZ, R.prop_tensor hf.2.1 hZ, W.whiskerRight_mem f hf.2.2 _⟩

variable [R.IsCentralTwoRing]

/-- A homogeneous multiplicative system in a central 2-ring is twist multiplicative. -/
theorem isTwistMultiplicative (hS : S.IsHomogeneousMultiplicativeSystem R) :
    S.IsTwistMultiplicative where
  isInvertible s hs := ObjectProperty.IsCentralTwoRing.isInvertible (hS.prop_target s hs)
  exists_iso := ⟨_, Iso.refl _, hS.of_isIso _ R.prop_unit R.prop_unit⟩
  exists_tensorHom {U V} s t hs ht := by
    have hU := hS.prop_target s hs
    refine ⟨_, Iso.refl _, hS.comp_mem _ _ (hS.of_isIso _ R.prop_unit
      (R.prop_tensor R.prop_unit R.prop_unit)) ?_⟩
    rw [Iso.refl_hom, Category.comp_id, tensorHom_def]
    exact hS.comp_mem _ _ (hS.whiskerRight s hs R.prop_unit) (hS.whiskerLeft t hU ht)
  le_twists X Y s hs := by
    have hX := hS.prop_source s hs
    have := ObjectProperty.IsCentralTwoRing.isInvertible hX
    obtain ⟨X', hX', ⟨e⟩, -⟩ := ObjectProperty.IsCentralTwoRing.exists_tensorIso hX
    let i : 𝟙_ C ≅ X' ⊗ X := (tensorLeft X).preimageIso
      (ρ_ X ≪≫ (λ_ X).symm ≪≫ whiskerRightIso e.symm X ≪≫ α_ X X' X)
    have hi : X ◁ i.hom = (ρ_ X).hom ≫ (λ_ X).inv ≫ e.inv ▷ X ≫ (α_ X X' X).hom := by
      -- `tensorLeft X` acts on morphisms by left whiskering.
      exact (tensorLeft X).map_preimage _
    refine MorphismProperty.twists_iff.2 ⟨X' ⊗ Y, i.hom ≫ X' ◁ s,
      (α_ X X' Y).symm ≪≫ whiskerRightIso e Y ≪≫ λ_ Y,
      hS.comp_mem _ _ (hS.of_isIso _ R.prop_unit (R.prop_tensor hX' hX))
        (hS.whiskerLeft s hX' hs), ?_⟩
    have h₁ : X ◁ X' ◁ s ≫ (α_ X X' Y).inv = (α_ X X' X).inv ≫ (X ⊗ X') ◁ s := by simp
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeft_comp, hi,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h₁, Iso.hom_inv_id_assoc, whisker_exchange_assoc, leftUnitor_naturality,
      ← comp_whiskerRight_assoc]
    simp

/-- A morphism between objects of `R` is a twist of `S` exactly when it lies in `S`. -/
theorem twists_iff_of_prop (hS : S.IsHomogeneousMultiplicativeSystem R) {X Y : C} (hX : R X)
    (hY : R Y) (f : X ⟶ Y) : S.twists f ↔ S f := by
  refine ⟨?_, fun h ↦ hS.isTwistMultiplicative.le_twists f h⟩
  rw [twists_iff]
  rintro ⟨U, s, e, hs, rfl⟩
  have hXU : R (X ⊗ U) := R.prop_tensor hX (hS.prop_target s hs)
  exact hS.comp_mem _ _ (hS.of_isIso _ hX (R.prop_tensor hX R.prop_unit))
    (hS.comp_mem _ _ (hS.whiskerLeft s hX hs) (hS.of_isIso _ hXU hY))

/-- The twists of `S` restrict to `S` on the full subcategory `R`. -/
theorem inverseImage_ι_twists (hS : S.IsHomogeneousMultiplicativeSystem R) :
    S.twists.inverseImage R.ι = S.inverseImage R.ι := by
  ext X Y f
  exact hS.twists_iff_of_prop X.property Y.property f.hom

/-- The localization of `R` at `S` is a full subcategory of the localization of `C` at the twists of
`S`. -/
theorem isLocalizedFullyFaithful [BraidedCategory C]
    (hS : S.IsHomogeneousMultiplicativeSystem R) :
    (LocalizerMorphism.ofObjectProperty S.twists R).IsLocalizedFullyFaithful := by
  have := hS.isTwistMultiplicative
  refine LocalizerMorphism.isLocalizedFullyFaithful_ofObjectProperty fun X Y f hf hX ↦ ?_
  obtain ⟨U, s, e, hs, -⟩ := MorphismProperty.twists_iff.1 hf
  exact ⟨X ⊗ U, e.inv, R.prop_tensor hX (hS.prop_target s hs),
    (S.twists.cancel_right_of_respectsIso f e.inv).2 hf⟩

/-- **The central 2-ring of a central localization** (Dell'Ambrogio–Stevenson 2014, Theorem 3.6).
Let `L : C ⥤ D` be a localization functor for the twists of `S`. If the restriction of `L` to `R` is
the composite of an essentially surjective functor `F : R ⥤ E` and a fully faithful functor `E ⥤ D`,
for example the inclusion of the essential image, then `F` is a localization functor for `S`. -/
theorem isLocalization_of_fullyFaithful [BraidedCategory C]
    (hS : S.IsHomogeneousMultiplicativeSystem R) {D E : Type*} [Category* D] [Category* E]
    {L : C ⥤ D} [L.IsLocalization S.twists] {F : R.FullSubcategory ⥤ E} {G : E ⥤ D} [G.Full]
    [G.Faithful] [F.EssSurj] (e : R.ι ⋙ L ≅ F ⋙ G) :
    F.IsLocalization (S.inverseImage R.ι) := by
  have := hS.isLocalizedFullyFaithful
  rw [← hS.inverseImage_ι_twists]
  exact (LocalizerMorphism.ofObjectProperty S.twists R).isLocalization_of_isLocalizedFullyFaithful e

end IsHomogeneousMultiplicativeSystem

end MorphismProperty

end CategoryTheory
