/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import TauCeti.CategoryTheory.Localization.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import TauCeti.CategoryTheory.Monoidal.Category

/-!
# Localization at the twists of morphisms from the unit

Let `C` be a monoidal category and `S` a class of morphisms from the unit to invertible objects, for
example the homogeneous elements in a multiplicative subset of the graded endomorphism ring of the
unit. A morphism `s : 𝟙_ C ⟶ U` acts on every object `X` by the morphism
`X ≅ X ⊗ 𝟙_ C ⟶ X ⊗ U`. The composites of these morphisms with isomorphisms form the class
`S.twists` of *twists* of `S`. This file shows that `S.twists` has a left and a right calculus of
fractions if `S` is closed under tensor products. If `C` is braided, then `S.twists` also is a
monoidal class of morphisms, so the localization of `C` at `S.twists` is again a monoidal category.

The assumptions on `S` are collected in `CategoryTheory.MorphismProperty.IsTwistMultiplicative`.
They allow `S` to contain morphisms `X ⟶ Y` that do not start at the unit, as long as these are
twists of members of `S` that do. In this way they include the homogeneous multiplicative systems of
Dell'Ambrogio and Stevenson, see `TauCeti.CategoryTheory.Localization.Monoidal.CentralTwoRing`.

The calculus of fractions rests on one fact, which needs no braiding: for an invertible object `U`
and `s : 𝟙_ C ⟶ U`, tensoring `U` with `s ⊗ s` on the right is the same as tensoring it with `s` on
the left twice
(`CategoryTheory.MonoidalCategory.rightUnitor_inv_comp_whiskerLeft_tensorHom_self`).

## Main definitions

* `CategoryTheory.MorphismProperty.twists`: the twists of the morphisms from the unit in `S`.
* `CategoryTheory.MorphismProperty.IsTwistMultiplicative`: the condition on `S`.

## Main results

* `CategoryTheory.MorphismProperty.twists_le_iff_le`: a monoidal class of morphisms that respects
  isomorphisms contains `S.twists` exactly when it contains `S`.
* `S.twists` has a left and a right calculus of fractions, and it is monoidal if `C` is braided
  (instances).
* `CategoryTheory.MorphismProperty.exists_twist_comp_map_eq_map` and
  `CategoryTheory.MorphismProperty.map_eq_map_iff_exists_twist`: the morphisms of the localization
  are fractions with denominators in `S`.

## References

* I. Dell'Ambrogio, G. Stevenson, *Even more spectra: tensor triangular comparison maps via graded
  commutative 2-rings*, Appl. Categ. Structures 22 (2014), Section 2, Theorem 2.47.
* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Construction 3.5 and Theorem 3.6.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace MorphismProperty

variable (S : MorphismProperty C)

/-- The class of twists of `S`: the morphisms `X ≅ X ⊗ 𝟙_ C ⟶ X ⊗ U ≅ Y` given by an object `X`, a
morphism `s : 𝟙_ C ⟶ U` in `S` and an isomorphism `X ⊗ U ≅ Y`. The members of `S` that do not start
at the unit play no role. -/
def twists : MorphismProperty C := fun X Y f ↦
  ∃ (U : C) (s : 𝟙_ C ⟶ U) (e : X ⊗ U ≅ Y), S s ∧ (ρ_ X).inv ≫ X ◁ s ≫ e.hom = f

variable {S}

/-- The defining property of the twists. -/
lemma twists_iff {X Y : C} {f : X ⟶ Y} : S.twists f ↔
    ∃ (U : C) (s : 𝟙_ C ⟶ U) (e : X ⊗ U ≅ Y), S s ∧ (ρ_ X).inv ≫ X ◁ s ≫ e.hom = f := Iff.rfl

/-- The action of a member of `S` on `X` is a twist. -/
lemma twists_rightUnitor_inv_comp (X : C) {U : C} {s : 𝟙_ C ⟶ U} (hs : S s) :
    S.twists ((ρ_ X).inv ≫ X ◁ s) := ⟨U, s, Iso.refl _, hs, by simp⟩

instance : S.twists.RespectsIso := .mk _
  (fun e f ⟨U, s, e', hs, h⟩ ↦ ⟨U, s, whiskerRightIso e U ≪≫ e', hs, by
    simp [← h, whisker_exchange_assoc]⟩)
  (fun e f ⟨U, s, e', hs, h⟩ ↦ ⟨U, s, e' ≪≫ e, hs, by simp [← h]⟩)

/-- The tensor product of an object and a member of `S` that starts at the unit is a twist. -/
lemma twists_whiskerLeft_of_unit (X : C) {U : C} {s : 𝟙_ C ⟶ U} (hs : S s) :
    S.twists (X ◁ s) :=
  (S.twists.cancel_left_of_respectsIso (ρ_ X).inv _).1 (twists_rightUnitor_inv_comp X hs)

/-- The members of `S` that start at the unit are twists. -/
lemma twists_of_unit {U : C} {s : 𝟙_ C ⟶ U} (hs : S s) : S.twists s :=
  ⟨U, s, λ_ U, hs, by simp [← unitors_inv_equal]⟩

/-- The twists form the smallest class that respects isomorphisms and contains the morphisms `X ◁ s`
for `s : 𝟙_ C ⟶ U` in `S`. -/
lemma twists_le_iff {W : MorphismProperty C} [W.RespectsIso] :
    S.twists ≤ W ↔ ∀ (X : C) {U : C} (s : 𝟙_ C ⟶ U), S s → W (X ◁ s) := by
  refine ⟨fun h X U s hs ↦ h _ (twists_whiskerLeft_of_unit X hs), ?_⟩
  rintro h X _ _ ⟨U, s, e, hs, rfl⟩
  rw [W.cancel_left_of_respectsIso, W.cancel_right_of_respectsIso]
  exact h X s hs

/-- A larger class of morphisms has more twists. -/
lemma twists_mono {T : MorphismProperty C} (h : S ≤ T) : S.twists ≤ T.twists :=
  twists_le_iff.2 fun X _ s hs ↦ twists_whiskerLeft_of_unit X (h s hs)

/-- The twists are closed under tensoring with objects on the left. -/
lemma twists_whiskerLeft (Z : C) {X Y : C} {f : X ⟶ Y} (hf : S.twists f) :
    S.twists (Z ◁ f) := by
  obtain ⟨U, s, e, hs, rfl⟩ := hf
  exact ⟨U, s, α_ _ _ _ ≪≫ whiskerLeftIso Z e, hs, by simp⟩

/-- A class `S` of morphisms is *twist multiplicative* if its members that start at the unit end at
invertible objects and are closed under tensor products, and if all its members are twists of these.
The unit and the tensor products are only required up to isomorphisms of their targets, so that the
homogeneous elements of a graded ring `⨁ m, (𝟙_ C ⟶ φ m)` are included. -/
class IsTwistMultiplicative (S : MorphismProperty C) : Prop where
  /-- The members of `S` that start at the unit end at invertible objects. -/
  isInvertible {U : C} (s : 𝟙_ C ⟶ U) : S s → IsInvertible U
  /-- `S` contains an isomorphism that starts at the unit. -/
  exists_iso (S) : ∃ (U : C) (e : 𝟙_ C ≅ U), S e.hom
  /-- `S` contains the tensor product of two members, up to an isomorphism of its target. -/
  exists_tensorHom {U V : C} (s : 𝟙_ C ⟶ U) (t : 𝟙_ C ⟶ V) : S s → S t →
    ∃ (W : C) (e : U ⊗ V ≅ W), S ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ e.hom)
  /-- Every member of `S` is a twist of a member that starts at the unit. -/
  le_twists : S ≤ S.twists

section

variable [S.IsTwistMultiplicative]

instance : S.twists.IsMultiplicative where
  id_mem X := by
    obtain ⟨U, e, he⟩ := IsTwistMultiplicative.exists_iso S
    exact ⟨U, e.hom, whiskerLeftIso X e.symm ≪≫ ρ_ X, he, by simp⟩
  comp_mem := by
    rintro X _ _ _ _ ⟨U, s, e, hs, rfl⟩ ⟨V, t, e', ht, rfl⟩
    obtain ⟨W, i, h⟩ := IsTwistMultiplicative.exists_tensorHom s t hs ht
    refine ⟨W, _, whiskerLeftIso X i.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e V ≪≫ e', h, ?_⟩
    simp only [Category.assoc]
    rw [comp_rightUnitor_inv_comp_whiskerLeft_assoc]
    simp [tensorHom_def, unitors_inv_equal]

instance [BraidedCategory C] : S.twists.IsMonoidal :=
  .of_whiskerLeft fun Z _ _ _ hf ↦ twists_whiskerLeft Z hf

/-- A monoidal class of morphisms that respects isomorphisms contains the twists of `S` exactly when
it contains `S`. In a braided category `S.twists` is itself monoidal, so it is the smallest such
class. -/
theorem twists_le_iff_le {W : MorphismProperty C} [W.IsMonoidal] [W.RespectsIso] :
    S.twists ≤ W ↔ S ≤ W :=
  ⟨IsTwistMultiplicative.le_twists.trans, fun h ↦
    twists_le_iff.2 fun X _ s hs ↦ W.whiskerLeft_mem X s (h s hs)⟩

omit [S.IsTwistMultiplicative] in
/-- The action of `s ⊗ s` after a morphism `f : X ⊗ U ⟶ Y` depends only on the composite of `f` with
the action of `s` on `X`. -/
private lemma comp_twist_tensorHom_self {X Y U : C} [IsInvertible U] (s : 𝟙_ C ⟶ U)
    (f : X ⊗ U ⟶ Y) : f ≫ (ρ_ Y).inv ≫ Y ◁ ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s)) =
      ((ρ_ X).inv ≫ X ◁ s ≫ f) ▷ U ≫ Y ◁ ((λ_ U).inv ≫ s ▷ U) := by
  rw [comp_rightUnitor_inv_comp_whiskerLeft]
  have h := congr(X ◁ $(rightUnitor_inv_comp_whiskerLeft_tensorHom_self s) ≫
    (α_ _ _ _).inv ≫ f ▷ (U ⊗ U))
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, ← whisker_exchange]
  simpa using h

omit [S.IsTwistMultiplicative] in
/-- The action of `s ⊗ s` before a morphism `f : X ⊗ (U ⊗ U) ⟶ Y`, tensored with `U`, depends only
on the composite of `f` with the action of `s` on `Y`. -/
private lemma twist_tensorHom_self_comp_whiskerRight {X Y U : C} [IsInvertible U] (s : 𝟙_ C ⟶ U)
    (f : X ⊗ (U ⊗ U) ⟶ Y) : ((ρ_ X).inv ≫ X ◁ ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s)) ≫ f) ▷ U =
      X ◁ ((ρ_ U).inv ≫ U ◁ s) ≫ f ≫ (ρ_ Y).inv ≫ Y ◁ s := by
  rw [comp_rightUnitor_inv_comp_whiskerLeft]
  have h := congr(X ◁ ($(rightUnitor_inv_comp_whiskerLeft_tensorHom_self s) ≫ (α_ _ _ _).inv) ≫
    (α_ _ _ _).inv ≫ f ▷ U)
  simpa [tensorHom_def] using h.symm

/-- The twists have a left calculus of fractions (Dell'Ambrogio–Stevenson 2014, Theorem 2.47). -/
instance : S.twists.HasLeftCalculusOfFractions where
  exists_leftFraction X Y φ := by
    obtain ⟨s', ⟨U, s, e, hs, h⟩, f⟩ := φ
    exact ⟨⟨e.inv ≫ f ▷ U, _, twists_rightUnitor_inv_comp Y hs⟩, by
      simp [← h, comp_rightUnitor_inv_comp_whiskerLeft]⟩
  ext Z X Y f₁ f₂ := by
    rintro _ ⟨U, s, e, hs, rfl⟩ h
    have := IsTwistMultiplicative.isInvertible s hs
    obtain ⟨W, i, ht⟩ := IsTwistMultiplicative.exists_tensorHom s s hs hs
    refine ⟨_, _, twists_rightUnitor_inv_comp Y ht, ?_⟩
    have key (f : X ⟶ Y) :
        e.hom ≫ f ≫ (ρ_ Y).inv ≫ Y ◁ ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s) ≫ i.hom) =
          (((ρ_ Z).inv ≫ Z ◁ s ≫ e.hom) ≫ f) ▷ U ≫ Y ◁ ((λ_ U).inv ≫ s ▷ U) ≫ Y ◁ i.hom := by
      simpa using comp_twist_tensorHom_self s (e.hom ≫ f) =≫ Y ◁ i.hom
    rw [← cancel_epi e.hom, key, key, h]

/-- The twists have a right calculus of fractions (Dell'Ambrogio–Stevenson 2014, Theorem 2.47). -/
instance : S.twists.HasRightCalculusOfFractions where
  exists_rightFraction X Y φ := by
    obtain ⟨f, s', ⟨U, s, e, hs, h⟩⟩ := φ
    have := IsTwistMultiplicative.isInvertible s hs
    let i := (tensorRight U).objObjPreimageIso X
    obtain ⟨g, hg⟩ := (tensorRight U).map_surjective (i.hom ≫ f ≫ e.inv)
    simp only [Functor.flip_obj_map, curriedTensor_map_app] at hg
    exact ⟨⟨_, ⟨U, s, i, hs, rfl⟩, g⟩, by
      simp [← h, comp_rightUnitor_inv_comp_whiskerLeft_assoc, hg]⟩
  ext X Y Z f₁ f₂ := by
    rintro _ ⟨U, s, e, hs, rfl⟩ h
    have := IsTwistMultiplicative.isInvertible s hs
    obtain ⟨W, i, ht⟩ := IsTwistMultiplicative.exists_tensorHom s s hs hs
    have := IsTwistMultiplicative.isInvertible _ ht
    let P := (tensorRight W).objPreimage X
    let j : P ⊗ W ≅ X := (tensorRight W).objObjPreimageIso X
    refine ⟨_, _, ⟨W, _, j, ht, rfl⟩, (tensorRight U).map_injective ?_⟩
    have key (f : X ⟶ Y) :
        (((ρ_ P).inv ≫ P ◁ ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s) ≫ i.hom) ≫ j.hom) ≫ f) ▷ U =
          P ◁ ((ρ_ U).inv ≫ U ◁ s) ≫ (P ◁ i.hom ≫ j.hom) ≫
            (f ≫ (ρ_ Y).inv ≫ Y ◁ s ≫ e.hom) ≫ e.inv := by
      simpa using twist_tensorHom_self_comp_whiskerRight s (P ◁ i.hom ≫ j.hom ≫ f)
    simp only [Functor.flip_obj_map, curriedTensor_map_app]
    rw [key, key, h]

section Localization

variable (S) {D : Type*} [Category* D] (L : C ⥤ D) [L.IsLocalization S.twists]

/-- Every morphism `g : L X ⟶ L Y` in the localization at the twists is a fraction `f / s`, with
`s : 𝟙_ C ⟶ U` in `S` and `f : X ⟶ Y ⊗ U`. -/
theorem exists_twist_comp_map_eq_map {X Y : C} (g : L.obj X ⟶ L.obj Y) :
    ∃ (U : C) (s : 𝟙_ C ⟶ U) (f : X ⟶ Y ⊗ U), S s ∧
      g ≫ L.map ((ρ_ Y).inv ≫ Y ◁ s) = L.map f := by
  obtain ⟨⟨f, _, hs⟩, rfl⟩ := Localization.exists_leftFraction L S.twists g
  obtain ⟨U, s, e, hs, rfl⟩ := hs
  refine ⟨U, s, f ≫ e.inv, hs, ?_⟩
  rw [← cancel_mono (L.map e.hom)]
  simpa using LeftFraction.map_comp_map_s (W := S.twists) ⟨f, _, ⟨U, s, e, hs, rfl⟩⟩ L
    (Localization.inverts L S.twists)

/-- Two morphisms `X ⟶ Y` agree in the localization at the twists exactly when some `s : 𝟙_ C ⟶ U`
in `S` equalizes them, as morphisms to `Y ⊗ U`. -/
theorem map_eq_map_iff_exists_twist {X Y : C} (f g : X ⟶ Y) :
    L.map f = L.map g ↔ ∃ (U : C) (s : 𝟙_ C ⟶ U), S s ∧
      f ≫ (ρ_ Y).inv ≫ Y ◁ s = g ≫ (ρ_ Y).inv ≫ Y ◁ s := by
  rw [map_eq_iff_postcomp L S.twists]
  refine ⟨?_, fun ⟨U, s, hs, h⟩ ↦ ⟨_, _, twists_rightUnitor_inv_comp Y hs, h⟩⟩
  rintro ⟨_, _, ⟨U, s, e, hs, rfl⟩, h⟩
  exact ⟨U, s, hs, (cancel_mono e.hom).1 (by simpa using h)⟩

end Localization

end

end MorphismProperty

end CategoryTheory
