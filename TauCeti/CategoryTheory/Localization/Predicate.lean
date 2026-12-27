/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Complements on localization functors

This file recognizes localization functors up to isomorphism, and shows that they preserve initial,
terminal and zero objects. It also records that a localization functor is a localization with
respect to the class of all morphisms that it inverts, and that the natural transformation induced
on the localized category by a natural isomorphism is an isomorphism, for transformations which are
not given as the morphism of an `Iso` (compare `CategoryTheory.Localization.liftNatIso`).

Mathlib characterizes a localization functor `L : C ⥤ D` with respect to `W` by the strict
universal property of `W.Localization` (`CategoryTheory.Functor.IsLocalization.mk'`). Here a
functor inverting `W` is recognized as a localization from universal properties that only hold up
to isomorphism, as they arise from `∞`-categorical localizations: the localization functor
`W.Q` factors through `L` up to isomorphism, and precomposition with `L` reflects isomorphisms of
endofunctors of `D`.

A localization functor `L : C ⥤ D` preserves terminal objects without any calculus of fractions: if
`X` is terminal, the morphisms `L Y ⟶ L X` induced by `Y ⟶ X` extend to a natural transformation
from the identity of `D` to the constant functor at `L X`, and its naturality determines every
morphism to `L X`. In particular a localization of a category with a zero object has a zero object.

A localization of an essentially small category is essentially small, again without any calculus of
fractions: over a small category, the morphisms of `W.Localization` are classes of finite zigzags.

## Main definitions

* `CategoryTheory.Localization.isTerminalObj`, `CategoryTheory.Localization.isInitialObj`: a
  localization functor sends a terminal object to a terminal object, and an initial object to an
  initial object.

## Main results

* `CategoryTheory.Functor.IsLocalization.of_exists_comp_iso_Q`: the recognition criterion.
* `CategoryTheory.Functor.IsLocalization.essentiallySmall`: a localization of an essentially
  `w`-small category is essentially `w`-small.
* `CategoryTheory.Functor.IsLocalization.isEquivalence_of_le_isomorphisms`: a localization with
  respect to a class of isomorphisms is an equivalence.
* `CategoryTheory.Functor.IsLocalization.inverseImage_isomorphisms`: a localization functor is a
  localization with respect to the class of all morphisms that it inverts.
* `CategoryTheory.Localization.isZero_obj`: a localization functor preserves zero objects.
-/

public section

universe w

namespace CategoryTheory.Functor.IsLocalization

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)

/-- A functor `L : C ⥤ D` inverting `W` is a localization with respect to `W` when the
localization functor `W.Q` factors through `L` up to isomorphism, and two endofunctors of `D`
are isomorphic as soon as their composites with `L` are. -/
theorem of_exists_comp_iso_Q (hL : W.IsInvertedBy L)
    (hS : ∃ G : D ⥤ W.Localization, Nonempty (L ⋙ G ≅ W.Q))
    (hR : ∀ F₁ F₂ : D ⥤ D, Nonempty (L ⋙ F₁ ≅ L ⋙ F₂) → Nonempty (F₁ ≅ F₂)) :
    L.IsLocalization W := by
  obtain ⟨G, ⟨e⟩⟩ := hS
  let F := Localization.Construction.lift L hL
  have hF : W.Q ⋙ F = L := Localization.Construction.fac L hL
  -- The functor `F ⋙ G` is isomorphic to the identity since its composite with `W.Q` is.
  let e₁ : F ⋙ G ≅ 𝟭 _ := (Localization.fullyFaithfulWhiskeringLeft W.Q W _).preimageIso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso hF) G ≪≫ e ≪≫
      (Functor.rightUnitor _).symm)
  -- The functor `G ⋙ F` is isomorphic to the identity since its composite with `L` is.
  obtain ⟨e₂⟩ : Nonempty (G ⋙ F ≅ 𝟭 D) := hR _ _ ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e F ≪≫ eqToIso hF ≪≫ (Functor.rightUnitor _).symm⟩
  exact ⟨hL, (CategoryTheory.Equivalence.mk F G e₁.symm e₂).isEquivalence_functor⟩

/-- A localization functor with respect to a class of isomorphisms is an equivalence. The converse
is `CategoryTheory.Functor.IsLocalization.of_isEquivalence`. -/
theorem isEquivalence_of_le_isomorphisms [L.IsLocalization W]
    (hW : W ≤ MorphismProperty.isomorphisms C) : L.IsEquivalence := by
  have : (𝟭 C).IsLocalization W := for_id W hW
  exact isEquivalence_of_iso (Localization.isoUniqFunctor (𝟭 C) L W L L.leftUnitor).symm

/-- **A localization of an essentially small category is essentially small.** -/
theorem essentiallySmall [L.IsLocalization W] [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} D := by
  -- `D` is also a localization of a small model of `C`.
  let e := equivSmallModel.{w} C
  have : (e.inverse ⋙ L).IsLocalization (W.map e.functor) :=
    .of_equivalence_source L W _ _ e
      (fun _ _ f hf ↦ MorphismProperty.le_isoClosure _ _ (W.map_mem_map e.functor f hf))
      ((MorphismProperty.IsInvertedBy.map_iff W e.functor (e.inverse ⋙ L)).2 <|
        (MorphismProperty.IsInvertedBy.iff_of_iso W (e.funInvIdAssoc L)).2
          (Localization.inverts L W))
      (e.funInvIdAssoc L)
  exact .mk' (Localization.equivalenceFromModel (e.inverse ⋙ L) (W.map e.functor)).symm

/-- A localization functor for a class `W` is also a localization functor for the class of all
morphisms that it sends to isomorphisms. -/
theorem inverseImage_isomorphisms [L.IsLocalization W] :
    L.IsLocalization ((MorphismProperty.isomorphisms D).inverseImage L) :=
  of_equivalence_source L W L _ .refl
    (fun _ _ f hf ↦ MorphismProperty.le_isoClosure _ _ (Localization.inverts L W f hf))
    (fun _ _ _ hf ↦ hf) (Iso.refl _)

end CategoryTheory.Functor.IsLocalization

namespace CategoryTheory.Localization

open Limits

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W]

include W

/-- The natural transformation induced on a localized category by a natural isomorphism is an
isomorphism. -/
instance {E : Type*} [Category* E] (F₁ F₂ : C ⥤ E) (F₁' F₂' : D ⥤ E) [Lifting L W F₁ F₁']
    [Lifting L W F₂ F₂'] (τ : F₁ ⟶ F₂) [IsIso τ] : IsIso (liftNatTrans L W F₁ F₂ F₁' F₂' τ) :=
  (liftNatIso L W F₁ F₂ F₁' F₂' (asIso τ)).isIso_hom

/-- A localization functor sends a terminal object to a terminal object. -/
noncomputable def isTerminalObj {X : C} (hX : IsTerminal X) : IsTerminal (L.obj X) :=
  let τ : 𝟭 D ⟶ (Functor.const D).obj (L.obj X) :=
    liftNatTrans L W L (L ⋙ (Functor.const D).obj (L.obj X)) _ _
      { app Y := L.map (hX.from Y)
        naturality Y Z f := by simp [← L.map_comp] }
  have hτ : τ.app (L.obj X) = 𝟙 _ := by simp [τ]
  IsTerminal.ofUniqueHom τ.app fun Y m ↦ by simpa [hτ] using τ.naturality m

/-- A localization functor sends an initial object to an initial object. -/
noncomputable def isInitialObj {X : C} (hX : IsInitial X) : IsInitial (L.obj X) :=
  (isTerminalObj L.op W.op hX.op).unop

/-- A localization functor preserves zero objects. -/
lemma isZero_obj {X : C} (hX : IsZero X) : IsZero (L.obj X) :=
  have hi := isInitialObj L W hX.isInitial
  have ht := isTerminalObj L W hX.isTerminal
  ⟨fun Y ↦ ⟨⟨⟨hi.to Y⟩, fun _ ↦ hi.hom_ext _ _⟩⟩, fun Y ↦ ⟨⟨⟨ht.from Y⟩, fun _ ↦ ht.hom_ext _ _⟩⟩⟩

end CategoryTheory.Localization
