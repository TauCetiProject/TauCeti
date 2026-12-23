/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Localization.Preadditive

/-!
# Complements on localization functors

This file recognizes localization functors up to isomorphism, shows that they preserve initial,
terminal and zero objects, and that exact sequences of functors descend to localized categories.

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

## Main definitions

* `CategoryTheory.Localization.isTerminalObj`, `CategoryTheory.Localization.isInitialObj`: a
  localization functor sends a terminal object to a terminal object, and an initial object to an
  initial object.

## Main results

* `CategoryTheory.Functor.IsLocalization.of_exists_comp_iso_Q`: the recognition criterion.
* `CategoryTheory.Localization.isZero_obj`: a localization functor preserves zero objects.
* `CategoryTheory.Localization.exact_liftNatTrans_app`: if a sequence `F₁ ⟶ F₂ ⟶ F₃` of functors on
  `C` is exact at every object of `C`, the sequence it induces between functors on `D` is exact at
  every object of `D`.
-/

public section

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

end CategoryTheory.Functor.IsLocalization

namespace CategoryTheory.Localization

open Limits

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W]

include W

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

section LiftNatTrans

variable {E : Type*} [Category* E] [HasZeroMorphisms E] {F₁ F₂ F₃ : C ⥤ E} (F₁' F₂' F₃' : D ⥤ E)
  [Lifting L W F₁ F₁'] [Lifting L W F₂ F₂'] [Lifting L W F₃ F₃'] (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃)

/-- The natural transformations induced on a localized category compose to zero if the original
ones do. -/
lemma liftNatTrans_app_comp_liftNatTrans_app_eq_zero (w : ∀ X, α.app X ≫ β.app X = 0) (Y : D) :
    (liftNatTrans L W F₁ F₂ F₁' F₂' α).app Y ≫ (liftNatTrans L W F₂ F₃ F₂' F₃' β).app Y = 0 := by
  have h : α ≫ β = 0 := by ext X; exact w X
  rw [← NatTrans.comp_app, comp_liftNatTrans, h, liftNatTrans_zero, zero_app]

/-- A sequence `F₁ ⟶ F₂ ⟶ F₃` of functors inverting `W` that is exact at every object induces a
sequence of functors on the localized category that is exact at every object. -/
lemma exact_liftNatTrans_app (w : ∀ X, α.app X ≫ β.app X = 0)
    (h : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).Exact) (Y : D) :
    (ShortComplex.mk _ _
      (liftNatTrans_app_comp_liftNatTrans_app_eq_zero L W F₁' F₂' F₃' α β w Y)).Exact := by
  have := essSurj L W
  let S (Y : D) : ShortComplex E := ShortComplex.mk _ _
    (liftNatTrans_app_comp_liftNatTrans_app_eq_zero L W F₁' F₂' F₃' α β w Y)
  let e : S (L.obj (L.objPreimage Y)) ≅ S Y :=
    ShortComplex.isoMk (F₁'.mapIso (L.objObjPreimageIso Y)) (F₂'.mapIso (L.objObjPreimageIso Y))
      (F₃'.mapIso (L.objObjPreimageIso Y)) (by simp [S]) (by simp [S])
  let e' : S (L.obj (L.objPreimage Y)) ≅ ShortComplex.mk _ _ (w (L.objPreimage Y)) :=
    ShortComplex.isoMk ((Lifting.iso L W F₁ F₁').app _) ((Lifting.iso L W F₂ F₂').app _)
      ((Lifting.iso L W F₃ F₃').app _) (by simp [S]) (by simp [S])
  exact ShortComplex.exact_of_iso (e'.symm ≪≫ e) (h _)

end LiftNatTrans

end CategoryTheory.Localization
