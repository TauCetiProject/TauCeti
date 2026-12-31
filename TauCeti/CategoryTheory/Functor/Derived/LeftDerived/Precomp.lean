/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Left derived functors along a composite of localization functors

Let `L₀ : C ⥤ K` be a localization functor for `W₀`, and `L : K ⥤ D` a localization functor for
`W`, such that `L₀ ⋙ L` is a localization functor for `W'`. A typical instance is the quotient
functor from cochain complexes to the homotopy category, followed by the localization of the
homotopy category at quasi-isomorphisms: then `W'` is the class of quasi-isomorphisms of cochain
complexes.

Precomposition with `L₀` is fully faithful on functor categories, so it identifies right
extensions of `F : K ⥤ H` along `L` with right extensions of `L₀ ⋙ F` along `L₀ ⋙ L`
(`CategoryTheory.Functor.isEquivalence_rightExtensionPrecomp_of_isLocalization`). Hence `F` has a
left derived functor with respect to `W` if and only if `L₀ ⋙ F` has one with respect to `W'`
(`CategoryTheory.Functor.hasLeftDerivedFunctor_iff_precomp_of_isLocalization`), and a pair
`(LF, α)` is a left derived functor of `F` if and only if `(LF, α)` precomposed with `L₀` is a left
derived functor of `L₀ ⋙ F`
(`CategoryTheory.Functor.isLeftDerivedFunctor_iff_precomp_of_isLocalization`).

This lets a left derived functor on the homotopy category be constructed and recognized from data
on cochain complexes, for instance from a left derivability structure on cochain complexes.
Mathlib's `CategoryTheory.Functor.isRightKanExtension_iff_precomp` is the case where `L₀` is an
equivalence.
-/

public section

namespace CategoryTheory.Functor

open Limits Localization

variable {C K D H : Type*} [Category* C] [Category* K] [Category* D] [Category* H]
  (L₀ : C ⥤ K) (W₀ : MorphismProperty C) [L₀.IsLocalization W₀] {L : K ⥤ D} (F : K ⥤ H)

include W₀ in
/-- Precomposition with a localization functor `L₀` is an equivalence from right extensions of `F`
along `L` to right extensions of `L₀ ⋙ F` along `L₀ ⋙ L`. -/
lemma isEquivalence_rightExtensionPrecomp_of_isLocalization :
    (RightExtension.precomp L F L₀).IsEquivalence := by
  have := full_whiskeringLeft L₀ W₀ H
  have := faithful_whiskeringLeft L₀ W₀ H
  exact CostructuredArrow.isEquivalenceMap₂ _ _

variable (W : MorphismProperty K) (W' : MorphismProperty C) [L.IsLocalization W]
  [(L₀ ⋙ L).IsLocalization W']

variable (L) in
include W₀ L in
/-- If `L₀` is a localization functor and `L`, `L₀ ⋙ L` are localization functors for `W`, `W'`,
then `F` has a left derived functor with respect to `W` if and only if `L₀ ⋙ F` has one with
respect to `W'`. -/
lemma hasLeftDerivedFunctor_iff_precomp_of_isLocalization :
    F.HasLeftDerivedFunctor W ↔ (L₀ ⋙ F).HasLeftDerivedFunctor W' := by
  rw [hasLeftDerivedFunctor_iff F L W, hasLeftDerivedFunctor_iff (L₀ ⋙ F) (L₀ ⋙ L) W']
  have := isEquivalence_rightExtensionPrecomp_of_isLocalization L₀ W₀ (L := L) F
  exact (RightExtension.precomp L F L₀).asEquivalence.hasTerminal_iff

variable {F} {LF : D ⥤ H} (α : L ⋙ LF ⟶ F)

include W₀ in
/-- If `L₀` is a localization functor and `L`, `L₀ ⋙ L` are localization functors for `W`, `W'`,
then `(LF, α)` is a left derived functor of `F` with respect to `W` if and only if
`(LF, α)` precomposed with `L₀` is a left derived functor of `L₀ ⋙ F` with respect to `W'`. -/
lemma isLeftDerivedFunctor_iff_precomp_of_isLocalization :
    LF.IsLeftDerivedFunctor α W ↔
      LF.IsLeftDerivedFunctor ((associator _ _ _).hom ≫ whiskerLeft L₀ α) W' := by
  rw [isLeftDerivedFunctor_iff_isRightKanExtension, isLeftDerivedFunctor_iff_isRightKanExtension]
  have := isEquivalence_rightExtensionPrecomp_of_isLocalization L₀ W₀ (L := L) F
  let e : (RightExtension.mk _ α).IsUniversal ≃
      (RightExtension.mk _ ((associator _ _ _).hom ≫ whiskerLeft L₀ α)).IsUniversal :=
    (IsTerminal.isTerminalIffObj (RightExtension.precomp L F L₀) _).trans
      (IsTerminal.equivOfIso (CostructuredArrow.isoMk (Iso.refl _)))
  exact ⟨fun _ ↦ ⟨⟨e (isUniversalOfIsRightKanExtension _ _)⟩⟩,
    fun _ ↦ ⟨⟨e.symm (isUniversalOfIsRightKanExtension _ _)⟩⟩⟩

end CategoryTheory.Functor
