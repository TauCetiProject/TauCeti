/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Injective.Basic

/-!
# Injective objects and split monomorphisms

An object `X` of an abelian category is injective exactly when every monomorphism out of `X`
splits. One direction holds in any category: a retraction of a monomorphism `f : X ⟶ Y` extends
`𝟙 X` along `f`. For the other, a morphism `g : A ⟶ X` is extended along a monomorphism
`f : A ⟶ B` by pushing `f` out along `g`. In an abelian category the leg `X ⟶ pushout f g` is
again a monomorphism, and composing the other leg with a retraction of it extends `g`.

This is how injectivity is checked when splittings are what one can produce, as in a finite
semisimple category, where a monomorphism out of a simple object splits.
-/

public section

namespace TauCeti

open CategoryTheory Limits

universe w v u

section

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An object of an abelian category is injective exactly when every monomorphism out of it
splits. -/
theorem injective_iff_forall_isSplitMono (X : C) :
    Injective X ↔ ∀ ⦃Y : C⦄ (f : X ⟶ Y) [Mono f], IsSplitMono f := by
  refine ⟨fun _ _ f _ ↦ IsSplitMono.mk' ⟨Injective.factorThru (𝟙 X) f, by simp⟩, fun h ↦ ⟨?_⟩⟩
  intro A B g f _
  -- The pushout of the monomorphism `f` along `g` is a monomorphism out of `X`, so it splits.
  have := h (pushout.inr f g)
  exact ⟨pushout.inl f g ≫ retraction (pushout.inr f g), by
    rw [pushout.condition_assoc, IsSplitMono.id, Category.comp_id]⟩

/-- For an injective object `E` of a `k`-linear abelian category, the contravariant linear Hom
functor `Hom(-, E)` preserves homology. -/
instance preservesHomology_linearYoneda_obj {k : Type*} [Ring k] [Linear k C]
    (E : C) [Injective E] : ((linearYoneda k C).obj E).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun S hS ↦
    (S.map ((linearYoneda k C).obj E)).exact_iff_exact_map_forget₂.2 ?_
  exact (hS.map (preadditiveYonedaObj E)).map (forget₂ (ModuleCat.{v} (End E)) AddCommGrpCat.{v})

end

/-- For an injective `R`-module `E`, the universe-lifted linear Hom functor
`Hom_R(-, E) ⋙ ulift` preserves homology. -/
instance preservesHomology_linearYoneda_comp_ulift {R : Type*} [CommRing R]
    (E : ModuleCat.{w} R) [Injective E] :
    ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙
      ModuleCat.uliftFunctor.{u, w} R).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS ↦
    (hS.map ((linearYoneda R (ModuleCat.{w} R)).obj E)).map (ModuleCat.uliftFunctor.{u, w} R)

end TauCeti
