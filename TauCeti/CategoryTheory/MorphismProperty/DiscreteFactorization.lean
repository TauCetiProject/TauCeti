/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Factorizations of maps between discrete diagrams

Right cancellation and composition pass to objectwise morphism properties on any
functor category. Over a discrete index category, factorizations can also be chosen
independently at every object.
-/

universe u v

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}

/-- Closure under composition and right cancellation hold objectwise. -/
public theorem functorCategory_cancel (J : Type*) [Category* J]
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    {X Y Z : J ⥤ C} (q : X ⟶ Y) (p : Y ⟶ Z) (hp : E₁.functorCategory J p) :
    E₁.functorCategory J (q ≫ p) ↔ E₁.functorCategory J q :=
  forall_congr' fun j ↦ h₁ (q.app j) (p.app j) (hp j)

/-- An objectwise factorization exists for every map between discrete diagrams. -/
public theorem exists_factorization_discrete (J : Type*)
    (hfac : ∀ ⦃U V : C⦄ (g : U ⟶ V),
      ∃ (Z : C) (q : U ⟶ Z) (p : Z ⟶ V), E₂ q ∧ E₁ p ∧ q ≫ p = g)
    {F G : Discrete J ⥤ C} (η : F ⟶ G) :
    ∃ (H : Discrete J ⥤ C) (q : F ⟶ H) (p : H ⟶ G),
      E₂.functorCategory (Discrete J) q ∧ E₁.functorCategory (Discrete J) p ∧ q ≫ p = η := by
  choose H q p hq hp w using fun j ↦ hfac (η.app j)
  exact ⟨Discrete.functor (H ∘ Discrete.mk), Discrete.natTrans q, Discrete.natTrans p,
    hq, hp, NatTrans.ext (funext w)⟩

end CategoryTheory.MorphismProperty
