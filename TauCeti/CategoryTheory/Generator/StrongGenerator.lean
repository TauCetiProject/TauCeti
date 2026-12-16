/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.StrongGenerator

/-!
# Strong generators are detecting

A strong generator `P` of a category detects isomorphisms
(`CategoryTheory.ObjectProperty.IsStrongGenerator.isDetecting`): a morphism `f : X ⟶ Y` is an
isomorphism as soon as every morphism to `Y` from an object satisfying `P` factors uniquely
through `f`. Uniqueness of the factorizations makes `f` a monomorphism, because `P` is
separating, and a monomorphism through which every such morphism factors is an isomorphism, by
definition of a strong generator.

In an accessible category the presentable objects of a given rank form a strong generator, so
this is how a comparison morphism between colimits there is shown to be an isomorphism by testing
it against presentable objects.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {P : ObjectProperty C}

/-- A strong generator detects isomorphisms. -/
lemma IsStrongGenerator.isDetecting (hP : P.IsStrongGenerator) : P.IsDetecting := by
  intro X Y f hf
  have : Mono f := ⟨fun g₁ g₂ h ↦ hP.isSeparating _ _ fun G hG a ↦
    (hf G hG (a ≫ g₁ ≫ f)).unique (Category.assoc _ _ _) (by rw [Category.assoc, h])⟩
  exact hP.isIso_of_mono f fun G hG h ↦ (hf G hG h).exists

end CategoryTheory.ObjectProperty
