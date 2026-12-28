/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import TauCeti.CategoryTheory.Endomorphism.Power.Basic

/-!
# Powers of endomorphisms and multiplicative morphism properties

A property containing identities and closed under composition holds for every power
of an endomorphism with that property. For an endomorphism, membership in the class of
identities is equivalent to equality with the identity.
-/

public section

open CategoryTheory

/-- Multiplicative morphism properties are stable under powers of endomorphisms. -/
lemma CategoryTheory.MorphismProperty.pow_asHom_mem {C : Type*} [Category* C] {X : C}
    (P : MorphismProperty C) [P.IsMultiplicative] (f : End X) (h : P f.asHom) (n : ℕ) :
    P (f ^ n).asHom := by
  induction n with
  | zero =>
    rw [End.pow_zero_asHom]
    exact P.id_mem X
  | succ n ih =>
    rw [End.pow_succ_asHom]
    exact P.comp_mem _ _ h ih

namespace CategoryTheory.MorphismProperty

/-- An endomorphism belongs to the class of identities exactly when it is the identity. -/
@[simp]
lemma identities_iff_eq_id {C : Type*} [Category* C] {X : C} {f : X ⟶ X} :
    identities C f ↔ f = 𝟙 X := by
  refine ⟨fun hf ↦ ?_, by rintro rfl; exact (identities C).id_mem X⟩
  have key {Y : C} (g : X ⟶ Y) (hg : identities C g) : ∃ h : X = Y, g = eqToHom h := by
    obtain ⟨_⟩ := hg
    exact ⟨rfl, rfl⟩
  obtain ⟨h, hh⟩ := key f hf
  simpa using hh

end CategoryTheory.MorphismProperty
