/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Cover
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Quotients of objects with simple head

An essential epimorphism onto a simple object descends along every nonzero quotient,
and the descended epimorphism remains essential.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.IsEssentialEpi

variable {C : Type*} [Category* C] [Abelian C] {P M S : C}

/-- Any nonzero quotient of an object with simple head has the same simple head,
compatibly with the quotient map. -/
theorem exists_comp_eq_of_epi [Simple S] {π : P ⟶ S} (hπ : IsEssentialEpi π)
    (g : P ⟶ M) [Epi g] (hg : g ≠ 0) :
    ∃ p : M ⟶ S, g ≫ p = π ∧ IsEssentialEpi p := by
  have hz : kernel.ι g ≫ π = 0 := by
    by_contra h
    exact kernel_not_epi_of_ne_zero hg (hπ.epi_of_epi_comp _ (epi_of_ne_zero_to_simple h))
  let p := Abelian.epiDesc g π hz
  have hp : g ≫ p = π := Abelian.comp_epiDesc g π hz
  have := hπ.epi
  refine ⟨p, hp, epi_of_epi_fac hp, ?_⟩
  intro X f hf
  have hfst : Epi (pullback.fst g f) := by
    apply hπ.epi_of_epi_comp
    rw [← hp, pullback.condition_assoc]
    infer_instance
  exact epi_of_epi_fac (pullback.condition (f := g) (g := f)).symm

end TauCeti.IsEssentialEpi
