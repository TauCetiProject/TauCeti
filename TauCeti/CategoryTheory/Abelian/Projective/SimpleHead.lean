/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Cover.Basic
public import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# Endomorphisms of a simple head

In an abelian category every morphism to a simple object kills the kernel of an essential
epimorphism with the same source. Indeed, a superfluous subobject lies in every maximal
subobject. Thus an essential epimorphism `π : P ⟶ S` onto a simple object induces a ring
homomorphism `End P →+* End S`.

An endomorphism of `P` acts trivially on the head exactly when its composite with `π` vanishes.
The action is surjective if every endomorphism of `S` lifts through `π`. When `P` is projective,
such lifts exist and the kernel consists precisely of the nonunits.
-/

public section

open CategoryTheory Limits

namespace TauCeti.IsEssentialEpi

variable {C : Type*} [Category* C] [Abelian C] {P S : C} [Simple S] {π : P ⟶ S}

/-- The action of endomorphisms on a simple head. -/
noncomputable def simpleHeadEndHom (hπ : IsEssentialEpi π) : End P →+* End S :=
  letI := hπ.epi
  { toFun f := End.of (Abelian.epiDesc π (f.asHom ≫ π) (hπ.kernel_ι_comp_eq_zero_of_simple _))
    map_zero' := End.ext ((cancel_epi π).1 (by simp))
    map_one' := End.ext ((cancel_epi π).1 (by simp))
    map_add' f g :=
      End.ext ((cancel_epi π).1 (by simp [Preadditive.comp_add, Preadditive.add_comp]))
    map_mul' f g := End.ext ((cancel_epi π).1 (by simp)) }

/-- Projection to the simple head intertwines the two actions. -/
@[reassoc (attr := simp)]
theorem comp_simpleHeadEndHom (hπ : IsEssentialEpi π) (f : End P) :
    π ≫ (hπ.simpleHeadEndHom f).asHom = f.asHom ≫ π := by
  have := hπ.epi
  exact Abelian.comp_epiDesc π _ _

/-- The action on the simple head is surjective if every endomorphism of the head lifts. -/
theorem simpleHeadEndHom_surjective_of_lift (hπ : IsEssentialEpi π)
    (hlift : ∀ g : End S, ∃ f : End P, f.asHom ≫ π = π ≫ g.asHom) :
    Function.Surjective hπ.simpleHeadEndHom := by
  have := hπ.epi
  intro g
  obtain ⟨f, hf⟩ := hlift g
  exact ⟨f, End.ext ((cancel_epi π).1 ((hπ.comp_simpleHeadEndHom f).trans hf))⟩

/-- Every endomorphism of the simple head lifts to its projective cover. -/
theorem simpleHeadEndHom_surjective [Projective P] (hπ : IsEssentialEpi π) :
    Function.Surjective hπ.simpleHeadEndHom := by
  have := hπ.epi
  refine hπ.simpleHeadEndHom_surjective_of_lift fun g ↦ ?_
  obtain ⟨f, hf⟩ := Projective.factors (π ≫ g.asHom) π
  exact ⟨End.of f, hf⟩

/-- An endomorphism acts trivially on the simple head exactly when its composite with the
projection vanishes. -/
theorem simpleHeadEndHom_eq_zero_iff_comp_eq_zero (hπ : IsEssentialEpi π) (f : End P) :
    hπ.simpleHeadEndHom f = 0 ↔ f.asHom ≫ π = 0 := by
  have := hπ.epi
  rw [End.ext_iff, End.zero_asHom, ← comp_eq_zero_iff_of_epi π, hπ.comp_simpleHeadEndHom]

/-- The kernel of the action of a projective cover on its simple head consists of the nonunits. -/
theorem simpleHeadEndHom_eq_zero_iff [Projective P] (hπ : IsEssentialEpi π) (f : End P) :
    hπ.simpleHeadEndHom f = 0 ↔ ¬ IsUnit f := by
  rw [hπ.simpleHeadEndHom_eq_zero_iff_comp_eq_zero, isUnit_iff_isIso,
    hπ.isIso_iff_comp_ne_zero, not_ne_iff]

end TauCeti.IsEssentialEpi
