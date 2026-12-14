/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Projective.Cover
import TauCeti.CategoryTheory.Abelian.Projective.Cover
import TauCeti.CategoryTheory.Abelian.Subobject.Coatom

/-!
# Endomorphisms of a simple head

In an abelian category every morphism to a simple object kills the kernel of an essential
epimorphism with the same source. Indeed, a superfluous subobject lies in every maximal
subobject. Thus an essential epimorphism `π : P ⟶ S` onto a simple object induces a ring
homomorphism `End P →+* End S`.

When `P` is projective, this homomorphism is surjective, and its kernel consists precisely
of the nonunits.
-/

public section

open CategoryTheory Limits

namespace TauCeti.IsEssentialEpi

variable {C : Type*} [Category* C] [Abelian C] {P M S : C} [Simple S]

/-- Every morphism to a simple object annihilates the kernel of an essential epimorphism. -/
@[reassoc]
theorem kernel_ι_comp_eq_zero_of_simple {π : P ⟶ M} (hπ : IsEssentialEpi π) (g : P ⟶ S) :
    kernel.ι π ≫ g = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  have := hπ.epi
  have := epi_of_ne_zero_to_simple hg
  have hker := (isEssentialEpi_iff_isSuperfluous_kernelSubobject π).1 hπ
  exact (kernelSubobject_factors_iff g _).1 (Subobject.factors_of_le _
    (hker.le_coatom (isCoatom_kernelSubobject g)) (Subobject.mk_factors_self _))

variable {π : P ⟶ S}

/-- The action of endomorphisms on a simple head. -/
noncomputable def simpleHeadEnd (hπ : IsEssentialEpi π) : End P →+* End S :=
  letI := hπ.epi
  { toFun f := End.of (Abelian.epiDesc π (f.asHom ≫ π) (hπ.kernel_ι_comp_eq_zero_of_simple _))
    map_zero' := End.ext ((cancel_epi π).1 (by simp))
    map_one' := End.ext ((cancel_epi π).1 (by simp))
    map_add' f g :=
      End.ext ((cancel_epi π).1 (by simp [Preadditive.comp_add, Preadditive.add_comp]))
    map_mul' f g := End.ext ((cancel_epi π).1 (by simp)) }

/-- Projection to the simple head intertwines the two actions. -/
@[reassoc (attr := simp)]
theorem comp_simpleHeadEnd (hπ : IsEssentialEpi π) (f : End P) :
    π ≫ (hπ.simpleHeadEnd f).asHom = f.asHom ≫ π := by
  have := hπ.epi
  exact Abelian.comp_epiDesc π _ _

/-- Every endomorphism of the simple head lifts to its projective cover. -/
theorem simpleHeadEnd_surjective [Projective P] (hπ : IsEssentialEpi π) :
    Function.Surjective hπ.simpleHeadEnd := by
  have := hπ.epi
  intro g
  obtain ⟨f, hf⟩ := Projective.factors (π ≫ g.asHom) π
  refine ⟨End.of f, End.ext ((cancel_epi π).1 ?_)⟩
  rw [hπ.comp_simpleHeadEnd]
  exact hf

/-- The kernel of the action of a projective cover on its simple head consists of the nonunits. -/
theorem simpleHeadEnd_eq_zero_iff [Projective P] (hπ : IsEssentialEpi π) (f : End P) :
    hπ.simpleHeadEnd f = 0 ↔ ¬ IsUnit f := by
  have := hπ.epi
  calc
    hπ.simpleHeadEnd f = 0 ↔ π ≫ (hπ.simpleHeadEnd f).asHom = 0 := by
      rw [End.ext_iff, End.zero_asHom, comp_eq_zero_iff_of_epi]
    _ ↔ f.asHom ≫ π = 0 := by rw [hπ.comp_simpleHeadEnd]
    _ ↔ ¬ IsUnit f := by rw [isUnit_iff_isIso, hπ.isIso_iff_comp_ne_zero, not_ne_iff]

end TauCeti.IsEssentialEpi
