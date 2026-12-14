/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Quotient
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.OrthogonalClosed
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Reflection by the trace quotient of a projective family

Modules receiving only zero maps from a family of projectives form a Serre class.
Quotienting by the trace of the family is left adjoint to the inclusion of this class,
with the canonical projection as unit. Since the inclusion preserves epimorphisms,
the trace quotient of a projective module is projective in the full subcategory.
-/

public section

open CategoryTheory

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C] {ι : Type*}

/-- To test right orthogonality to a family it suffices to test maps from its members. -/
theorem rightOrthogonal_ofObj_iff [HasZeroMorphisms C] (P : ι → C) (M : C) :
    (ofObj P).rightOrthogonal M ↔ ∀ j (f : P j ⟶ M), f = 0 := by
  refine ⟨fun h j f ↦ h f ⟨j⟩, ?_⟩
  rintro h _ f ⟨j⟩
  exact h j f

/-- The right orthogonal of a family of projective objects is a Serre class. -/
instance [Abelian C] (P : ι → C) [∀ j, Projective (P j)] :
    (ofObj P).rightOrthogonal.IsSerreClass where
  prop_of_epi e _ h := by
    refine (rightOrthogonal_ofObj_iff P _).2 fun j f ↦ ?_
    obtain ⟨g, hg⟩ := Projective.factors f e
    rw [← hg, h g ⟨j⟩, zero_comp]

end CategoryTheory.ObjectProperty

namespace TauCeti.Module

open CategoryTheory.ObjectProperty

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} (P : ι → ModuleCat.{v} R)
  [∀ j, Module.Projective R (P j)]

/-- The trace quotient by a projective family belongs to its right orthogonal. -/
theorem rightOrthogonal_traceQuotient (M : ModuleCat.{v} R) :
    (ofObj P).rightOrthogonal (traceQuotient P M) :=
  (rightOrthogonal_ofObj_iff P _).2 fun j ↦ hom_traceQuotient_eq_zero P M j

/-- The functor taking the trace quotient in the right orthogonal of the family. -/
@[expose, implicit_reducible]
noncomputable def traceQuotientReflector :
    ModuleCat.{v} R ⥤ (ofObj P).rightOrthogonal.FullSubcategory :=
  (ofObj P).rightOrthogonal.lift (traceQuotientFunctor P) (rightOrthogonal_traceQuotient P)

/-- The trace quotient is left adjoint to the inclusion of the right orthogonal. -/
noncomputable def traceQuotientAdjunction :
    traceQuotientReflector P ⊣ (ofObj P).rightOrthogonal.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv M N := (ofObj P).rightOrthogonal.fullyFaithfulι.homEquiv.trans
        (traceQuotientHomEquiv P M N.obj ((rightOrthogonal_ofObj_iff P _).1 N.property)).toEquiv
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        rw [Equiv.symm_apply_eq]
        have hN := (rightOrthogonal_ofObj_iff P _).1 N.property
        change f ≫ g = traceQuotientHomEquiv P M' N.obj hN
          (traceQuotientMap P f ≫ (traceQuotientHomEquiv P M N.obj hN).symm g)
        rw [traceQuotientHomEquiv_naturality_left, AddEquiv.apply_symm_apply]
      homEquiv_naturality_right := by
        intro M N N' f g
        exact traceQuotientHomEquiv_naturality_right P M N.obj
          ((rightOrthogonal_ofObj_iff P _).1 N.property)
          ((rightOrthogonal_ofObj_iff P _).1 N'.property) f.hom g.hom }

/-- The reflection unit is the canonical projection onto the trace quotient. -/
@[simp]
theorem traceQuotientAdjunction_unit_app (M : ModuleCat.{v} R) :
    (traceQuotientAdjunction P).unit.app M = traceQuotientπ P M := by
  change traceQuotientHomEquiv P M (traceQuotient P M)
    ((rightOrthogonal_ofObj_iff P _).1 (rightOrthogonal_traceQuotient P M)) (𝟙 _) = _
  rw [traceQuotientHomEquiv_apply, Category.comp_id]

/-- The right orthogonal of a projective family is reflective in the module category. -/
noncomputable instance instReflectiveRightOrthogonalOfObj :
    Reflective (ofObj P).rightOrthogonal.ι where
  L := traceQuotientReflector P
  adj := traceQuotientAdjunction P

/-- A projective module has projective trace quotient in the right orthogonal. -/
instance : (traceQuotientReflector P).PreservesProjectiveObjects := by
  have := (ofObj P).rightOrthogonal.preservesEpimorphisms_ι_of_isNormalMonoCategory
  exact Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (traceQuotientAdjunction P)

end TauCeti.Module
