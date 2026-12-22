/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Orthogonal
public import TauCeti.CategoryTheory.Abelian.SerreClass.Orthogonal
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Reflection by the trace quotient of a projective family

We construct the reflector onto the right orthogonal of a family of projective modules
by quotienting each module by the trace of the family. The reflector is left adjoint to
the inclusion, with the quotient projection as unit. Since the inclusion preserves
epimorphisms, the trace quotient of a projective module is projective in the right orthogonal.
-/

public section

namespace TauCeti.Module

open CategoryTheory CategoryTheory.ObjectProperty

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} (P : ι → ModuleCat.{v} R)
  [∀ j, Projective (P j)]

-- The endpoints of the underlying morphisms must reduce to the trace quotients in the
-- public equations for the reflector and the adjunction unit.
/-- The functor taking the trace quotient in the right orthogonal of the family. -/
@[expose, implicit_reducible]
noncomputable def traceQuotientReflector :
    ModuleCat.{v} R ⥤ (ofObj P).rightOrthogonal.FullSubcategory :=
  (ofObj P).rightOrthogonal.lift (traceQuotientFunctor P) (rightOrthogonal_traceQuotient P)

/-- The underlying module of the reflection is the quotient by the family trace. -/
@[simp]
theorem traceQuotientReflector_obj_obj (M : ModuleCat.{v} R) :
    ((traceQuotientReflector P).obj M).obj = traceQuotient P M := by
  simp [traceQuotientReflector]

/-- The underlying morphism of the reflection is the induced map on trace quotients. -/
@[simp]
theorem traceQuotientReflector_map_hom {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    ((traceQuotientReflector P).map f).hom = traceQuotientMap P f := by
  simp [traceQuotientReflector]

private noncomputable def traceQuotientReflectorHomEquiv (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) :
    ((traceQuotientReflector P).obj M ⟶ N) ≃ (M ⟶ (ofObj P).rightOrthogonal.ι.obj N) :=
  (ofObj P).rightOrthogonal.fullyFaithfulι.homEquiv.trans
    (traceQuotientHomEquiv P M N.obj ((rightOrthogonal_ofObj_iff P _).1 N.property)).toEquiv

private theorem traceQuotientReflectorHomEquiv_apply (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) (f : (traceQuotientReflector P).obj M ⟶ N) :
    traceQuotientReflectorHomEquiv P M N f =
      traceQuotientHomEquiv P M N.obj ((rightOrthogonal_ofObj_iff P _).1 N.property) f.hom := by
  -- The composite takes the underlying map and then applies the quotient equivalence.
  rfl

/-- The trace quotient is left adjoint to the inclusion of the right orthogonal. -/
noncomputable def traceQuotientAdjunction :
    traceQuotientReflector P ⊣ (ofObj P).rightOrthogonal.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := traceQuotientReflectorHomEquiv P
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        rw [Equiv.symm_apply_eq]
        have h := (traceQuotientReflectorHomEquiv P M N).apply_symm_apply g
        refine (congrArg (f ≫ ·) h).symm.trans ?_
        simp only [traceQuotientReflectorHomEquiv_apply, FullSubcategory.comp_hom,
          traceQuotientReflector_map_hom]
        exact (traceQuotientHomEquiv_naturality_left P M N.obj
          ((rightOrthogonal_ofObj_iff P _).1 N.property) f _).symm
      homEquiv_naturality_right := by
        intro M N N' f g
        simp only [traceQuotientReflectorHomEquiv_apply, FullSubcategory.comp_hom,
          ObjectProperty.ι_map]
        exact traceQuotientHomEquiv_naturality_right P M N.obj
          ((rightOrthogonal_ofObj_iff P _).1 N.property)
          ((rightOrthogonal_ofObj_iff P _).1 N'.property) _ g.hom }

-- Apply this equation before simplifying the inclusion in the target of the equivalence.
/-- The reflection Hom equivalence precomposes the underlying morphism with the projection. -/
@[simp↓]
theorem traceQuotientAdjunction_homEquiv_apply (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) (f : (traceQuotientReflector P).obj M ⟶ N) :
    (traceQuotientAdjunction P).homEquiv M N f = traceQuotientπ P M ≫ f.hom := by
  rw [traceQuotientAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact (traceQuotientReflectorHomEquiv_apply P M N f).trans
    (traceQuotientHomEquiv_apply P M N.obj _ _)

/-- The unit of the reflection is the canonical quotient projection. -/
@[simp]
theorem traceQuotientAdjunction_unit_app (M : ModuleCat.{v} R) :
    (traceQuotientAdjunction P).unit.app M = traceQuotientπ P M := by
  rw [← Adjunction.homEquiv_id, traceQuotientAdjunction_homEquiv_apply,
    FullSubcategory.id_hom]
  exact Category.comp_id _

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
