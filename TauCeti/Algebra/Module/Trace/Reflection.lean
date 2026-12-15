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

Modules receiving only zero maps from a family of projectives form a Serre class.
An epimorphism kills the family trace exactly when its target belongs to this class.
Quotienting by the trace of the family is left adjoint to the inclusion of this class,
with the canonical projection as unit. Since the inclusion preserves epimorphisms,
the trace quotient of a projective module is projective in the full subcategory.
-/

public section

namespace TauCeti.Module

open CategoryTheory CategoryTheory.ObjectProperty

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} (P : ι → ModuleCat.{v} R)
  [∀ j, Projective (P j)]

/-- The functor taking the trace quotient in the right orthogonal of the family. -/
noncomputable def traceQuotientReflector :
    ModuleCat.{v} R ⥤ (ofObj P).rightOrthogonal.FullSubcategory :=
  (ofObj P).rightOrthogonal.lift (traceQuotientFunctor P) (rightOrthogonal_traceQuotient P)

/-- The underlying module of the reflection is the quotient by the family trace. -/
@[simp]
theorem traceQuotientReflector_obj_obj (M : ModuleCat.{v} R) :
    ((traceQuotientReflector P).obj M).obj = traceQuotient P M :=
  ((ofObj P).rightOrthogonal.ι_obj_lift_obj (traceQuotientFunctor P)
    (rightOrthogonal_traceQuotient P) M).trans (traceQuotientFunctor_obj P M)

/-- Under the object comparisons the included morphism is the induced map on quotients. -/
@[simp]
theorem traceQuotientReflector_map_hom {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    ((traceQuotientReflector P).map f).hom =
      eqToHom (traceQuotientReflector_obj_obj P M) ≫ traceQuotientMap P f ≫
        eqToHom (traceQuotientReflector_obj_obj P N).symm := by
  rw [conj_eqToHom_iff_heq']
  exact heq_of_eq (((ofObj P).rightOrthogonal.ι_obj_lift_map (traceQuotientFunctor P)
    (rightOrthogonal_traceQuotient P) f).trans (traceQuotientFunctor_map P f))

private noncomputable def traceQuotientReflectorHomEquiv (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) :
    ((traceQuotientReflector P).obj M ⟶ N) ≃ (M ⟶ (ofObj P).rightOrthogonal.ι.obj N) :=
  ((ofObj P).rightOrthogonal.fullyFaithfulι.homEquiv.trans
    (eqToIso (traceQuotientReflector_obj_obj P M)).homFromEquiv).trans
      (traceQuotientHomEquiv P M N.obj ((rightOrthogonal_ofObj_iff P _).1 N.property)).toEquiv

private theorem traceQuotientReflectorHomEquiv_apply (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) (f : (traceQuotientReflector P).obj M ⟶ N) :
    traceQuotientReflectorHomEquiv P M N f =
      traceQuotientHomEquiv P M N.obj ((rightOrthogonal_ofObj_iff P _).1 N.property)
        (eqToHom (traceQuotientReflector_obj_obj P M).symm ≫ f.hom) := by
  rfl

/-- The trace quotient is left adjoint to the inclusion of the right orthogonal. -/
noncomputable def traceQuotientAdjunction :
    traceQuotientReflector P ⊣ (ofObj P).rightOrthogonal.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := traceQuotientReflectorHomEquiv P
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        rw [Equiv.symm_apply_eq]
        let e := traceQuotientReflectorHomEquiv P M N
        refine (congrArg (f ≫ ·) (e.apply_symm_apply g)).symm.trans ?_
        rw [traceQuotientReflectorHomEquiv_apply, traceQuotientReflectorHomEquiv_apply,
          FullSubcategory.comp_hom, traceQuotientReflector_map_hom]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact (traceQuotientHomEquiv_naturality_left P M N.obj
          ((rightOrthogonal_ofObj_iff P _).1 N.property) f _).symm
      homEquiv_naturality_right := by
        intro M N N' f g
        rw [traceQuotientReflectorHomEquiv_apply, traceQuotientReflectorHomEquiv_apply,
          FullSubcategory.comp_hom, ← Category.assoc]
        exact traceQuotientHomEquiv_naturality_right P M N.obj
          ((rightOrthogonal_ofObj_iff P _).1 N.property)
          ((rightOrthogonal_ofObj_iff P _).1 N'.property) _ g.hom }

/-- The reflection Hom equivalence precomposes the included morphism with the projection.
Simplify before the inclusion rewrites the target of the Hom equivalence. -/
@[simp↓]
theorem traceQuotientAdjunction_homEquiv_apply (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) (f : (traceQuotientReflector P).obj M ⟶ N) :
    (traceQuotientAdjunction P).homEquiv M N f =
      traceQuotientπ P M ≫ eqToHom (traceQuotientReflector_obj_obj P M).symm ≫ f.hom := by
  rw [traceQuotientAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact (traceQuotientReflectorHomEquiv_apply P M N f).trans
    (traceQuotientHomEquiv_apply P M N.obj _ _)

/-- Under the object comparison the reflection unit is the canonical projection. -/
@[simp]
theorem traceQuotientAdjunction_unit_app (M : ModuleCat.{v} R) :
    (traceQuotientAdjunction P).unit.app M =
      traceQuotientπ P M ≫ eqToHom (traceQuotientReflector_obj_obj P M).symm := by
  rw [← Adjunction.homEquiv_id, traceQuotientAdjunction_homEquiv_apply,
    FullSubcategory.id_hom, Category.comp_id]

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
