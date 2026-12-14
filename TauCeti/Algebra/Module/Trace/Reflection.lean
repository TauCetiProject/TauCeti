/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Quotient
public import TauCeti.CategoryTheory.Abelian.Orthogonal
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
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

section Kernel

variable {M N : ModuleCat.{v} R}

/-- An epimorphism kills the trace of a projective family exactly when its target belongs to the
family's right orthogonal. -/
theorem traceFamily_le_ker_iff_rightOrthogonal (g : M ⟶ N) [Epi g] :
    traceFamily R (fun j ↦ ↥(P j)) M ≤ LinearMap.ker g.hom ↔ (ofObj P).rightOrthogonal N := by
  rw [traceFamily_le_ker_iff_comp_eq_zero, rightOrthogonal_ofObj_iff]
  refine ⟨fun h j f ↦ ?_, fun h j f ↦ h j (f ≫ g)⟩
  obtain ⟨a, rfl⟩ := Projective.factors f g
  exact h j a

/-- A morphism kills the trace of a projective family exactly when its range belongs to the
family's right orthogonal. -/
theorem traceFamily_le_ker_iff_rightOrthogonal_range (g : M ⟶ N) :
    traceFamily R (fun j ↦ ↥(P j)) M ≤ LinearMap.ker g.hom ↔
      (ofObj P).rightOrthogonal (ModuleCat.of R (LinearMap.range g.hom)) := by
  let q : M ⟶ ModuleCat.of R (LinearMap.range g.hom) := ModuleCat.ofHom g.hom.rangeRestrict
  have : Epi q := (ModuleCat.epi_iff_surjective q).2 g.hom.surjective_rangeRestrict
  simpa only [q, ModuleCat.hom_ofHom, LinearMap.ker_rangeRestrict] using
    traceFamily_le_ker_iff_rightOrthogonal P q

end Kernel

/-- The trace quotient by a projective family belongs to its right orthogonal. -/
@[simp]
theorem rightOrthogonal_traceQuotient (M : ModuleCat.{v} R) :
    (ofObj P).rightOrthogonal (traceQuotient P M) :=
  (traceFamily_le_ker_iff_rightOrthogonal P (traceQuotientπ P M)).1 (by rw [ker_traceQuotientπ])

/-- The functor taking the trace quotient in the right orthogonal of the family. -/
@[expose, implicit_reducible]
noncomputable def traceQuotientReflector :
    ModuleCat.{v} R ⥤ (ofObj P).rightOrthogonal.FullSubcategory :=
  (ofObj P).rightOrthogonal.lift (traceQuotientFunctor P) (rightOrthogonal_traceQuotient P)

/-- Composing the trace quotient reflector with the inclusion recovers the ambient functor. -/
noncomputable def traceQuotientReflectorCompιIso :
    traceQuotientReflector P ⋙ (ofObj P).rightOrthogonal.ι ≅ traceQuotientFunctor P :=
  (ofObj P).rightOrthogonal.liftCompιIso (traceQuotientFunctor P) (rightOrthogonal_traceQuotient P)

/-- The forward comparison component is the identity of the trace quotient. -/
@[simp]
theorem traceQuotientReflectorCompιIso_hom_app (M : ModuleCat.{v} R) :
    (traceQuotientReflectorCompιIso P).hom.app M = 𝟙 (traceQuotient P M) := (rfl)

/-- The inverse comparison component is the identity of the trace quotient. -/
@[simp]
theorem traceQuotientReflectorCompιIso_inv_app (M : ModuleCat.{v} R) :
    (traceQuotientReflectorCompιIso P).inv.app M = 𝟙 (traceQuotient P M) := (rfl)

private noncomputable def traceQuotientReflectorHomEquiv (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) :
    ((traceQuotientReflector P).obj M ⟶ N) ≃ (M ⟶ (ofObj P).rightOrthogonal.ι.obj N) :=
  (ofObj P).rightOrthogonal.fullyFaithfulι.homEquiv.trans
    (traceQuotientHomEquiv P M N.obj ((rightOrthogonal_ofObj_iff P _).1 N.property)).toEquiv

private theorem traceQuotientReflectorHomEquiv_apply (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) (f : (traceQuotientReflector P).obj M ⟶ N) :
    traceQuotientReflectorHomEquiv P M N f = traceQuotientπ P M ≫
      (ofObj P).rightOrthogonal.ι.map f :=
  traceQuotientHomEquiv_apply P M N.obj ((rightOrthogonal_ofObj_iff P _).1 N.property)
    ((ofObj P).rightOrthogonal.ι.map f)

/-- The trace quotient is left adjoint to the inclusion of the right orthogonal. -/
noncomputable def traceQuotientAdjunction :
    traceQuotientReflector P ⊣ (ofObj P).rightOrthogonal.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := traceQuotientReflectorHomEquiv P
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        rw [Equiv.symm_apply_eq]
        let lift := (traceQuotientReflectorHomEquiv P M N).symm g
        calc
          f ≫ g = f ≫ traceQuotientReflectorHomEquiv P M N lift := by
            simp only [lift, Equiv.apply_symm_apply]
          _ = traceQuotientReflectorHomEquiv P M' N ((traceQuotientReflector P).map f ≫ lift) := by
            have hmap : (ofObj P).rightOrthogonal.ι.map ((traceQuotientReflector P).map f) =
                traceQuotientMap P f :=
              ((ofObj P).rightOrthogonal.ι_obj_lift_map (traceQuotientFunctor P)
                (rightOrthogonal_traceQuotient P) f).trans (traceQuotientFunctor_map P f)
            rw [traceQuotientReflectorHomEquiv_apply, traceQuotientReflectorHomEquiv_apply,
              CategoryTheory.Functor.map_comp, hmap, traceQuotientπ_map_assoc]
      homEquiv_naturality_right := by
        intro M N N' f g
        simp only [traceQuotientReflectorHomEquiv_apply, Functor.map_comp, Category.assoc] }

/-- The reflection Hom equivalence precomposes the included morphism with the projection.
Simplify before the inclusion rewrites the target of the Hom equivalence. -/
@[simp↓]
theorem traceQuotientAdjunction_homEquiv_apply (M : ModuleCat.{v} R)
    (N : (ofObj P).rightOrthogonal.FullSubcategory) (f : (traceQuotientReflector P).obj M ⟶ N) :
    (traceQuotientAdjunction P).homEquiv M N f = traceQuotientπ P M ≫
      (ofObj P).rightOrthogonal.ι.map f := by
  rw [traceQuotientAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact traceQuotientReflectorHomEquiv_apply P M N f

/-- The reflection unit is the canonical projection onto the trace quotient. -/
@[simp]
theorem traceQuotientAdjunction_unit_app (M : ModuleCat.{v} R) :
    (traceQuotientAdjunction P).unit.app M = traceQuotientπ P M := by
  rw [← Adjunction.homEquiv_id, traceQuotientAdjunction_homEquiv_apply,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id (traceQuotientπ P M)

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
