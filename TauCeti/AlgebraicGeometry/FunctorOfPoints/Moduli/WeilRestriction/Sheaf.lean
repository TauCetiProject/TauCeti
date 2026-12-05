/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Moduli.WeilRestriction.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic

import TauCeti.RingTheory.Ideal.Maps

/-!
# Weil restriction preserves Zariski sheaves

For an `A`-algebra `B`, base change `T ↦ B ⊗[A] T` sends a Zariski covering family
`T → T[1/fᵢ]` of `A`-algebras to a family refined by the Zariski covering family
`B ⊗[A] T → (B ⊗[A] T)[1/(1 ⊗ fᵢ)]` of `B`-algebras. So the functor of affine sites
`(CommAlgCat A)ᵒᵖ ⥤ (CommAlgCat B)ᵒᵖ` induced by base change preserves covers; it is a right
adjoint, hence representably flat, so it is continuous. The Weil restriction of a presheaf is
precomposition with this functor, so it sends Zariski sheaves to Zariski sheaves.

No finiteness of `B` over `A` is needed.

## Main declarations

* `TauCeti.FunctorOfPoints.coverPreserving_extendScalars_op`: base change preserves Zariski
  covers.
* `TauCeti.FunctorOfPoints.isSheaf_weilRestriction`: the Weil restriction of a Zariski sheaf is a
  Zariski sheaf.
* `TauCeti.FunctorOfPoints.weilRestrictionSheafFunctor`: Weil restriction as a functor of
  Zariski sheaves.

## References

* [Stacks §97.11, 05Y8](https://stacks.math.columbia.edu/tag/05Y8)
-/

public section

open CategoryTheory Opposite TauCeti.CommAlgCat
open scoped TensorProduct

universe u

namespace TauCeti.FunctorOfPoints

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

variable {A B} in
/-- The base change of a principal localization `T → T[1/f]` is refined by the principal
localization `B ⊗[A] T → (B ⊗[A] T)[1/(1 ⊗ f)]`. -/
private theorem exists_extendScalars_map_principalLocalizationMap_comp_eq (T : CommAlgCat.{u} A)
    (f : T) :
    ∃ v : (CommAlgCat.extendScalars.{u, u, u} A B).obj
        (CommAlgCat.of A (Localization.Away f)) ⟶
        CommAlgCat.of B (Localization.Away ((1 : B) ⊗ₜ[A] f : B ⊗[A] T)),
      (CommAlgCat.extendScalars.{u, u, u} A B).map (CommAlgCat.principalLocalizationMap T f) ≫ v =
        CommAlgCat.principalLocalizationMap ((CommAlgCat.extendScalars.{u, u, u} A B).obj T)
          ((1 : B) ⊗ₜ[A] f) := by
  let adj := CommAlgCat.extendRestrictScalarsAdj.{u, u, u} A B
  let L := CommAlgCat.principalLocalizationMap ((CommAlgCat.extendScalars.{u, u, u} A B).obj T)
    ((1 : B) ⊗ₜ[A] f)
  have hL : IsUnit ((adj.homEquiv _ _ L).hom f) := by
    rw [CommAlgCat.extendRestrictScalarsAdj_homEquiv, CommAlgCat.extendScalarsHomEquiv_apply,
      CommAlgCat.principalLocalizationMap_hom_apply]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine ⟨(adj.homEquiv _ _).symm (CommAlgCat.awayLift f (adj.homEquiv _ _ L) hL), ?_⟩
  rw [← adj.homEquiv_naturality_left_symm, CommAlgCat.principalLocalizationMap_awayLift,
    Equiv.symm_apply_apply]

/-- Base change `T ↦ B ⊗[A] T` preserves Zariski covers of affine test objects. -/
theorem coverPreserving_extendScalars_op :
    CoverPreserving (zariskiTopology A) (zariskiTopology B)
      (CommAlgCat.extendScalars.{u, u, u} A B).op where
  cover_preserve {X S} hS := by
    obtain ⟨n, f, hf, hS⟩ := exists_away_of_mem_zariskiTopology (A := X.unop) hS
    refine mem_zariskiTopology_of_away_mem (A := (CommAlgCat.extendScalars A B).obj X.unop)
      (fun i ↦ (1 : B) ⊗ₜ[A] f i)
      (Ideal.span_range_comp_eq_top (Algebra.TensorProduct.includeRight (R := A) (A := B)) hf)
      fun i ↦ ?_
    obtain ⟨v, hv⟩ :=
      exists_extendScalars_map_principalLocalizationMap_comp_eq (B := B) X.unop (f i)
    exact ⟨_, _, v.op, hS i, congrArg Quiver.Hom.op hv.symm⟩

instance : (CommAlgCat.extendScalars.{u, u, u} A B).op.IsRightAdjoint :=
  (CommAlgCat.extendRestrictScalarsAdj.{u, u, u} A B).op.isRightAdjoint

/-- Base change is continuous for the Zariski topologies: it preserves covers and, being a right
adjoint on affine sites, is representably flat. -/
instance isContinuous_extendScalars_op :
    (CommAlgCat.extendScalars.{u, u, u} A B).op.IsContinuous (zariskiTopology A)
      (zariskiTopology B) :=
  Functor.isContinuous_iff_coverPreserving.2 (coverPreserving_extendScalars_op A B)

variable {A B} in
/-- The Weil restriction of a Zariski sheaf is a Zariski sheaf. -/
theorem isSheaf_weilRestriction {F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSheaf (zariskiTopology B) F) :
    Presieve.IsSheaf (zariskiTopology A) (weilRestriction A B F) := by
  exact (CommAlgCat.extendScalars.{u, u, u} A B).op.op_comp_isSheaf_of_isSheaf_type _ hF

/-- Weil restriction as a functor from Zariski sheaves on `(CommAlgCat B)ᵒᵖ` to Zariski sheaves
on `(CommAlgCat A)ᵒᵖ`. Its body is exposed, like that of `weilRestrictionFunctor`, so that its
values and morphisms are, definitionally, Weil restrictions of presheaves and of their
morphisms. -/
@[expose] noncomputable def weilRestrictionSheafFunctor :
    Sheaf (zariskiTopology B) (Type u) ⥤ Sheaf (zariskiTopology A) (Type u) :=
  (CommAlgCat.extendScalars.{u, u, u} A B).op.sheafPushforwardContinuous (Type u)
    (zariskiTopology A) (zariskiTopology B)

/-- The underlying presheaf of the Weil restriction of a Zariski sheaf is the Weil restriction
of its underlying presheaf. -/
@[simp]
lemma weilRestrictionSheafFunctor_obj_obj (F : Sheaf (zariskiTopology B) (Type u)) :
    ((weilRestrictionSheafFunctor A B).obj F).obj = weilRestriction A B F.obj :=
  (rfl)

/-- The Weil restriction of a morphism of Zariski sheaves is the Weil restriction of the
underlying morphism of presheaves. -/
@[simp]
lemma weilRestrictionSheafFunctor_map_hom {F G : Sheaf (zariskiTopology B) (Type u)} (α : F ⟶ G) :
    ((weilRestrictionSheafFunctor A B).map α).hom = (weilRestrictionFunctor A B).map α.hom :=
  (rfl)

end TauCeti.FunctorOfPoints
