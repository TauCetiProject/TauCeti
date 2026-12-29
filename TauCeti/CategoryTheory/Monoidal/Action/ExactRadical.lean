/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import TauCeti.CategoryTheory.Preadditive.Radical.Functor

/-!
# Radical detection for exact actions

A projective actor splits the two legs of an image factorization. The radical cannot contain
a split epimorphism onto a nonzero object. A projective actor epimorphic onto the tensor unit
therefore detects zero arrows by testing radical membership in the projective subcategory.

This is the exactness-to-vanishing implication in Coulembier, Stroiński and Zorman,
*Simple algebras and exact module categories*, Theorem 6.16, arXiv:2501.06629.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

namespace TauCeti.IsExactModule

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalLeftAction C D] [IsExactModule C D]

/-- A projective actor takes values in the full subcategory of projective objects. -/
@[expose]
def projectiveAction (U : C) [Projective U] : D ⥤ (isProjective D).FullSubcategory :=
  (isProjective D).lift (actionLeft D U) (projective_actionObj U)

/-- The underlying object of the lifted action is the acted object. -/
@[simp]
theorem projectiveAction_obj_obj (U : C) [Projective U] (M : D) :
    ((projectiveAction U).obj M).obj = U ⊙ₗ M :=
  rfl

/-- The underlying arrow of the lifted action is the acted arrow. -/
@[simp]
theorem projectiveAction_map_hom (U : C) [Projective U] {M N : D} (f : M ⟶ N) :
    ((projectiveAction U).map f).hom = U ⊴ₗ f :=
  rfl

/-- Additivity of the action passes to its projective corestriction. -/
instance (U : C) [Projective U] [Preadditive D] [(actionLeft D U).Additive] :
    (projectiveAction (D := D) U).Additive where
  map_add := by intros; ext; exact (actionLeft D U).map_add

/-- The projective corestriction preserves zero whenever the action does. -/
instance (U : C) [Projective U] [HasZeroMorphisms D]
    [(actionLeft D U).PreservesZeroMorphisms] : (projectiveAction (D := D) U).PreservesZeroMorphisms where
  map_zero M N := by
    apply ObjectProperty.hom_ext
    rw [projectiveAction_map_hom, ObjectProperty.zero_hom]
    exact (actionLeft D U).map_zero M N

variable [Abelian D] [∀ X : D, (actionRight C X).PreservesEpimorphisms]

/-- An actor epimorphic onto the tensor unit detects zero arrows by radical membership
in the full subcategory of projectives. -/
theorem action_mem_jacobsonRadical_iff_eq_zero_of_epi_unit
    (U : C) [Projective U] [HasLeftDual U] [HasRightDual U] (π : U ⟶ 𝟙_ C) [Epi π]
    {M N : D} (f : M ⟶ N) :
    (projectiveAction U).map f ∈ jacobsonRadical _ _ ↔ f = 0 := by
  let F := projectiveAction (D := D) U
  let P := isProjective D
  constructor
  · intro hf
    let p := F.map (factorThruImage f)
    let i := F.map (image.ι f)
    have hp : IsSplitEpi p := (P.ι.isSplitEpi_iff p).mp
      (isSplitEpi_actionHomRight U (factorThruImage f))
    have hi : IsSplitMono i := (P.ι.isSplitMono_iff i).mp
      (isSplitMono_actionHomRight U (image.ι f))
    have hfac : p ≫ i = F.map f := by
      rw [← F.map_comp, image.fac]
    have hf' : F.map f ∈ jacobsonRadical (F.obj M) (F.obj N) := hf
    have hrad : p ∈ jacobsonRadical _ _ := by
      simpa only [← hfac, Category.assoc, IsSplitMono.id, Category.comp_id] using
        comp_mem_jacobsonRadical_right hf' (retraction i)
    have hzero : p = 0 :=
      (isZero_of_isSplitEpi_of_mem_jacobsonRadical hrad).eq_of_tgt _ _
    have hz : F.map f = 0 := by rw [← hfac, hzero, zero_comp]
    have := faithful_actionLeft_of_epi (D := D) π
    apply (actionLeft D U).zero_of_map_zero f
    change (projectiveAction U).map f = 0 at hz
    exact (projectiveAction_map_hom U f).symm.trans
      ((congrArg (fun g ↦ g.hom) hz).trans (ObjectProperty.zero_hom _ _ _))
  · rintro rfl
    change F.map (0 : M ⟶ N) ∈ jacobsonRadical (F.obj M) (F.obj N)
    rw [F.map_zero]
    exact (jacobsonRadical _ _).zero_mem

/-- With enough projectives, the projective presentation of the tensor unit gives a radical test
for zero arrows in any abelian exact action. -/
theorem _root_.Quiver.Hom.eq_zero_of_forall_projective_action_mem_jacobsonRadical
    [EnoughProjectives C] [LeftRigidCategory C] [RightRigidCategory C] {M N : D} (f : M ⟶ N)
    (h : ∀ (U : C) [Projective U], (projectiveAction U).map f ∈ jacobsonRadical _ _) : f = 0 :=
  (action_mem_jacobsonRadical_iff_eq_zero_of_epi_unit _ (Projective.π (𝟙_ C)) f).mp (h _)

end TauCeti.IsExactModule
