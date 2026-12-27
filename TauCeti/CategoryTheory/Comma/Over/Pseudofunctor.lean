/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# The slice pseudofunctor

With pullbacks, `TauCeti.CategoryTheory.Over.slicePseudofunctor` assigns each base its
slice category and each base morphism the pullback functor. The unit and composition comparisons
are those of `Over.pullbackId` and `Over.pullbackComp`.

## References

* Peter Scholze, *Étale cohomology of diamonds*, §9, Definition 9.1 and Lemma 9.2.
* `CategoryTheory.LocallyDiscrete.mkCatPseudofunctor` and
  `CategoryTheory.Over.pullbackCompIsoOfEq_hom_app_eq` in Tau Ceti.
* `CategoryTheory.Over.pullback`, `CategoryTheory.Over.pullbackId` and
  `CategoryTheory.Over.pullbackComp` in Mathlib.
-/

public section

open CategoryTheory Bicategory Limits
open CategoryTheory.Over

namespace TauCeti.CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- The contravariant pseudofunctor of slice categories on a category with pullbacks. -/
-- Expose the fibre types for the comparison formulas on objects of the slice.
@[expose]
noncomputable def slicePseudofunctor :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max u v} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun X ↦ Cat.of (Over X.unop))
    (fun f ↦ _root_.CategoryTheory.Over.pullback f.unop)
    (fun X ↦ pullbackId (X := X.unop))
    (fun f g fg h ↦ (pullbackCompIsoOfEq (a := g.unop) (b := f.unop) (d := fg.unop)
      (congrArg Quiver.Hom.unop h)).symm)
    (fun _ _ _ _ _ _ hfg hgh hfgh A ↦ by
      have hfgh' := Category.comp_eq_of_comp_eq hfg hgh hfgh
      have h := pullbackCompIsoOfEq_hom_app_eq
        (congrArg Quiver.Hom.unop hgh) (congrArg Quiver.Hom.unop hfg)
        (congrArg Quiver.Hom.unop hfgh') (congrArg Quiver.Hom.unop hfgh) A
      rw [← cancel_epi ((pullbackCompIsoOfEq (congrArg Quiver.Hom.unop hfgh)).hom.app A)]
      simp only [Iso.symm_hom, Iso.hom_inv_id_app_assoc]
      rw [h]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm)
    (fun f A ↦ by
      -- The identity of the opposite category has underlying morphism `𝟙 _`.
      rw [Iso.symm_hom, pullbackCompIsoOfEq_inv_app (Category.comp_id f.unop)]
      rw [← pullbackComp_id_inv_app_comp_eqToHom f.unop A]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, eqToHom_trans, eqToHom_refl])
    (fun f A ↦ by
      -- The identity of the opposite category has underlying morphism `𝟙 _`.
      rw [Iso.symm_hom, pullbackCompIsoOfEq_inv_app (Category.id_comp f.unop), Category.assoc]
      rw [pullbackComp_id_left_hom_app_comp_pullbackId f.unop A, eqToHom_trans, eqToHom_refl])

/-- The fibre at a base is its slice category. -/
@[simp]
lemma slicePseudofunctor_obj (X : LocallyDiscrete Cᵒᵖ) :
    slicePseudofunctor.obj X = Cat.of (Over X.as.unop) := by
  simp only [slicePseudofunctor, LocallyDiscrete.mkCatPseudofunctor_obj]

/-- Restriction along a base morphism is pullback. -/
@[simp]
lemma slicePseudofunctor_map_toFunctor {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    (slicePseudofunctor.map f).toFunctor = _root_.CategoryTheory.Over.pullback f.as.unop := by
  simp only [slicePseudofunctor, LocallyDiscrete.mkCatPseudofunctor_map_toFunctor]
  -- The constructor computes this component definitionally.
  exact Eq.refl _

/-- The forward unit comparison is the corresponding component of `pullbackId`. -/
@[simp]
lemma slicePseudofunctor_mapId_hom_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (A : Over X.as.unop) :
    (slicePseudofunctor.mapId X).hom.toNatTrans.app A =
      pullbackId.hom.app A := by
  simp only [slicePseudofunctor, LocallyDiscrete.mkCatPseudofunctor_mapId_hom_toNatTrans_app]
  -- The constructor computes this component definitionally.
  exact Eq.refl _

/-- The inverse unit comparison is the corresponding component of `pullbackId`. -/
@[simp]
lemma slicePseudofunctor_mapId_inv_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (A : Over X.as.unop) :
    (slicePseudofunctor.mapId X).inv.toNatTrans.app A =
      pullbackId.inv.app A := by
  simp only [slicePseudofunctor, LocallyDiscrete.mkCatPseudofunctor_mapId_inv_toNatTrans_app]
  -- The constructor computes this component definitionally.
  exact Eq.refl _

/-- The forward composition comparison is the corresponding component of `pullbackComp`. -/
@[simp]
lemma slicePseudofunctor_mapComp_hom_toNatTrans_app
    {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : Over X.as.unop) :
    (slicePseudofunctor.mapComp f g).hom.toNatTrans.app A =
      (pullbackComp g.as.unop f.as.unop).hom.app A := by
  simp only [slicePseudofunctor, LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app,
    pullbackCompIsoOfEq_rfl]
  -- The constructor computes this component definitionally.
  exact Eq.refl _

/-- The inverse composition comparison is the corresponding component of `pullbackComp`. -/
@[simp]
lemma slicePseudofunctor_mapComp_inv_toNatTrans_app
    {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : Over X.as.unop) :
    (slicePseudofunctor.mapComp f g).inv.toNatTrans.app A =
      (pullbackComp g.as.unop f.as.unop).inv.app A := by
  simp only [slicePseudofunctor, LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app,
    pullbackCompIsoOfEq_rfl]
  -- The constructor computes this component definitionally.
  exact Eq.refl _

end TauCeti.CategoryTheory.Over
