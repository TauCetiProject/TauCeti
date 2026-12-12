/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Pullback
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Successive base changes of relative Picard functors

The direct and iterated comparisons of relative Picard classes agree after the canonical
identifications of the two families and of the test schemes over the original base.

See S. L. Kleiman, *The Picard scheme*, Exercise 4.4, for the base-change comparison.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S S' S'' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (h : S'' ⟶ S')

/-- On the relative Picard presheaf, direct base change through a composite agrees with the two
successive comparisons. The direct comparison first identifies the families by the canonical
pullback isomorphism and then compares the two test schemes over the original base. -/
theorem relativePicardPresheafBaseChangeIso_hom_app_comp (T : Over S'')
    (c : (relativePicardPresheaf (pullback.fst h (pullback.fst g f))).obj (op T)) :
    (relativePicardPresheaf f).map (((Over.mapComp h g).inv.app T).op)
        ((relativePicardPresheafBaseChangeIso f (h ≫ g)).hom.app (op T)
          ((relativePicardPresheafPullback
            (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
              Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f)))).app
              (op T) c)) =
      (relativePicardPresheafBaseChangeIso f g).hom.app (op ((Over.map h).obj T))
        ((relativePicardPresheafBaseChangeIso (pullback.fst g f) h).hom.app (op T) c) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [relativePicardPresheafPullback_app_mk,
    relativePicardPresheafBaseChangeIso_hom_app_mk, relativePicardPresheaf_map_mk,
    relativePicardPresheafBaseChangeIso_hom_app_mk, relativePicardPresheafBaseChangeIso_hom_app_mk]
  simp only [LineBundleClass.pullback_comp]
  exact congrArg (fun k ↦ QuotientGroup.mk (LineBundleClass.pullback k a))
    (Over.pullback_map_mapComp_inv_app_left_comp f g h T)

/-- The direct and iterated sheaf comparisons agree on the image of a line-bundle class. -/
private theorem relativePicardFppfSheafBaseChangeIso_hom_app_comp_mk
    (T : (Over S'')ᵒᵖ) (a : LineBundleClass (pullback T.unop.hom (pullback.fst h
      (pullback.fst g f)))) :
    (relativePicardFppfSheaf f).obj.map (((Over.mapComp h g).inv.app T.unop).op)
      ((relativePicardFppfSheafBaseChangeIso f (h ≫ g)).hom.hom.app T
        ((relativePicardFppfSheafPullback
          (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
            Over.mk (pullback.fst (h ≫ g) f) ⟶
              Over.mk (pullback.fst h (pullback.fst g f)))).hom.app T
          ((relativePicardToFppfSheaf _).app T (relativePicardAddPresheafMk _ T a)))) =
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app ((Over.map h).op.obj T)
      ((relativePicardFppfSheafBaseChangeIso (pullback.fst g f) h).hom.hom.app T
        ((relativePicardToFppfSheaf _).app T (relativePicardAddPresheafMk _ T a))) := by
  rw [relativePicardFppfSheafPullback_app_mk]
  -- Use the component of the direct comparison with the codomain over the original base.
  have hdirect := relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk f (h ≫ g)
    (T := T) (LineBundleClass.pullback
      (Limits.pullback.map T.unop.hom (pullback.fst (h ≫ g) f) T.unop.hom
        (pullback.fst h (pullback.fst g f)) (𝟙 _) (pullbackRightPullbackFstIso g f h).inv
        (𝟙 _) (by simp) (by simp)) a)
  refine (congrArg
    ((relativePicardFppfSheaf f).obj.map (((Over.mapComp h g).inv.app T.unop).op))
    hdirect).trans ?_
  simp only [relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk]
  rw [← ConcreteCategory.comp_apply, ← (relativePicardToFppfSheaf f).naturality,
    ConcreteCategory.comp_apply, relativePicardAddPresheaf_map_mk]
  apply congrArg ((relativePicardToFppfSheaf f).app _)
  simp only [LineBundleClass.pullback_comp]
  exact congrArg (fun k ↦ relativePicardAddPresheafMk f _ (LineBundleClass.pullback k a))
    (Over.pullback_map_mapComp_inv_app_left_comp f g h T.unop)

/-- The direct and iterated fppf base-change comparisons agree as morphisms of sheaves
after the canonical identifications of the pullback families and the restriction functors. -/
theorem relativePicardFppfSheafBaseChangeIso_hom_comp :
    relativePicardFppfSheafPullback
      (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
        Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f))) ≫
      (relativePicardFppfSheafBaseChangeIso f (h ≫ g)).hom ≫
      (Functor.sheafPushforwardContinuousComp' (Over.mapComp h g).symm AddCommGrpCat
        (Scheme.fppfTopology.over S'') (Scheme.fppfTopology.over S')
        (Scheme.fppfTopology.over S)).inv.app (relativePicardFppfSheaf f) =
    (relativePicardFppfSheafBaseChangeIso (pullback.fst g f) h).hom ≫
      ((Over.map h).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (Scheme.fppfTopology.over S'') (Scheme.fppfTopology.over S')).map
        (relativePicardFppfSheafBaseChangeIso f g).hom := by
  apply (relativePicardFppfSheafHomEquiv (pullback.fst h (pullback.fst g f)) _).injective
  rw [relativePicardFppfSheafHomEquiv_apply, relativePicardFppfSheafHomEquiv_apply]
  ext T c
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective _ T c
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.sheafPushforwardContinuous_map_hom_app,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
  exact relativePicardFppfSheafBaseChangeIso_hom_app_comp_mk f g h T a

/-- The fppf Picard comparisons for a composite and for successive base changes agree on all
sections, after identifying the families and the two test schemes over the original base. -/
theorem relativePicardFppfSheafBaseChangeIso_hom_app_comp (T : Over S'')
    (c : (relativePicardFppfSheaf (pullback.fst h (pullback.fst g f))).obj.obj (op T)) :
    (relativePicardFppfSheaf f).obj.map (((Over.mapComp h g).inv.app T).op)
        ((relativePicardFppfSheafBaseChangeIso f (h ≫ g)).hom.hom.app (op T)
          ((relativePicardFppfSheafPullback
            (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
              Over.mk (pullback.fst (h ≫ g) f) ⟶
                Over.mk (pullback.fst h (pullback.fst g f)))).hom.app (op T) c)) =
      (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op ((Over.map h).obj T))
        ((relativePicardFppfSheafBaseChangeIso (pullback.fst g f) h).hom.hom.app (op T) c) := by
  have hcomp := congrArg (fun k ↦ k.hom.app (op T))
    (relativePicardFppfSheafBaseChangeIso_hom_comp f g h)
  simp only [Over.mk_left, Over.mk_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app] at hcomp
  have happ := ConcreteCategory.congr_hom hcomp c
  simp only [ConcreteCategory.comp_apply] at happ
  simp only [Functor.sheafPushforwardContinuous_map_hom_app,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app] at happ
  exact happ

end

end TauCeti.AlgebraicGeometry
