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

/-- The direct and iterated base changes pull back a line-bundle class along the same map. -/
private theorem lineBundleClass_pullback_baseChange_comp (T : Over S'')
    (a : LineBundleClass (pullback T.hom (pullback.fst h (pullback.fst g f)))) :
    LineBundleClass.pullback ((Over.pullback f).map ((Over.mapComp h g).inv.app T)).left
        (LineBundleClass.pullback (pullbackRightPullbackFstIso (h ≫ g) f T.hom).inv
          (LineBundleClass.pullback
            (Limits.pullback.map T.hom (pullback.fst (h ≫ g) f) T.hom
              (pullback.fst h (pullback.fst g f)) (𝟙 _) (pullbackRightPullbackFstIso g f h).inv
              (𝟙 _) (by simp) (by simp)) a)) =
      LineBundleClass.pullback (pullbackRightPullbackFstIso g f (T.hom ≫ h)).inv
        (LineBundleClass.pullback (pullbackRightPullbackFstIso h (pullback.fst g f) T.hom).inv
          a) := by
  simp only [LineBundleClass.pullback_comp]
  exact congrArg (fun k ↦ LineBundleClass.pullback k a)
    (Over.pullback_map_mapComp_inv_app_left_comp f g h T)

/-- The direct and successive base-change comparisons of relative Picard presheaves coincide
after identifying the pullback families and transporting the restriction along `Over.mapComp`. -/
theorem relativePicardPresheafBaseChangeIso_hom_comp :
    relativePicardPresheafPullback
        (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
          Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f))) ≫
      (relativePicardPresheafBaseChangeIso f (h ≫ g)).hom ≫
      Functor.whiskerRight (NatTrans.op (Over.mapComp h g).inv) (relativePicardPresheaf f) ≫
      (Functor.associator (Over.map h).op (Over.map g).op (relativePicardPresheaf f)).hom =
    (relativePicardPresheafBaseChangeIso (pullback.fst g f) h).hom ≫
      Functor.whiskerLeft (Over.map h).op (relativePicardPresheafBaseChangeIso f g).hom := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro c
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatTrans.op_app, Functor.associator_hom_app, ConcreteCategory.comp_apply]
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [relativePicardPresheafPullback_app_mk,
    relativePicardPresheafBaseChangeIso_hom_app_mk, relativePicardPresheaf_map_mk,
    relativePicardPresheafBaseChangeIso_hom_app_mk, relativePicardPresheafBaseChangeIso_hom_app_mk,
    Over.pullbackLeftMap_def]
  exact congrArg QuotientGroup.mk (lineBundleClass_pullback_baseChange_comp f g h T.unop a)

/-- On each test scheme, the direct and successive comparisons give the same Picard class. -/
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
  have hc := NatTrans.congr_app (relativePicardPresheafBaseChangeIso_hom_comp f g h) (op T)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatTrans.op_app, Functor.associator_hom_app, Functor.comp_obj, Functor.op_obj, unop_op] at hc
  erw [Category.comp_id] at hc
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hc c

/-- Relative Picard pullback along a direct base change followed by the canonical family
comparison agrees with relative Picard pullback along the two successive base changes. -/
theorem relativePicardPresheafPullback_tower_app
    {S S' S'' X : Scheme.{u}} {G : Over S} {f : X ⟶ S}
    (g : S' ⟶ S) (v : Over.mk f ⟶ G) (h : S'' ⟶ S') (R : Over S'')
    (x : (relativePicardPresheaf (pullback.fst h (pullback.fst g G.hom))).obj (op R)) :
    (relativePicardPresheaf f).map ((Over.mapComp h g).inv.app R).op
      ((relativePicardPresheafBaseChangeIso f (h ≫ g)).hom.app (op R)
        ((relativePicardPresheafPullback
          ((Over.pullbackLeftCompIso g h (Over.mk f)).inv ≫
            Over.pullbackLeftHom h (Over.pullbackLeftHom g v))).app (op R) x)) =
      (relativePicardPresheafBaseChangeIso f g).hom.app (op ((Over.map h).obj R))
        ((relativePicardPresheafBaseChangeIso (pullback.fst g f) h).hom.app (op R)
          ((relativePicardPresheafPullback (Over.pullbackLeftHom h (Over.pullbackLeftHom g v))).app
            (op R) x)) := by
  rw [relativePicardPresheafPullback_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  have e : (Over.pullbackLeftCompIso g h (Over.mk f)).inv =
      (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
        Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f))) := by
    apply Over.OverMorphism.ext
    simp only [Over.pullbackLeftCompIso_inv_left, Over.mk_hom, Over.homMk_left]
  rw [e]
  exact relativePicardPresheafBaseChangeIso_hom_app_comp f g h R _

/-- The direct and successive comparisons of the additive relative Picard presheaves agree
after the same identifications as the multiplicative comparisons. -/
theorem relativePicardAddPresheafBaseChangeIso_hom_comp :
    relativePicardAddPresheafPullback
        (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
          Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f))) ≫
      (relativePicardAddPresheafBaseChangeIso f (h ≫ g)).hom ≫
      Functor.whiskerRight (NatTrans.op (Over.mapComp h g).inv) (relativePicardAddPresheaf f) ≫
      (Functor.associator (Over.map h).op (Over.map g).op (relativePicardAddPresheaf f)).hom =
    (relativePicardAddPresheafBaseChangeIso (pullback.fst g f) h).hom ≫
      Functor.whiskerLeft (Over.map h).op (relativePicardAddPresheafBaseChangeIso f g).hom := by
  apply NatTrans.ext
  funext T
  have hcomp := NatTrans.congr_app (relativePicardPresheafBaseChangeIso_hom_comp f g h) T
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.comp_obj] at hcomp
  erw [Category.comp_id] at hcomp
  have hadd := congrArg (fun k ↦ (eqToHom (relativePicardAddPresheaf_eq _)).app T ≫
    CommGrpCat.toAddCommGrp.map k ≫ (eqToHom (relativePicardAddPresheaf_eq f).symm).app _) hcomp
  have hmap := (eqToHom (relativePicardAddPresheaf_eq f).symm).naturality
    ((NatTrans.op (Over.mapComp h g).inv).app T)
  simp only [Functor.comp_map, eqToHom_app, Functor.comp_obj] at hmap
  simp only [relativePicardAddPresheafBaseChangeIso_hom_def, relativePicardAddPresheafPullback_def,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.comp_obj, Over.mk_hom, Category.assoc, Category.id_comp,
    eqToHom_app, eqToHom_trans_assoc, eqToHom_refl]
  erw [Category.comp_id, ← hmap]
  simpa only [Functor.map_comp, Category.assoc, eqToHom_app] using hadd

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
  simp only [relativePicardFppfSheafHomEquiv_apply]
  apply NatTrans.ext
  funext T
  let φ : Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f)) :=
    Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp)
  have hpull := NatTrans.congr_app (relativePicardToFppfSheaf_comp_pullback φ) T
  have hdirect := NatTrans.congr_app (relativePicardToFppfSheaf_comp_baseChangeIso_hom f (h ≫ g)) T
  have hfirst := NatTrans.congr_app
    (relativePicardToFppfSheaf_comp_baseChangeIso_hom (pullback.fst g f) h) T
  have hsecond := NatTrans.congr_app (relativePicardToFppfSheaf_comp_baseChangeIso_hom f g)
    ((Over.map h).op.obj T)
  have hadd := NatTrans.congr_app (relativePicardAddPresheafBaseChangeIso_hom_comp f g h) T
  have hmap := (relativePicardToFppfSheaf f).naturality (((Over.mapComp h g).inv.app T.unop).op)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Over.mk_hom, Functor.op_obj]
    at hpull hdirect hfirst hsecond
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.op_app,
    Functor.associator_hom_app, Functor.comp_obj, Functor.op_obj, Category.comp_id] at hadd
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Functor.sheafPushforwardContinuous_map_hom_app,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app, Over.mk_hom, Iso.symm_hom]
  erw [reassoc_of% hpull, reassoc_of% hdirect, reassoc_of% hfirst]
  erw [Category.assoc ((relativePicardAddPresheafBaseChangeIso f (h ≫ g)).hom.app T), ← hmap,
    Category.assoc ((relativePicardAddPresheafBaseChangeIso (pullback.fst g f) h).hom.app T),
    hsecond]
  have hunit := congrArg (fun k ↦ k ≫ (relativePicardToFppfSheaf f).app _) hadd
  simp only [Category.assoc] at hunit
  exact hunit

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
