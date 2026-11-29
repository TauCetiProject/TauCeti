/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

import TauCeti.CategoryTheory.Adjunction.Mates
import TauCeti.CategoryTheory.Sites.Mates

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pseudofunctor

/-!
# The base-change map for direct image on the small étale site

For a commutative square of schemes, the two composites of inverse images agree.
Taking the mate with respect to the two direct-image adjunctions gives the
natural base-change map on sheaves.

See [Stacks Project, Section 7.45](https://stacks.math.columbia.edu/tag/06UM).
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X X' Y Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (A : Type*) [Category* A]
variable [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
variable [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]

/-- The conjugate of the inverse-image square comparison is the corresponding composite
of direct-image comparison maps. -/
theorem conjugateEquiv_smallEtalePullbackSquareIso_hom (h : f' ≫ g = g' ≫ f) :
    conjugateEquiv ((f.smallEtaleAdjunction A).comp (g'.smallEtaleAdjunction A))
        ((g.smallEtaleAdjunction A).comp (f'.smallEtaleAdjunction A))
        (f.smallEtalePullbackSquareIso g f' g' A h).hom =
      (g'.smallEtalePushforwardComp f A).inv ≫
        (smallEtalePushforwardCongr h.symm A).hom ≫ (f'.smallEtalePushforwardComp g A).hom := by
  have := f'.isRightAdjoint_smallEtalePushforward_comp g A
  have := g'.isRightAdjoint_smallEtalePushforward_comp f A
  let adjF := (f' ≫ g).smallEtaleAdjunction A
  let adjG := (g' ≫ f).smallEtaleAdjunction A
  let adjF' := (g.smallEtaleAdjunction A).comp (f'.smallEtaleAdjunction A)
  let adjG' := (f.smallEtaleAdjunction A).comp (g'.smallEtaleAdjunction A)
  have h₁ : conjugateEquiv adjF' adjF (f'.smallEtalePullbackComp g A).hom =
      (f'.smallEtalePushforwardComp g A).inv :=
    Functor.conjugateEquiv_sheafPullbackComp'_inv
      (smallEtaleBaseChangeComp f' g).symm A _ _ _
  have h₂ : conjugateEquiv adjG adjF (smallEtalePullbackCongr h A).hom =
      (smallEtalePushforwardCongr h.symm A).hom := by
    rw [smallEtalePushforwardCongr, smallEtaleBaseChangeCongr_symm]
    exact Functor.conjugateEquiv_sheafPullbackIso_hom (smallEtaleBaseChangeCongr h) A _ _
  have h₃ : conjugateEquiv adjG' adjG (g'.smallEtalePullbackComp f A).hom =
      (g'.smallEtalePushforwardComp f A).inv :=
    Functor.conjugateEquiv_sheafPullbackComp'_inv
      (smallEtaleBaseChangeComp g' f).symm A _ _ _
  have hinv := conjugateEquiv_comm adjF' adjF ((f'.smallEtalePullbackComp g A).inv_hom_id)
  rw [h₁] at hinv
  have h₁' := (Iso.hom_comp_eq_id (f'.smallEtalePushforwardComp g A).symm).mp hinv
  rw [smallEtalePullbackSquareIso_def]
  change conjugateEquiv adjG' adjF'
    ((f'.smallEtalePullbackComp g A).inv ≫ (smallEtalePullbackCongr h A).hom ≫
      (g'.smallEtalePullbackComp f A).hom) = _
  rw [← conjugateEquiv_comp _ adjF _, ← conjugateEquiv_comp _ adjG _, h₁', h₂, h₃, Category.assoc]
  exact congrArg (fun k ↦ (g'.smallEtalePushforwardComp f A).inv ≫
    (smallEtalePushforwardCongr h.symm A).hom ≫ k) (Iso.symm_inv _)

/-- The base-change map from inverse image after direct image to direct image
after inverse image on the small étale sites. -/
def smallEtalePushforwardBaseChangeMap (h : f' ≫ g = g' ≫ f) :
    f.smallEtalePushforward A ⋙ g.smallEtalePullback A ⟶
      g'.smallEtalePullback A ⋙ f'.smallEtalePushforward A :=
  mateEquiv (f.smallEtaleAdjunction A) (f'.smallEtaleAdjunction A)
    (f.smallEtalePullbackSquareIso g f' g' A h).hom

/-- Under the lower adjunction, the base-change map is the pullback square
comparison followed by the inverse image of the upper counit. -/
@[reassoc]
theorem smallEtalePushforwardBaseChangeMap_counit_app (h : f' ≫ g = g' ≫ f)
    (F : Sheaf (smallEtaleTopology X) A) :
    (f'.smallEtalePullback A).map ((f.smallEtalePushforwardBaseChangeMap g f' g' A h).app F) ≫
      (f'.smallEtaleAdjunction A).counit.app ((g'.smallEtalePullback A).obj F) =
        (f.smallEtalePullbackSquareIso g f' g' A h).hom.app
          ((f.smallEtalePushforward A).obj F) ≫
            (g'.smallEtalePullback A).map ((f.smallEtaleAdjunction A).counit.app F) :=
  mateEquiv_counit (f.smallEtaleAdjunction A) (f'.smallEtaleAdjunction A) _ F

/-- Taking the second mate of the direct-image base-change map recovers the
direct-image composition comparison of the square. -/
theorem mateEquiv_smallEtalePushforwardBaseChangeMap (h : f' ≫ g = g' ≫ f) :
    mateEquiv (g'.smallEtaleAdjunction A) (g.smallEtaleAdjunction A)
        (f.smallEtalePushforwardBaseChangeMap g f' g' A h) =
      (g'.smallEtalePushforwardComp f A).inv ≫
        (smallEtalePushforwardCongr h.symm A).hom ≫ (f'.smallEtalePushforwardComp g A).hom := by
  rw [smallEtalePushforwardBaseChangeMap, iterated_mateEquiv_conjugateEquiv]
  exact f.conjugateEquiv_smallEtalePullbackSquareIso_hom g f' g' A h

open Limits

section Etale

variable {Y' Y X : Scheme.{u}} (j : Y' ⟶ Y) [Etale j] (p : X ⟶ Y)

/-- An étale object can be composed with the horizontal arrow before or after
pullback in the chosen pullback square. -/
def smallEtaleBaseChangeCompMapIso :
    (pullback.fst j p).smallEtaleBaseChange ⋙ (pullback.snd j p).smallEtaleMap ≅
      j.smallEtaleMap ⋙ p.smallEtaleBaseChange :=
  NatIso.ofComponents (fun V ↦ MorphismProperty.Over.isoMk
    (pullbackRightPullbackFstIso j p V.hom) (pullbackRightPullbackFstIso_hom_snd j p V.hom))
    (fun {V W} t ↦ by
      apply MorphismProperty.Over.Hom.ext
      change (pullback.map V.hom (pullback.fst j p) W.hom (pullback.fst j p)
          t.left (𝟙 _) (𝟙 _)
          (by simp only [Category.comp_id, MorphismProperty.Over.w t])
          (by simp)) ≫ (pullbackRightPullbackFstIso j p W.hom).hom =
        (pullbackRightPullbackFstIso j p V.hom).hom ≫
          pullback.map (V.hom ≫ j) p (W.hom ≫ j) p t.left (𝟙 _) (𝟙 _)
            (by
              rw [Category.comp_id]
              have h : t.left ≫ W.hom = V.hom := MorphismProperty.Over.w t
              simpa only [Category.assoc] using congrArg (· ≫ j) h.symm)
            (by simp)
      apply pullback.hom_ext <;> simp)

/-- The base-change and postcomposition comparison is the mate of the
comparison between two iterated base changes on the small étale sites. -/
theorem mateEquiv_smallEtaleBaseChangeCompMapIso_hom :
    mateEquiv j.smallEtaleMapBaseChangeAdj (pullback.snd j p).smallEtaleMapBaseChangeAdj
        (smallEtaleBaseChangeCompMapIso j p).hom =
      (smallEtaleBaseChangeCommSq (pullback.condition (f := j) (g := p))).hom := by
  apply NatTrans.ext
  funext V
  apply (((pullback.snd j p).smallEtaleMapBaseChangeAdj.homEquiv _ _).symm).injective
  simp only [Adjunction.homEquiv_counit, mateEquiv_counit]
  apply MorphismProperty.Over.Hom.ext
  let j' := pullback.snd j p
  let W := j.smallEtaleBaseChange.obj V
  let t := j.smallEtaleMapBaseChangeAdj.counit.app V
  let β := (smallEtaleBaseChangeCommSq (pullback.condition (f := j) (g := p))).hom.app V
  have comp_left {T : Scheme.{u}} {U V W : T.Etale} (a : U ⟶ V) (b : V ⟶ W) :
      (a ≫ b).left = a.left ≫ b.left := rfl
  rw [comp_left, comp_left]
  rw [smallEtaleMap_map_left, smallEtaleMapBaseChangeAdj_counit_app_left]
  change (pullbackRightPullbackFstIso j p W.hom).hom ≫ (p.smallEtaleBaseChange.map t).left =
    β.left ≫ pullback.fst (pullback.snd V.hom p) j'
  let e := (pullbackRightPullbackFstIso j p W.hom).hom
  let m := (p.smallEtaleBaseChange.map t).left
  have ht : t.left = pullback.fst V.hom j := j.smallEtaleMapBaseChangeAdj_counit_app_left V
  apply pullback.hom_ext (f := V.hom) (g := p)
  · have h₁ := (Category.assoc e m (pullback.fst V.hom p)).trans
        (congrArg (e ≫ ·) (p.smallEtaleBaseChange_map_left_fst t))
    have h₂ : e ≫ pullback.fst (W.hom ≫ j) p ≫ t.left =
        pullback.fst W.hom (pullback.fst j p) ≫ pullback.fst V.hom j := by
      rw [ht]
      exact pullbackRightPullbackFstIso_hom_fst_assoc j p _ _
    have h₃ := (smallEtaleBaseChangeCommSq_hom_app_left_fst_fst
      (pullback.condition (f := j) (g := p)) V).symm
    exact h₁.trans (h₂.trans (h₃.trans
      (Category.assoc β.left (pullback.fst (pullback.snd V.hom p) j')
        (pullback.fst V.hom p)).symm))
  · have h₁ := (Category.assoc e m (pullback.snd V.hom p)).trans
        (congrArg (e ≫ ·) (p.smallEtaleBaseChange_map_left_snd t))
    have h₂ := pullbackRightPullbackFstIso_hom_snd j p W.hom
    have h₃ := (smallEtaleBaseChangeCommSq_hom_app_left_fst_snd
      (pullback.condition (f := j) (g := p)) V).symm
    exact h₁.trans (h₂.trans (h₃.trans
      (Category.assoc β.left (pullback.fst (pullback.snd V.hom p) j')
        (pullback.snd V.hom p)).symm))

/-- For an étale base change of any scheme morphism, the canonical small étale
direct-image base-change map is an isomorphism. -/
theorem isIso_smallEtalePushforwardBaseChangeMap_of_etale
    (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint]
    [((pullback.fst j p).smallEtalePushforward A).IsRightAdjoint] :
    IsIso (p.smallEtalePushforwardBaseChangeMap j (pullback.fst j p) (pullback.snd j p)
      A pullback.condition) := by
  let f' := pullback.fst j p
  let j' := pullback.snd j p
  have hJ : Etale j' := inferInstanceAs (Etale (pullback.snd j p))
  have hc₁ := Functor.isContinuous_comp f'.smallEtaleBaseChange j'.smallEtaleMap
    (smallEtaleTopology Y') (smallEtaleTopology (pullback j p)) (smallEtaleTopology X)
  have hc₂ := Functor.isContinuous_comp j.smallEtaleMap p.smallEtaleBaseChange
    (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
  have hc₃ := Functor.isContinuous_comp j.smallEtaleBaseChange f'.smallEtaleBaseChange
    (smallEtaleTopology Y) (smallEtaleTopology Y') (smallEtaleTopology (pullback j p))
  have hc₄ := Functor.isContinuous_comp p.smallEtaleBaseChange j'.smallEtaleBaseChange
    (smallEtaleTopology Y) (smallEtaleTopology X) (smallEtaleTopology (pullback j p))
  let e := smallEtaleBaseChangeCompMapIso j p
  let η := Functor.sheafPushforwardContinuousIso e.symm A
    (smallEtaleTopology Y') (smallEtaleTopology X)
  let e₁ := j'.smallEtalePullbackIsoMapPushforward A
  let e₂ := j.smallEtalePullbackIsoMapPushforward A
  let α : p.smallEtalePushforward A ⋙
        j.smallEtaleMap.sheafPushforwardContinuous A
          (smallEtaleTopology Y') (smallEtaleTopology Y) ⟶
      j'.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology (pullback j p))
        (smallEtaleTopology X) ⋙ f'.smallEtalePushforward A :=
    Functor.sheafPushforwardContinuousNatTrans e.hom A
      (smallEtaleTopology Y') (smallEtaleTopology X)
  let comparison := TwoSquare.whiskerRight (TwoSquare.whiskerLeft α e₁.inv) e₂.hom
  have hComparison :
      comparison = p.smallEtalePushforwardBaseChangeMap j f' j' A pullback.condition := by
    apply (mateEquiv (j'.smallEtaleAdjunction A) (j.smallEtaleAdjunction A)).injective
    rw [mateEquiv_smallEtalePushforwardBaseChangeMap]
    let β : j'.smallEtalePushforward A ⋙ p.smallEtalePushforward A ⟶
        f'.smallEtalePushforward A ⋙ j.smallEtalePushforward A :=
      Functor.sheafPushforwardContinuousNatTrans
        (smallEtaleBaseChangeCommSq (pullback.condition (f := j) (g := p))).hom A
        (smallEtaleTopology Y) (smallEtaleTopology (pullback j p))
    refine Eq.trans (b := β) ?_ ?_
    · dsimp only [β]
      rw [← mateEquiv_smallEtaleBaseChangeCompMapIso_hom j p,
        ← Functor.mateEquiv_sheafPushforwardContinuousNatTrans]
      have h := Adjunction.mateEquiv_leftAdjointUniq (j'.smallEtaleAdjunction A)
        (j'.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
          (smallEtaleTopology (pullback j p)) (smallEtaleTopology X))
        (j.smallEtaleAdjunction A)
        (j.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
          (smallEtaleTopology Y') (smallEtaleTopology Y)) α
      simpa only [comparison, e₁, e₂, smallEtalePullbackIsoMapPushforward,
        Adjunction.sheafPullbackIso_eq_leftAdjointUniq] using h
    · have hCongr := congrArg Iso.inv
        (smallEtaleBaseChangeCongr_symm (pullback.condition (f := j) (g := p)))
      apply NatTrans.ext
      funext P
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext V
      simp only [β, smallEtaleBaseChangeCommSq_def, smallEtalePushforwardComp,
        smallEtalePushforwardCongr, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
        NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
        Functor.sheafPushforwardContinuousIso_hom,
        Functor.sheafPushforwardContinuousNatTrans_app_hom,
        Functor.whiskerRight_app, NatTrans.op_app, hCongr]
      have h₁ := Functor.sheafPushforwardContinuousComp'_hom_app_hom_app
        (smallEtaleBaseChangeComp j' p).symm A (smallEtaleTopology Y)
        (smallEtaleTopology X) (smallEtaleTopology (pullback j p)) P V
      have h₃ := Functor.sheafPushforwardContinuousComp'_inv_app_hom_app
        (smallEtaleBaseChangeComp f' j).symm A (smallEtaleTopology Y)
        (smallEtaleTopology Y') (smallEtaleTopology (pullback j p)) P V
      rw [h₁]
      let eFin := Functor.sheafPushforwardContinuousComp'
        (smallEtaleBaseChangeComp f' j).symm A (smallEtaleTopology Y)
        (smallEtaleTopology Y') (smallEtaleTopology (pullback j p))
      let compCongr := Functor.whiskerRight
        (NatTrans.op (smallEtaleBaseChangeCongr (pullback.condition (f := j) (g := p))).hom) P.obj
      have hh := NatTrans.comp_app compCongr (eFin.inv.app P).hom V
      change P.obj.map _ = P.obj.map _ ≫ (compCongr ≫ (eFin.inv.app P).hom).app V
      rw [hh, h₃]
      simp only [compCongr, Functor.whiskerRight_app, NatTrans.op_app, Iso.symm_hom,
        Iso.symm_inv, Functor.map_comp, op_comp, Category.assoc]
      rfl
  rw [← hComparison]
  have hα : IsIso α := by
    have h : η.hom = α := by
      simp only [η, α, Functor.sheafPushforwardContinuousIso_hom, Iso.symm_inv]
    rw [← h]
    exact η.isIso_hom
  dsimp only [comparison, TwoSquare.whiskerLeft, TwoSquare.whiskerRight]
  infer_instance

end Etale

end AlgebraicGeometry.Scheme.Hom
