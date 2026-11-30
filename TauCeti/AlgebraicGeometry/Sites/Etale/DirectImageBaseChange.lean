/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

import Mathlib.CategoryTheory.Adjunction.Mates
import TauCeti.CategoryTheory.Adjunction.Unique

/-!
# The base-change map for direct image on the small étale site

For a commutative square of schemes, the two composites of inverse images agree.
Taking the mate with respect to the two direct-image adjunctions gives the
natural base-change map on sheaves.

For a Cartesian square whose base change arrow is étale, inverse image along the étale arrows is
restriction along postcomposition, and the base-change map is that restriction applied to the
site-level comparison `smallEtaleBaseChangeCompMapIso`
(`smallEtalePushforwardBaseChangeMap_eq_of_isPullback`). In particular it is an isomorphism
(`isIso_smallEtalePushforwardBaseChangeMap_of_isPullback`).

For successive base changes, `smallEtalePushforwardBaseChangeMap_paste` identifies the comparison
for the composite with the whiskered comparisons for the two squares. Consequently
`isIso_smallEtalePushforwardBaseChangeMap_iff_of_coversTop` tests whether the comparison is an
isomorphism after pulling back along an étale cover of its target. This is the reduction to
affine opens in integral base change.

See [Stacks Project, Section 7.45](https://stacks.math.columbia.edu/tag/06UM) and
[Stacks Project, Lemma 59.55.4](https://stacks.math.columbia.edu/tag/0EYP).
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

/-- The second mate of the direct-image base-change map is the pushforward of sheaves along the
site-level comparison `smallEtaleBaseChangeCommSq h` between the two iterated base changes. -/
theorem mateEquiv_smallEtalePushforwardBaseChangeMap_eq_commSq (h : f' ≫ g = g' ≫ f) :
    letI := Functor.isContinuous_comp f.smallEtaleBaseChange g'.smallEtaleBaseChange
      (smallEtaleTopology Y) (smallEtaleTopology X) (smallEtaleTopology X')
    letI := Functor.isContinuous_comp g.smallEtaleBaseChange f'.smallEtaleBaseChange
      (smallEtaleTopology Y) (smallEtaleTopology Y') (smallEtaleTopology X')
    mateEquiv (g'.smallEtaleAdjunction A) (g.smallEtaleAdjunction A)
        (f.smallEtalePushforwardBaseChangeMap g f' g' A h) =
      (Functor.sheafPushforwardContinuousComp f.smallEtaleBaseChange g'.smallEtaleBaseChange A
          (smallEtaleTopology Y) (smallEtaleTopology X) (smallEtaleTopology X')).hom ≫
        Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCommSq h).hom A
          (smallEtaleTopology Y) (smallEtaleTopology X') ≫
        (Functor.sheafPushforwardContinuousComp g.smallEtaleBaseChange f'.smallEtaleBaseChange A
          (smallEtaleTopology Y) (smallEtaleTopology Y') (smallEtaleTopology X')).inv := by
  have := Functor.isContinuous_comp f.smallEtaleBaseChange g'.smallEtaleBaseChange
    (smallEtaleTopology Y) (smallEtaleTopology X) (smallEtaleTopology X')
  have := Functor.isContinuous_comp g.smallEtaleBaseChange f'.smallEtaleBaseChange
    (smallEtaleTopology Y) (smallEtaleTopology Y') (smallEtaleTopology X')
  -- Both sides are the pushforward of the three factors of `smallEtaleBaseChangeCommSq h`.
  have hCongr : (smallEtaleBaseChangeCongr h.symm).inv = (smallEtaleBaseChangeCongr h).hom := by
    rw [smallEtaleBaseChangeCongr_symm, Iso.symm_inv]
  rw [mateEquiv_smallEtalePushforwardBaseChangeMap, smallEtaleBaseChangeCommSq_def, Iso.trans_hom,
    Iso.trans_hom, Iso.symm_hom, Functor.sheafPushforwardContinuousNatTrans_comp,
    Functor.sheafPushforwardContinuousNatTrans_comp]
  simp only [smallEtalePushforwardComp, smallEtalePushforwardCongr, Iso.symm_inv, Iso.symm_hom,
    Functor.sheafPushforwardContinuousComp', Iso.trans_hom, Iso.trans_inv,
    Functor.sheafPushforwardContinuousIso_hom, Functor.sheafPushforwardContinuousIso_inv,
    hCongr, Category.assoc]

open Limits

section Etale

variable {X' X Y' Y : Scheme.{u}} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {j : Y' ⟶ Y} {p : X ⟶ Y}

/-- For a Cartesian square `f' ≫ j = g' ≫ p` with `j` and `g'` étale, inverse image along `j`
and `g'` is restriction along postcomposition (`smallEtalePullbackIsoMapPushforward`). Under these
identifications the base-change map is restriction along the site-level comparison
`smallEtaleBaseChangeCompMapIso sq`. -/
theorem smallEtalePushforwardBaseChangeMap_eq_of_isPullback (sq : IsPullback f' g' j p)
    [Etale j] [Etale g'] (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint] :
    letI := Functor.isContinuous_comp f'.smallEtaleBaseChange g'.smallEtaleMap
      (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)
    letI := Functor.isContinuous_comp j.smallEtaleMap p.smallEtaleBaseChange
      (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
    p.smallEtalePushforwardBaseChangeMap j f' g' A sq.w =
      TwoSquare.whiskerRight
        (TwoSquare.whiskerLeft
          ((Functor.sheafPushforwardContinuousComp j.smallEtaleMap p.smallEtaleBaseChange A
              (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)).hom ≫
            Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCompMapIso sq).hom A
              (smallEtaleTopology Y') (smallEtaleTopology X) ≫
            (Functor.sheafPushforwardContinuousComp f'.smallEtaleBaseChange g'.smallEtaleMap A
              (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)).inv)
          (g'.smallEtalePullbackIsoMapPushforward A).inv)
        (j.smallEtalePullbackIsoMapPushforward A).hom := by
  have := Functor.isContinuous_comp f'.smallEtaleBaseChange g'.smallEtaleMap
    (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)
  have := Functor.isContinuous_comp j.smallEtaleMap p.smallEtaleBaseChange
    (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
  have := Functor.isContinuous_comp j.smallEtaleBaseChange f'.smallEtaleBaseChange
    (smallEtaleTopology Y) (smallEtaleTopology Y') (smallEtaleTopology X')
  have := Functor.isContinuous_comp p.smallEtaleBaseChange g'.smallEtaleBaseChange
    (smallEtaleTopology Y) (smallEtaleTopology X) (smallEtaleTopology X')
  let α : p.smallEtalePushforward A ⋙ j.smallEtaleMap.sheafPushforwardContinuous A
        (smallEtaleTopology Y') (smallEtaleTopology Y) ⟶
      g'.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X')
        (smallEtaleTopology X) ⋙ f'.smallEtalePushforward A :=
    Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCompMapIso sq).hom A
      (smallEtaleTopology Y') (smallEtaleTopology X)
  -- The two composition isomorphisms of sheaf pushforwards are identities.
  have hα : (Functor.sheafPushforwardContinuousComp j.smallEtaleMap p.smallEtaleBaseChange A
        (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)).hom ≫
      Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCompMapIso sq).hom A
        (smallEtaleTopology Y') (smallEtaleTopology X) ≫
      (Functor.sheafPushforwardContinuousComp f'.smallEtaleBaseChange g'.smallEtaleMap A
        (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)).inv = α :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [hα]
  let β : g'.smallEtalePushforward A ⋙ p.smallEtalePushforward A ⟶
      f'.smallEtalePushforward A ⋙ j.smallEtalePushforward A :=
    Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCommSq sq.w).hom A
      (smallEtaleTopology Y) (smallEtaleTopology X')
  have hβ : (Functor.sheafPushforwardContinuousComp p.smallEtaleBaseChange g'.smallEtaleBaseChange A
        (smallEtaleTopology Y) (smallEtaleTopology X) (smallEtaleTopology X')).hom ≫
      Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCommSq sq.w).hom A
        (smallEtaleTopology Y) (smallEtaleTopology X') ≫
      (Functor.sheafPushforwardContinuousComp j.smallEtaleBaseChange f'.smallEtaleBaseChange A
        (smallEtaleTopology Y) (smallEtaleTopology Y') (smallEtaleTopology X')).inv = β :=
    (Category.id_comp _).trans (Category.comp_id _)
  apply (mateEquiv (g'.smallEtaleAdjunction A) (j.smallEtaleAdjunction A)).injective
  rw [mateEquiv_smallEtalePushforwardBaseChangeMap_eq_commSq, hβ]
  -- Pass from the site-level mate to the sheaf-level mate, then replace the étale inverse
  -- images by restriction using uniqueness of left adjoints.
  dsimp only [β]
  rw [← mateEquiv_smallEtaleBaseChangeCompMapIso_hom sq,
    ← Adjunction.mateEquiv_sheafPushforwardContinuousNatTrans]
  simpa only [smallEtalePullbackIsoMapPushforward,
    Adjunction.sheafPullbackIso_eq_leftAdjointUniq] using
    (Adjunction.mateEquiv_leftAdjointUniq (g'.smallEtaleAdjunction A)
      (g'.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
        (smallEtaleTopology X') (smallEtaleTopology X))
      (j.smallEtaleAdjunction A)
      (j.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
        (smallEtaleTopology Y') (smallEtaleTopology Y)) α).symm

/-- For an étale base change `j` of any morphism of schemes `p`, the canonical small étale
direct-image base-change map of a Cartesian square is an isomorphism. The direct images along `p`
and along its base change `f'` must admit left adjoints for sheaves valued in `A`, so that the
inverse images defining the map exist.

This supplies the restriction-to-affine-opens step in the proof of integral base change; see
[Stacks Project, Lemma 59.55.4](https://stacks.math.columbia.edu/tag/0EYP). -/
theorem isIso_smallEtalePushforwardBaseChangeMap_of_isPullback (sq : IsPullback f' g' j p) [Etale j]
    (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint] :
    haveI : Etale g' := MorphismProperty.of_isPullback sq ‹_›
    IsIso (p.smallEtalePushforwardBaseChangeMap j f' g' A sq.w) := by
  have : Etale g' := MorphismProperty.of_isPullback sq ‹_›
  have := Functor.isContinuous_comp f'.smallEtaleBaseChange g'.smallEtaleMap
    (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)
  have := Functor.isContinuous_comp j.smallEtaleMap p.smallEtaleBaseChange
    (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
  rw [smallEtalePushforwardBaseChangeMap_eq_of_isPullback sq A]
  have : IsIso (Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCompMapIso sq).hom
      A (smallEtaleTopology Y') (smallEtaleTopology X)) :=
    (Functor.sheafPushforwardContinuousIso (smallEtaleBaseChangeCompMapIso sq).symm A
      (smallEtaleTopology Y') (smallEtaleTopology X)).isIso_hom
  dsimp only [TwoSquare.whiskerLeft, TwoSquare.whiskerRight]
  infer_instance

end Etale

section Pasting

variable {X X' X'' Y Y' Y'' : Scheme.{u}}
variable (f : X ⟶ Y) (f' : X' ⟶ Y') (f'' : X'' ⟶ Y'')
variable (g : Y' ⟶ Y) (j : Y'' ⟶ Y') (g' : X' ⟶ X) (j' : X'' ⟶ X')
variable (A : Type*) [Category* A]
variable [(f.smallEtalePushforward A).IsRightAdjoint]
  [(f'.smallEtalePushforward A).IsRightAdjoint]
  [(f''.smallEtalePushforward A).IsRightAdjoint]
  [(g.smallEtalePushforward A).IsRightAdjoint]
  [(j.smallEtalePushforward A).IsRightAdjoint]
  [(g'.smallEtalePushforward A).IsRightAdjoint]
  [(j'.smallEtalePushforward A).IsRightAdjoint]
  [((j ≫ g).smallEtalePushforward A).IsRightAdjoint]
  [((j' ≫ g').smallEtalePushforward A).IsRightAdjoint]

/-- Pasting two commutative base-change squares gives the pasted direct-image comparisons,
with the canonical composition isomorphisms for inverse image at the two outer edges. -/
theorem smallEtalePushforwardBaseChangeMap_paste (w₁ : f' ≫ g = g' ≫ f) (w₂ : f'' ≫ j = j' ≫ f') :
    f.smallEtalePushforwardBaseChangeMap (j ≫ g) f'' (j' ≫ g') A
        (by rw [← Category.assoc, w₂, Category.assoc, w₁, ← Category.assoc]) =
      ((TwoSquare.vComp (f.smallEtalePushforwardBaseChangeMap g f' g' A w₁)
        (f'.smallEtalePushforwardBaseChangeMap j f'' j' A w₂)).whiskerRight
        (j.smallEtalePullbackComp g A).hom).whiskerLeft
        (j'.smallEtalePullbackComp g' A).inv := by
  -- Take the mates in the two outer adjunctions to reduce the pasting to site precomposition.
  apply (mateEquiv ((j' ≫ g').smallEtaleAdjunction A)
    ((j ≫ g).smallEtaleAdjunction A)).injective
  let adjG := (g.smallEtaleAdjunction A).comp (j.smallEtaleAdjunction A)
  let adjG' := (g'.smallEtaleAdjunction A).comp (j'.smallEtaleAdjunction A)
  let adjJG := (j ≫ g).smallEtaleAdjunction A
  let adjJG' := (j' ≫ g').smallEtaleAdjunction A
  have hBottom : conjugateEquiv adjG adjJG (j.smallEtalePullbackComp g A).hom =
      (j.smallEtalePushforwardComp g A).inv :=
    Functor.conjugateEquiv_sheafPullbackComp'_inv
      (smallEtaleBaseChangeComp j g).symm A _ _ _
  have hTopInv : conjugateEquiv adjG' adjJG' (j'.smallEtalePullbackComp g' A).hom =
      (j'.smallEtalePushforwardComp g' A).inv :=
    Functor.conjugateEquiv_sheafPullbackComp'_inv
      (smallEtaleBaseChangeComp j' g').symm A _ _ _
  have hTop : conjugateEquiv adjJG' adjG' (j'.smallEtalePullbackComp g' A).inv =
      (j'.smallEtalePushforwardComp g' A).hom :=
    congrArg Iso.inv (Iso.ext hTopInv :
      conjugateIsoEquiv adjG' adjJG' (j'.smallEtalePullbackComp g' A) =
        (j'.smallEtalePushforwardComp g' A).symm)
  rw [conjugateEquiv_mateEquiv_vcomp adjJG' adjG' adjJG,
    mateEquiv_conjugateEquiv_vcomp adjG' adjG adjJG,
    mateEquiv_hcomp, hBottom, hTop,
    mateEquiv_smallEtalePushforwardBaseChangeMap_eq_commSq,
    mateEquiv_smallEtalePushforwardBaseChangeMap_eq_commSq,
    mateEquiv_smallEtalePushforwardBaseChangeMap_eq_commSq]
  apply NatTrans.ext
  funext F
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let v := V.unop
  have w : f'' ≫ (j ≫ g) = (j' ≫ g') ≫ f := by
    rw [← Category.assoc, w₂, Category.assoc, w₁, ← Category.assoc]
  let top := (j'.smallEtaleBaseChangeComp g').app (f.smallEtaleBaseChange.obj v)
  let first := j'.smallEtaleBaseChange.mapIso ((smallEtaleBaseChangeCommSq w₁.symm).app v)
  let second := (smallEtaleBaseChangeCommSq w₂.symm).app (g.smallEtaleBaseChange.obj v)
  let bottom := f''.smallEtaleBaseChange.mapIso ((j.smallEtaleBaseChangeComp g).symm.app v)
  have hs : top ≪≫ first ≪≫ second ≪≫ bottom =
      (smallEtaleBaseChangeCommSq w.symm).app v := by
    apply Iso.ext
    exact smallEtaleBaseChangeCommSq_paste w₁.symm w₂.symm v
  have hFirst : first.inv =
      j'.smallEtaleBaseChange.map ((smallEtaleBaseChangeCommSq w₁).hom.app v) := by
    dsimp [first]
    rw [← smallEtaleBaseChangeCommSq_symm w₁.symm]
    rfl
  have hSecond : second.inv =
      (smallEtaleBaseChangeCommSq w₂).hom.app (g.smallEtaleBaseChange.obj v) := by
    dsimp [second]
    rw [← smallEtaleBaseChangeCommSq_symm w₂.symm]
    rfl
  have hm := congrArg (fun e ↦ F.obj.map e.inv.op) hs
  simp only [Iso.trans_inv, op_comp, Functor.map_comp, Category.assoc] at hm
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, TwoSquare.hComp_app,
    NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom]
  -- Direct image evaluates a section at the base-changed étale object. The two comparisons
  -- between iterated and composite precomposition with the site functors are identities here.
  conv_lhs =>
    change 𝟙 _ ≫ F.obj.map ((smallEtaleBaseChangeCommSq w).hom.app v).op ≫ 𝟙 _
  conv_rhs =>
    arg 1
    simp only [smallEtalePushforward, Functor.sheafPushforwardContinuous_map_hom_app]
    simp only [smallEtalePushforwardComp, Iso.symm_hom,
      Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
  conv_rhs =>
    arg 2
    arg 1
    arg 1
    -- This component evaluates the first site comparison after pullback along `j'`.
    change 𝟙 _ ≫ F.obj.map
      (j'.smallEtaleBaseChange.map ((smallEtaleBaseChangeCommSq w₁).hom.app v)).op ≫ 𝟙 _
    rw [← hFirst]
  conv_rhs =>
    arg 2
    arg 1
    arg 2
    simp only [smallEtalePushforward, Functor.sheafPushforwardContinuous_map_hom_app]
    -- This component evaluates the second site comparison on the base change of `v`.
    change 𝟙 _ ≫ F.obj.map
      ((smallEtaleBaseChangeCommSq w₂).hom.app (g.smallEtaleBaseChange.obj v)).op ≫ 𝟙 _
    rw [← hSecond]
  conv_rhs =>
    arg 2
    arg 2
    simp only [smallEtalePushforwardComp, Iso.symm_inv,
      Functor.sheafPushforwardContinuousComp'_hom_app_hom_app]
  simp only [Category.id_comp]
  rw [← smallEtaleBaseChangeCommSq_symm w.symm, Iso.symm_hom]
  -- Normalize both sides to the same section objects before canceling the identity factors.
  change F.obj.map (((smallEtaleBaseChangeCommSq w.symm).app v).inv.op) ≫ 𝟙 _ =
    F.obj.map top.inv.op ≫
      ((F.obj.map first.inv.op ≫ 𝟙 _) ≫ F.obj.map second.inv.op ≫ 𝟙 _) ≫
        F.obj.map bottom.inv.op
  simpa only [Category.comp_id, Category.assoc] using hm.symm
/-- If the second square has an invertible base-change map, the map for the pasted square is
invertible exactly when the first base-change map is invertible after the second inverse image. -/
theorem isIso_smallEtalePushforwardBaseChangeMap_paste_iff
    (w₁ : f' ≫ g = g' ≫ f) (w₂ : f'' ≫ j = j' ≫ f')
    [IsIso (f'.smallEtalePushforwardBaseChangeMap j f'' j' A w₂)] :
    IsIso (f.smallEtalePushforwardBaseChangeMap (j ≫ g) f'' (j' ≫ g') A
      (by rw [← Category.assoc, w₂, Category.assoc, w₁, ← Category.assoc])) ↔
    IsIso (Functor.whiskerRight (f.smallEtalePushforwardBaseChangeMap g f' g' A w₁)
      (j.smallEtalePullback A)) := by
  rw [smallEtalePushforwardBaseChangeMap_paste f f' f'' g j g' j' A w₁ w₂]
  unfold TwoSquare.whiskerLeft TwoSquare.whiskerRight TwoSquare.vComp
  simp only [isIso_comp_right_iff, isIso_comp_left_iff]

end Pasting

section Cover

variable {X X' Y Y' : Scheme.{u}}
variable (f : X ⟶ Y) (f' : X' ⟶ Y')
variable (g : Y' ⟶ Y) (g' : X' ⟶ X)
variable (A : Type*) [Category* A]
variable [(f.smallEtalePushforward A).IsRightAdjoint]
  [(f'.smallEtalePushforward A).IsRightAdjoint]
  [(g.smallEtalePushforward A).IsRightAdjoint]
  [(g'.smallEtalePushforward A).IsRightAdjoint]

/-- The canonical small étale direct-image base-change map is an isomorphism if and only if
the base-change maps of the squares obtained by further base change along an étale cover of
the target are isomorphisms. The original square only needs to commute. -/
theorem isIso_smallEtalePushforwardBaseChangeMap_iff_of_coversTop {ι : Type*} (U : ι → Y'.Etale)
    (hU : (smallEtaleTopology Y').CoversTop U)
    (hAdj : ∀ i, ((pullback.fst (U i).hom f').smallEtalePushforward A).IsRightAdjoint)
    (w : f' ≫ g = g' ≫ f) :
    IsIso (f.smallEtalePushforwardBaseChangeMap g f' g' A w) ↔
      ∀ i, letI := hAdj i
           letI := (
             @isRightAdjoint_smallEtalePushforward_comp _ _ _ (U i).hom g A _
               (isRightAdjoint_smallEtalePushforward_of_etale (U i).hom A) ‹_›)
           letI := (
             @isRightAdjoint_smallEtalePushforward_comp _ _ _ (pullback.snd (U i).hom f') g' A _
               (isRightAdjoint_smallEtalePushforward_of_etale _ A) ‹_›)
           IsIso (f.smallEtalePushforwardBaseChangeMap ((U i).hom ≫ g)
             (pullback.fst (U i).hom f') (pullback.snd (U i).hom f' ≫ g') A
             (by rw [← Category.assoc, pullback.condition, Category.assoc, w,
               ← Category.assoc])) := by
  let β := f.smallEtalePushforwardBaseChangeMap g f' g' A w
  have hLocal (i : ι) :
      letI := hAdj i
      letI := (
             @isRightAdjoint_smallEtalePushforward_comp _ _ _ (U i).hom g A _
               (isRightAdjoint_smallEtalePushforward_of_etale (U i).hom A) ‹_›)
      letI := (
             @isRightAdjoint_smallEtalePushforward_comp _ _ _ (pullback.snd (U i).hom f') g' A _
               (isRightAdjoint_smallEtalePushforward_of_etale _ A) ‹_›)
      IsIso (f.smallEtalePushforwardBaseChangeMap ((U i).hom ≫ g)
        (pullback.fst (U i).hom f') (pullback.snd (U i).hom f' ≫ g') A
        (by rw [← Category.assoc, pullback.condition, Category.assoc, w, ← Category.assoc])) ↔
      IsIso (Functor.whiskerRight β ((U i).hom.smallEtalePullback A)) := by
    let := hAdj i
    let := (
             @isRightAdjoint_smallEtalePushforward_comp _ _ _ (U i).hom g A _
               (isRightAdjoint_smallEtalePushforward_of_etale (U i).hom A) ‹_›)
    let := (
             @isRightAdjoint_smallEtalePushforward_comp _ _ _ (pullback.snd (U i).hom f') g' A _
               (isRightAdjoint_smallEtalePushforward_of_etale _ A) ‹_›)
    have := @isIso_smallEtalePushforwardBaseChangeMap_of_isPullback _ _ _ _ _ _ _ _
      (IsPullback.of_hasPullback (U i).hom f') _ A _ ‹_› (hAdj i)
    exact isIso_smallEtalePushforwardBaseChangeMap_paste_iff
      f f' _ g (U i).hom g' _ A w pullback.condition
  simp only [hLocal]
  refine ⟨fun _ i ↦ inferInstance, fun h ↦ ?_⟩
  apply (NatTrans.isIso_iff_isIso_app β).2
  intro F
  let : ∀ i, IsIso (((U i).hom.smallEtalePullback A).map (β.app F)) := fun i ↦
    (NatTrans.isIso_iff_isIso_app _).1 (h i) F
  exact (jointlyReflectIsomorphisms_smallEtalePullback U hU A).isIso (β.app F)

end Cover

end AlgebraicGeometry.Scheme.Hom
