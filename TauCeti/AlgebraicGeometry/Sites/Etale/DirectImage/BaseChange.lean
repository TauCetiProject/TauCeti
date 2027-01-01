/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

import Mathlib.CategoryTheory.Adjunction.Mates
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.CategoryTheory.Adjunction.Unique

/-!
# The base-change map for direct image on the small étale site

For a commutative square of schemes, the two composites of inverse images agree.
Taking the mate with respect to the two direct-image adjunctions gives the
natural base-change map on sheaves.

For a Cartesian square whose base change arrow is étale, inverse image along the étale arrows is
restriction along postcomposition, and the base-change map is that restriction applied to the
site-level comparison `smallEtaleBaseChangeCompMapIso`
(`smallEtalePushforwardBaseChangeMap_eq_of_isPullback`). The same identifications give an
isomorphism between the two composites without any adjointness hypotheses
(`smallEtalePushforwardCompPullbackIsoOfIsPullback`), whose forward map is the base-change map
whenever the latter is defined (`smallEtalePushforwardCompPullbackIsoOfIsPullback_hom_eq`). In
particular the base-change map is an isomorphism
(`isIso_smallEtalePushforwardBaseChangeMap_of_isPullback`).

If the images of `p` and of the étale morphism `j` are disjoint, the fibre product is empty. Sheaves
on the small étale site of the empty scheme are zero (`isZero_sheaf_smallEtaleTopology_of_isEmpty`),
so `j^* p_* = 0` (`isZero_smallEtalePullback_smallEtalePushforward_obj`).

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

/-- The ordinary base-change map is the mate of the inverse-image square comparison. -/
theorem smallEtalePushforwardBaseChangeMap_def (h : f' ≫ g = g' ≫ f) :
    f.smallEtalePushforwardBaseChangeMap g f' g' A h =
      mateEquiv (f.smallEtaleAdjunction A) (f'.smallEtaleAdjunction A)
        (f.smallEtalePullbackSquareIso g f' g' A h).hom := (rfl)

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

/-- On sections over `V : Y.Etale`, the second mate of the direct-image base-change map is
restriction along the site-level comparison `smallEtaleBaseChangeCommSq h`. -/
theorem mateEquiv_smallEtalePushforwardBaseChangeMap_app_hom_app (h : f' ≫ g = g' ≫ f)
    (F : Sheaf (smallEtaleTopology X') A) (V : Y.Etale) :
    ((mateEquiv (g'.smallEtaleAdjunction A) (g.smallEtaleAdjunction A)
        (f.smallEtalePushforwardBaseChangeMap g f' g' A h)).app F).hom.app (Opposite.op V) =
      F.obj.map ((smallEtaleBaseChangeCommSq h).hom.app V).op := by
  rw [mateEquiv_smallEtalePushforwardBaseChangeMap_eq_commSq]
  -- The two composition isomorphisms of sheaf pushforwards are identities.
  exact (Category.id_comp _).trans (Category.comp_id _)

open Limits

section Etale

variable {X' X Y' Y : Scheme.{u}} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {j : Y' ⟶ Y} {p : X ⟶ Y}

/-- For a Cartesian square `f' ≫ j = g' ≫ p` with `j` and `g'` étale, inverse image after direct
image is direct image after inverse image: inverse image along `j` and `g'` is restriction along
postcomposition (`smallEtalePullbackIsoMapPushforward`), and the two restrictions agree by the
site-level comparison `smallEtaleBaseChangeCompMapIso sq`. Unlike
`smallEtalePushforwardBaseChangeMap`, this requires no left adjoints of the direct images. -/
def smallEtalePushforwardCompPullbackIsoOfIsPullback (sq : IsPullback f' g' j p) [Etale j]
    [Etale g'] (A : Type*) [Category* A] :
    p.smallEtalePushforward A ⋙ j.smallEtalePullback A ≅
      g'.smallEtalePullback A ⋙ f'.smallEtalePushforward A :=
  have := Functor.isContinuous_comp f'.smallEtaleBaseChange g'.smallEtaleMap
    (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)
  have := Functor.isContinuous_comp j.smallEtaleMap p.smallEtaleBaseChange
    (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
  Functor.isoWhiskerLeft _ (j.smallEtalePullbackIsoMapPushforward A) ≪≫
    (Functor.sheafPushforwardContinuousIso (smallEtaleBaseChangeCompMapIso sq) A
      (smallEtaleTopology Y') (smallEtaleTopology X)).symm ≪≫
    Functor.isoWhiskerRight (g'.smallEtalePullbackIsoMapPushforward A).symm
      (f'.smallEtalePushforward A)

/-- The forward map of `smallEtalePushforwardCompPullbackIsoOfIsPullback`: identify inverse image
along `j` with restriction, restrict along the site-level comparison
`smallEtaleBaseChangeCompMapIso sq`, and identify restriction along `g'` with inverse image. -/
theorem smallEtalePushforwardCompPullbackIsoOfIsPullback_hom (sq : IsPullback f' g' j p) [Etale j]
    [Etale g'] (A : Type*) [Category* A] :
    letI := Functor.isContinuous_comp f'.smallEtaleBaseChange g'.smallEtaleMap
      (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)
    letI := Functor.isContinuous_comp j.smallEtaleMap p.smallEtaleBaseChange
      (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
    (smallEtalePushforwardCompPullbackIsoOfIsPullback sq A).hom =
      Functor.whiskerLeft (p.smallEtalePushforward A)
          (j.smallEtalePullbackIsoMapPushforward A).hom ≫
        Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCompMapIso sq).hom A
          (smallEtaleTopology Y') (smallEtaleTopology X) ≫
        Functor.whiskerRight (g'.smallEtalePullbackIsoMapPushforward A).inv
          (f'.smallEtalePushforward A) := by
  unfold smallEtalePushforwardCompPullbackIsoOfIsPullback
  rfl

/-- The inverse map of `smallEtalePushforwardCompPullbackIsoOfIsPullback`, the reverse of the
composite in `smallEtalePushforwardCompPullbackIsoOfIsPullback_hom`. -/
theorem smallEtalePushforwardCompPullbackIsoOfIsPullback_inv (sq : IsPullback f' g' j p) [Etale j]
    [Etale g'] (A : Type*) [Category* A] :
    letI := Functor.isContinuous_comp f'.smallEtaleBaseChange g'.smallEtaleMap
      (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)
    letI := Functor.isContinuous_comp j.smallEtaleMap p.smallEtaleBaseChange
      (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
    (smallEtalePushforwardCompPullbackIsoOfIsPullback sq A).inv =
      Functor.whiskerRight (g'.smallEtalePullbackIsoMapPushforward A).hom
          (f'.smallEtalePushforward A) ≫
        Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCompMapIso sq).inv A
          (smallEtaleTopology Y') (smallEtaleTopology X) ≫
        Functor.whiskerLeft (p.smallEtalePushforward A)
          (j.smallEtalePullbackIsoMapPushforward A).inv := by
  unfold smallEtalePushforwardCompPullbackIsoOfIsPullback
  exact Category.assoc _ _ _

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

/-- When the direct images along `p` and `f'` admit left adjoints, the adjoint-free isomorphism
`smallEtalePushforwardCompPullbackIsoOfIsPullback` is the canonical base-change map
`smallEtalePushforwardBaseChangeMap`. -/
theorem smallEtalePushforwardCompPullbackIsoOfIsPullback_hom_eq (sq : IsPullback f' g' j p)
    [Etale j] [Etale g'] (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint] :
    (smallEtalePushforwardCompPullbackIsoOfIsPullback sq A).hom =
      p.smallEtalePushforwardBaseChangeMap j f' g' A sq.w := by
  have := Functor.isContinuous_comp f'.smallEtaleBaseChange g'.smallEtaleMap
    (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)
  have := Functor.isContinuous_comp j.smallEtaleMap p.smallEtaleBaseChange
    (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
  -- The two composition isomorphisms of sheaf pushforwards are identities.
  have hα : (Functor.sheafPushforwardContinuousComp j.smallEtaleMap p.smallEtaleBaseChange A
        (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)).hom ≫
      Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCompMapIso sq).hom A
        (smallEtaleTopology Y') (smallEtaleTopology X) ≫
      (Functor.sheafPushforwardContinuousComp f'.smallEtaleBaseChange g'.smallEtaleMap A
        (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)).inv =
      Functor.sheafPushforwardContinuousNatTrans (smallEtaleBaseChangeCompMapIso sq).hom A
        (smallEtaleTopology Y') (smallEtaleTopology X) :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [smallEtalePushforwardBaseChangeMap_eq_of_isPullback sq A, hα,
    smallEtalePushforwardCompPullbackIsoOfIsPullback_hom]
  -- `TwoSquare.whiskerLeft` and `TwoSquare.whiskerRight` unfold to this same composite.
  rfl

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
  rw [← smallEtalePushforwardCompPullbackIsoOfIsPullback_hom_eq sq A]
  infer_instance

end Etale

section Vanishing

open Limits

variable {A : Type*} [Category* A] [HasZeroMorphisms A]

/-- A sheaf on the small étale site of the empty scheme is zero. -/
theorem _root_.AlgebraicGeometry.Scheme.isZero_sheaf_smallEtaleTopology_of_isEmpty {S : Scheme.{u}}
    [IsEmpty S] (F : Sheaf (smallEtaleTopology S) A) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2
    ((Sheaf.isTerminalOfEqTop (smallEtaleTopology_eq_top_of_isEmpty S) F).hom_ext _ _)

/-- If the images of `i` and of the étale morphism `j` are disjoint, then `j^* i_* = 0`. -/
theorem isZero_smallEtalePullback_smallEtalePushforward_obj {U X Z : Scheme.{u}} (j : U ⟶ X)
    (i : Z ⟶ X) [Etale j] (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology Z) A) :
    IsZero ((j.smallEtalePullback A).obj ((i.smallEtalePushforward A).obj F)) := by
  let P : Scheme.{u} := pullback j i
  have : IsEmpty P := ⟨fun (x : P) ↦ Set.disjoint_left.mp hij
    ⟨(pullback.snd j i : P ⟶ Z) x, rfl⟩ ⟨(pullback.fst j i : P ⟶ U) x, by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]⟩⟩
  -- by definition, direct image acts on a morphism of sheaves by evaluating it at base changes, and
  -- the components of the zero morphism of sheaves are zero, so both sides agree sectionwise
  have : ((pullback.fst j i).smallEtalePushforward A).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have h : IsZero (((pullback.snd j i).smallEtalePullback A).obj F) :=
    isZero_sheaf_smallEtaleTopology_of_isEmpty (S := P) _
  exact (((pullback.fst j i).smallEtalePushforward A).map_isZero h).of_iso
    ((smallEtalePushforwardCompPullbackIsoOfIsPullback (IsPullback.of_hasPullback j i) A).app F)

end Vanishing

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
        ((CommSq.mk w₂).vert_comp (CommSq.mk w₁)).w =
      ((TwoSquare.vComp (f.smallEtalePushforwardBaseChangeMap g f' g' A w₁)
        (f'.smallEtalePushforwardBaseChangeMap j f'' j' A w₂)).whiskerRight
        (j.smallEtalePullbackComp g A).hom).whiskerLeft
        (j'.smallEtalePullbackComp g' A).inv := by
  -- Take the mates in the two outer adjunctions to reduce the pasting to site precomposition.
  apply (mateEquiv ((j' ≫ g').smallEtaleAdjunction A)
    ((j ≫ g).smallEtaleAdjunction A)).injective
  rw [conjugateEquiv_mateEquiv_vcomp _
      ((g'.smallEtaleAdjunction A).comp (j'.smallEtaleAdjunction A)),
    mateEquiv_conjugateEquiv_vcomp _ ((g.smallEtaleAdjunction A).comp (j.smallEtaleAdjunction A)),
    mateEquiv_hcomp, conjugateEquiv_smallEtalePullbackComp_hom,
    conjugateEquiv_smallEtalePullbackComp_inv]
  ext F : 2
  apply Sheaf.hom_ext
  ext ⟨v⟩ : 2
  simp only [NatTrans.comp_app, TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app,
    TwoSquare.hComp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.sheafPushforwardContinuous_map_hom_app, Category.assoc]
  rw [mateEquiv_smallEtalePushforwardBaseChangeMap_app_hom_app,
    mateEquiv_smallEtalePushforwardBaseChangeMap_app_hom_app,
    mateEquiv_smallEtalePushforwardBaseChangeMap_app_hom_app,
    smallEtalePushforwardComp_hom_app_hom_app, smallEtalePushforwardComp_inv_app_hom_app,
    smallEtaleBaseChangeCommSq_vert_comp_hom_app w₁ w₂ v]
  simp only [op_comp, Functor.map_comp, Category.assoc]
  -- Sections of a direct image are sections at the base-changed étale object.
  rfl

/-- If the second square has an invertible base-change map, the map for the pasted square is
invertible exactly when the first base-change map is invertible after the second inverse image. -/
theorem isIso_smallEtalePushforwardBaseChangeMap_paste_iff
    (w₁ : f' ≫ g = g' ≫ f) (w₂ : f'' ≫ j = j' ≫ f')
    [IsIso (f'.smallEtalePushforwardBaseChangeMap j f'' j' A w₂)] :
    IsIso (f.smallEtalePushforwardBaseChangeMap (j ≫ g) f'' (j' ≫ g') A
      ((CommSq.mk w₂).vert_comp (CommSq.mk w₁)).w) ↔
    IsIso (Functor.whiskerRight (f.smallEtalePushforwardBaseChangeMap g f' g' A w₁)
      (j.smallEtalePullback A)) := by
  rw [smallEtalePushforwardBaseChangeMap_paste f f' f'' g j g' j' A w₁ w₂]
  simp only [NatTrans.isIso_iff_isIso_app, TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app,
    TwoSquare.vComp_app, Functor.whiskerRight_app, isIso_comp_left_iff, isIso_comp_right_iff]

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

-- Direct images along the composites through the cover inherit left adjoints from their factors.
attribute [local instance] isRightAdjoint_smallEtalePushforward_comp

/-- The canonical small étale direct-image base-change map is an isomorphism if and only if
the base-change maps of the squares obtained by further base change along an étale cover of
the target are isomorphisms. The original square only needs to commute. -/
theorem isIso_smallEtalePushforwardBaseChangeMap_iff_of_coversTop {ι : Type*} (U : ι → Y'.Etale)
    (hU : (smallEtaleTopology Y').CoversTop U)
    [∀ i, ((pullback.fst (U i).hom f').smallEtalePushforward A).IsRightAdjoint]
    (w : f' ≫ g = g' ≫ f) :
    IsIso (f.smallEtalePushforwardBaseChangeMap g f' g' A w) ↔
      ∀ i, IsIso (f.smallEtalePushforwardBaseChangeMap ((U i).hom ≫ g)
        (pullback.fst (U i).hom f') (pullback.snd (U i).hom f' ≫ g') A
        ((IsPullback.of_hasPullback (U i).hom f').toCommSq.vert_comp (CommSq.mk w)).w) := by
  have (i : ι) := isIso_smallEtalePushforwardBaseChangeMap_of_isPullback (p := f')
    (IsPullback.of_hasPullback (U i).hom f') A
  refine Iff.trans ?_ (forall_congr' fun i ↦
    (isIso_smallEtalePushforwardBaseChangeMap_paste_iff f f' _ g (U i).hom g' _ A w
      pullback.condition).symm)
  simp only [NatTrans.isIso_iff_isIso_app, Functor.whiskerRight_app,
    (jointlyReflectIsomorphisms_smallEtalePullback U hU A).isIso_iff]
  exact forall_comm

end Cover

end AlgebraicGeometry.Scheme.Hom
