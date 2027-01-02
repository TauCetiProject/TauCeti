/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Point.Comap
public import TauCeti.CategoryTheory.Sites.Pullback

import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Sites.LocalProperties
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
import TauCeti.CategoryTheory.Adjunction.IsZero
import TauCeti.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Sites.CoversTop
import TauCeti.CategoryTheory.Sites.Pullback.OneHypercoverDense

/-!
# Direct and inverse image of sheaves on the small étale site

For a morphism of schemes `f : X ⟶ Y`, base change `f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale`
preserves finite limits and covering sieves, giving direct image `f.smallEtalePushforward A` and
(via the dense affine étale subsite `AffineEtale.Spec Y` when `A` has `u`-small limits/colimits and
weak sheafification) inverse image `f.smallEtalePullback A`:

* **Pseudofunctoriality**: `smallEtalePullbackId`, `smallEtalePullbackComp`,
  `smallEtalePullbackSquareIso`,
  `smallEtalePullbackCongr`, `smallEtalePullbackConstantSheafIso`, and
  `yonedaCompSmallEtalePullbackIso`. The constant-sheaf identifications are compatible with
  `smallEtalePullbackId` and `smallEtalePullbackComp` (`smallEtalePullbackConstantSheafIso_id`,
  `smallEtalePullbackConstantSheafIso_comp`), with `smallEtalePullbackCongr`
  (`smallEtalePullbackCongr_hom_app_constantSheaf`) and with `smallEtalePullbackSquareIso`
  (`smallEtalePullbackSquareIso_hom_app_constantSheaf`,
  `smallEtalePullbackSquareIso_inv_app_constantSheaf`). Under the direct-image adjunctions, the
  conjugate of `smallEtalePullbackSquareIso` is the matching composite of direct-image comparisons
  (`conjugateEquiv_smallEtalePullbackSquareIso_hom`).
* **Étale morphism case**: for étale `j : X ⟶ Y`, `j.smallEtaleMap ⊣ j.smallEtaleBaseChange`
  yields `isRightAdjoint_smallEtalePushforward_of_etale`, `smallEtalePullbackIsoMapPushforward`,
  `preservesLimitsOfShape_smallEtalePullback_of_etale`,
  `preservesZeroMorphisms_smallEtalePullback_of_etale`,
  `smallEtalePullbackCompSectionsIso`, `yonedaCompSmallEtaleMapPushforwardIso`, and
  `AlgebraicGeometry.Scheme.Etale.smallEtalePullbackIsoOver`; restriction to `Over U` is
  therefore a left adjoint (`AlgebraicGeometry.Scheme.Etale.isLeftAdjoint_overPullback`).
  When `j` is moreover a monomorphism (for instance an open immersion), direct image `j_*` is
  fully faithful (`isIso_smallEtaleAdjunction_counit_of_etale_mono`,
  `fullyFaithfulSmallEtalePushforwardOfEtaleMono`,
  `smallEtalePushforwardCompSmallEtalePullbackIso`). When `j` is surjective, `j^*` is faithful
  (`faithful_smallEtalePullback_of_surjective`). Vanishing of a sheaf after restriction to an open
  subscheme `V` kills all morphisms into `j_* F` and kills `j^*` for any `j` landing in `V`
  (`hom_smallEtalePushforward_eq_zero_of_isZero_smallEtalePullback_opens`,
  `isZero_smallEtalePullback_of_isZero_smallEtalePullback_opens`).
* **Geometric stalks and exactness**: `smallEtalePullbackCompSheafFiberIso` identifies stalks at
  `s : Spec Ω ⟶ X` with stalks at `s ≫ f`, and `preservesFiniteLimits_smallEtalePullback` deduces
  left exactness from the conservative family of geometric points. For an étale monomorphism
  `j`, `smallEtaleMapCompFiberIso` identifies the fibre at `s ≫ j` of an étale `X`-scheme regarded
  over `Y` with its fibre at `s`.
* **Lifts of geometric points**: a lift `s` of a geometric point `t` along `f` gives
  `pointSmallEtaleFiberMapOfLift`, sending each lift of `t` to an étale neighbourhood to its
  pullback. It is compatible with `smallEtaleBaseChangeComp` (`pointSmallEtaleFiberMapOfLift_comp`),
  `smallEtaleBaseChangeCongr` (`pointSmallEtaleFiberMapOfLift_congr`) and
  `smallEtaleBaseChangeCommSq` (`pointSmallEtaleFiberMapOfLift_commSq`), as in the proof of
  Stacks Lemma 59.55.3.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé VII, §3–4 and Exposé VIII, §3.
* The Stacks Project, [Tag 0400](https://stacks.math.columbia.edu/tag/0400).
* The Stacks Project, [Tag 0959](https://stacks.math.columbia.edu/tag/0959).
-/

public section

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry.Scheme

namespace Hom

section BaseChange

variable {X Y : Scheme.{u}}

instance preservesFiniteLimits_smallEtaleBaseChange (f : X ⟶ Y) :
    PreservesFiniteLimits f.smallEtaleBaseChange :=
  let P : MorphismProperty Scheme.{u} := @Etale
  have : P.IsStableUnderBaseChange :=
    inferInstanceAs (MorphismProperty.IsStableUnderBaseChange @Etale)
  have : P.HasOfPostcompProperty P :=
    inferInstanceAs (MorphismProperty.HasOfPostcompProperty @Etale @Etale)
  inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback P ⊤ f))

instance representablyFlat_smallEtaleBaseChange (f : X ⟶ Y) :
    RepresentablyFlat f.smallEtaleBaseChange :=
  flat_of_preservesFiniteLimits _

instance final_smallEtaleBaseChange (f : X ⟶ Y) :
    f.smallEtaleBaseChange.Final :=
  final_of_representablyFlat _

/-- Base change of étale schemes along `f : X ⟶ Y` preserves covering sieves of the small étale
topology. -/
lemma coverPreserving_smallEtaleBaseChange (f : X ⟶ Y) :
    CoverPreserving (smallEtaleTopology Y) (smallEtaleTopology X) f.smallEtaleBaseChange where
  cover_preserve {W R} hR := by
    obtain ⟨ι, V, g, rfl⟩ := R.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun z ↦ ?_
    have hz : pullback.fst W.hom f z ∈ ⋃ i, Set.range (g i).left := by
      rw [(ofArrows_mem_smallEtaleTopology_iff g).mp hR]; trivial
    obtain ⟨_, ⟨i, rfl⟩, y, hy⟩ := hz
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [f.smallEtaleBaseChange_map_left_eq_pullback_map (g i)]
    exact (Scheme.Pullback.range_map _ _ _ _ _ _ (𝟙 Y) _ _).symm.subset
      ⟨⟨y, hy⟩, pullback.snd W.hom f z, rfl⟩

/-- Base change of étale schemes along `f : X ⟶ Y` is continuous for the small étale topologies. -/
instance isContinuous_smallEtaleBaseChange (f : X ⟶ Y) :
    f.smallEtaleBaseChange.IsContinuous (smallEtaleTopology Y) (smallEtaleTopology X) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfFlat _ _) f.coverPreserving_smallEtaleBaseChange

end BaseChange

end Hom

namespace Etale

variable {S : Scheme.{u}} (U : S.Etale)

instance isContinuous_hom_smallEtaleBaseChange :
    U.hom.smallEtaleBaseChange.IsContinuous (smallEtaleTopology S) (smallEtaleTopology U.left) :=
  Hom.isContinuous_smallEtaleBaseChange (U.hom : U.left ⟶ S)

instance final_hom_smallEtaleBaseChange :
    U.hom.smallEtaleBaseChange.Final :=
  Hom.final_smallEtaleBaseChange (U.hom : U.left ⟶ S)

end Etale

namespace Hom

section PushforwardPullback

variable {X Y Z : Scheme.{u}}

/-- Direct image `f_*` of sheaves on the small étale site along a morphism of schemes `f : X ⟶ Y`,
defined by precomposing along `f.smallEtaleBaseChange`. -/
noncomputable abbrev smallEtalePushforward (f : X ⟶ Y) (A : Type*) [Category* A] :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Y) A :=
  f.smallEtaleBaseChange.sheafPushforwardContinuous A (smallEtaleTopology Y) (smallEtaleTopology X)

/-- Sections of small étale direct image on an étale neighbourhood are
sections on the base-changed neighbourhood. -/
noncomputable def smallEtalePushforwardCompSectionsIso (f : X ⟶ Y)
    (A : Type*) [Category* A] (V : Y.Etale) :
    f.smallEtalePushforward A ⋙ (sheafSections (smallEtaleTopology Y) A).obj (Opposite.op V) ≅
      (sheafSections (smallEtaleTopology X) A).obj (Opposite.op (f.smallEtaleBaseChange.obj V)) :=
  Functor.isoWhiskerLeft _ (sheafSectionsNatIsoEvaluation (smallEtaleTopology Y) A) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (f.smallEtaleBaseChange.sheafPushforwardContinuousCompSheafToPresheafIso
      A (smallEtaleTopology Y) (smallEtaleTopology X)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (whiskeringLeftCompEvaluation
      f.smallEtaleBaseChange.op (Opposite.op V)) ≪≫
    (sheafSectionsNatIsoEvaluation (smallEtaleTopology X) A).symm

/-- The direct-image section comparison is the identity after evaluating
the direct image as a presheaf on the neighbourhood. -/
@[simp]
theorem smallEtalePushforwardCompSectionsIso_hom_app (f : X ⟶ Y)
    (A : Type*) [Category* A] (V : Y.Etale) (F : Sheaf (smallEtaleTopology X) A) :
    (f.smallEtalePushforwardCompSectionsIso A V).hom.app F =
      𝟙 (F.obj.obj (Opposite.op (f.smallEtaleBaseChange.obj V))) := by
  let W := f.smallEtaleBaseChange.op.obj (Opposite.op V)
  let E := (CategoryTheory.evaluation Y.Etaleᵒᵖ A).obj (Opposite.op V)
  let R := f.smallEtaleBaseChange.sheafPushforwardContinuousCompSheafToPresheafIso
    A (smallEtaleTopology Y) (smallEtaleTopology X)
  have h : (Functor.isoWhiskerRight R E).hom.app F = 𝟙 (F.obj.obj W) := (rfl)
  rw [smallEtalePushforwardCompSectionsIso]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.associator_hom_app, sheafSectionsNatIsoEvaluation_hom_app,
    sheafSectionsNatIsoEvaluation_inv_app, whiskeringLeftCompEvaluation_hom_app]
  -- Section evaluation on the direct image reduces to evaluation on the
  -- base-changed neighbourhood by precomposition. Expose the middle
  -- comparison as the whiskering of R at V before rewriting by its component formula.
  change 𝟙 _ ≫ 𝟙 _ ≫ (Functor.isoWhiskerRight R E).hom.app F ≫
    𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  rw [h]
  -- The functor and section wrappers give definitionally equal endpoints
  -- of different syntactic forms. Put all of them at F evaluated on W
  -- so the identity-composition rules can match.
  change (𝟙 (F.obj.obj W) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
  simp only [Category.id_comp]

/-- The inverse direct-image section comparison is the same identity. -/
@[simp]
theorem smallEtalePushforwardCompSectionsIso_inv_app (f : X ⟶ Y)
    (A : Type*) [Category* A] (V : Y.Etale) (F : Sheaf (smallEtaleTopology X) A) :
    (f.smallEtalePushforwardCompSectionsIso A V).inv.app F =
      𝟙 (F.obj.obj (Opposite.op (f.smallEtaleBaseChange.obj V))) := by
  have h := (f.smallEtalePushforwardCompSectionsIso A V).hom_inv_id_app F
  rw [smallEtalePushforwardCompSectionsIso_hom_app] at h
  exact (Category.id_comp _).symm.trans h

/-- Direct image of small étale sheaves along `𝟙 X` identifies with the identity functor. -/
noncomputable abbrev smallEtalePushforwardId (X : Scheme.{u}) (A : Type*) [Category* A] :
    smallEtalePushforward (𝟙 X) A ≅ 𝟭 (Sheaf (smallEtaleTopology X) A) :=
  Functor.sheafPushforwardContinuousId' (smallEtaleBaseChangeId X) A (smallEtaleTopology X)

/-- Direct image of small étale sheaves along `f ≫ g` identifies with `f_*` followed by `g_*`. -/
noncomputable abbrev smallEtalePushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) (A : Type*) [Category* A] :
    (f ≫ g).smallEtalePushforward A ≅
      f.smallEtalePushforward A ⋙ g.smallEtalePushforward A :=
  (Functor.sheafPushforwardContinuousComp' (smallEtaleBaseChangeComp f g).symm A
    (smallEtaleTopology Z) (smallEtaleTopology Y) (smallEtaleTopology X)).symm

/-- On sections over `V : Z.Etale`, the comparison `smallEtalePushforwardComp` is restriction along
the inverse of the iterated base-change comparison `smallEtaleBaseChangeComp`. -/
theorem smallEtalePushforwardComp_hom_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (A : Type*)
    [Category* A] (F : Sheaf (smallEtaleTopology X) A) (V : Z.Etale) :
    ((f.smallEtalePushforwardComp g A).hom.app F).hom.app (Opposite.op V) =
      F.obj.map ((smallEtaleBaseChangeComp f g).inv.app V).op := by
  -- After unfolding the abbrev and `Iso.symm`, Mathlib's `simps` lemma for
  -- `sheafPushforwardContinuousComp'` produces the right-hand side as a term. The two sides
  -- then differ only in how the endpoints of the morphism are written: on the left as sections
  -- of `(f ≫ g)_* F` and `g_* (f_* F)`, on the right as sections of `F`. These objects agree
  -- by unfolding `smallEtalePushforward` and `Functor.comp_obj`, so `rfl` closes the goal.
  simp only [smallEtalePushforwardComp, Iso.symm_hom,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
  rfl

/-- On sections over `V : Z.Etale`, the inverse of `smallEtalePushforwardComp` is restriction along
the iterated base-change comparison `smallEtaleBaseChangeComp`. -/
theorem smallEtalePushforwardComp_inv_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (A : Type*)
    [Category* A] (F : Sheaf (smallEtaleTopology X) A) (V : Z.Etale) :
    ((f.smallEtalePushforwardComp g A).inv.app F).hom.app (Opposite.op V) =
      F.obj.map ((smallEtaleBaseChangeComp f g).hom.app V).op := by
  -- As in `smallEtalePushforwardComp_hom_app_hom_app`, with the endpoints exchanged.
  simp only [smallEtalePushforwardComp, Iso.symm_inv,
    Functor.sheafPushforwardContinuousComp'_hom_app_hom_app]
  rfl

/-- Equal scheme morphisms induce naturally isomorphic direct image functors on small étale
sheaves. -/
noncomputable abbrev smallEtalePushforwardCongr {f f' : X ⟶ Y} (h : f = f')
    (A : Type*) [Category* A] :
    f.smallEtalePushforward A ≅ f'.smallEtalePushforward A :=
  Functor.sheafPushforwardContinuousIso (smallEtaleBaseChangeCongr h) A
    (smallEtaleTopology Y) (smallEtaleTopology X)

/-- For a category `A` with `u`-small limits and colimits such that `smallEtaleTopology X` admits
weak sheafification in `A`, `f.smallEtalePushforward A` has a left adjoint. -/
instance isRightAdjoint_smallEtalePushforward (f : X ⟶ Y) {A : Type*} [Category* A]
    [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [HasWeakSheafify (smallEtaleTopology X) A] :
    (f.smallEtalePushforward A).IsRightAdjoint :=
  Functor.isRightAdjoint_sheafPushforwardContinuous_of_isOneHypercoverDense.{u}
    (AffineEtale.Spec Y) f.smallEtaleBaseChange A (AffineEtale.topology Y) (smallEtaleTopology Y)
    (smallEtaleTopology X)

/-- When `j : X ⟶ Y` is étale, `j.smallEtalePushforward A` has a left adjoint for any category
`A`. -/
instance isRightAdjoint_smallEtalePushforward_of_etale (j : X ⟶ Y) [Etale j]
    (A : Type*) [Category* A] :
    (j.smallEtalePushforward A).IsRightAdjoint :=
  j.smallEtaleMapBaseChangeAdj.isRightAdjoint_sheafPushforwardContinuous A
    (smallEtaleTopology X) (smallEtaleTopology Y)

/-- If `f_*` and `g_*` both admit left adjoints on small étale sheaves, then so does
`(f ≫ g)_*`. -/
lemma isRightAdjoint_smallEtalePushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : Type*) [Category* A] [(f.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint] :
    ((f ≫ g).smallEtalePushforward A).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (smallEtalePushforwardComp f g A).symm

/-- Inverse image `f^*` of sheaves on the small étale site along `f : X ⟶ Y`, left adjoint to
`f.smallEtalePushforward A`. -/
noncomputable abbrev smallEtalePullback (f : X ⟶ Y) (A : Type*) [Category* A]
    [(f.smallEtalePushforward A).IsRightAdjoint] :
    Sheaf (smallEtaleTopology Y) A ⥤ Sheaf (smallEtaleTopology X) A :=
  f.smallEtaleBaseChange.sheafPullback A (smallEtaleTopology Y) (smallEtaleTopology X)

/-- The adjunction `f.smallEtalePullback A ⊣ f.smallEtalePushforward A` on small étale sheaves. -/
noncomputable abbrev smallEtaleAdjunction (f : X ⟶ Y) (A : Type*) [Category* A]
    [(f.smallEtalePushforward A).IsRightAdjoint] :
    f.smallEtalePullback A ⊣ f.smallEtalePushforward A :=
  f.smallEtaleBaseChange.sheafAdjunctionContinuous A (smallEtaleTopology Y) (smallEtaleTopology X)

/-- Inverse image of small étale sheaves along `𝟙 X` is naturally isomorphic to the identity
functor. -/
noncomputable abbrev smallEtalePullbackId (X : Scheme.{u}) (A : Type*) [Category* A] :
    smallEtalePullback (𝟙 X) A ≅ 𝟭 (Sheaf (smallEtaleTopology X) A) :=
  Functor.sheafPullbackId' (smallEtaleBaseChangeId X) A (smallEtaleTopology X)

/-- Inverse image of small étale sheaves along `f ≫ g` is naturally isomorphic to `g^*` followed by
`f^*`. -/
noncomputable abbrev smallEtalePullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) (A : Type*) [Category* A]
    [(f.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint] :
    (f ≫ g).smallEtalePullback A ≅ g.smallEtalePullback A ⋙ f.smallEtalePullback A :=
  (Functor.sheafPullbackComp' (smallEtaleBaseChangeComp f g).symm A
    (smallEtaleTopology Z) (smallEtaleTopology Y) (smallEtaleTopology X)).symm

/-- The conjugate of the inverse-image composition comparison is the inverse of the direct-image
composition comparison. -/
theorem conjugateEquiv_smallEtalePullbackComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (A : Type*)
    [Category* A] [(f.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint] :
    conjugateEquiv ((g.smallEtaleAdjunction A).comp (f.smallEtaleAdjunction A))
        ((f ≫ g).smallEtaleAdjunction A) (f.smallEtalePullbackComp g A).hom =
      (f.smallEtalePushforwardComp g A).inv :=
  Functor.conjugateEquiv_sheafPullbackComp'_inv (smallEtaleBaseChangeComp f g).symm A _ _ _

/-- The conjugate of the inverse of the inverse-image composition comparison is the
direct-image composition comparison. -/
theorem conjugateEquiv_smallEtalePullbackComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (A : Type*)
    [Category* A] [(f.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint] :
    conjugateEquiv ((f ≫ g).smallEtaleAdjunction A)
        ((g.smallEtaleAdjunction A).comp (f.smallEtaleAdjunction A))
        (f.smallEtalePullbackComp g A).inv =
      (f.smallEtalePushforwardComp g A).hom :=
  congrArg Iso.inv (Iso.ext (f.conjugateEquiv_smallEtalePullbackComp_hom g A) :
    conjugateIsoEquiv _ _ (f.smallEtalePullbackComp g A) = (f.smallEtalePushforwardComp g A).symm)

/-- Equal scheme morphisms induce naturally isomorphic inverse image functors on small étale
sheaves. -/
noncomputable abbrev smallEtalePullbackCongr {f f' : X ⟶ Y} (h : f = f')
    (A : Type*) [Category* A] [(f.smallEtalePushforward A).IsRightAdjoint]
    [(f'.smallEtalePushforward A).IsRightAdjoint] :
    f.smallEtalePullback A ≅ f'.smallEtalePullback A :=
  Functor.sheafPullbackIso (smallEtaleBaseChangeCongr h) A
    (smallEtaleTopology Y) (smallEtaleTopology X)

@[simp]
lemma smallEtalePullbackCongr_refl (f : X ⟶ Y) (A : Type*) [Category* A]
    [(f.smallEtalePushforward A).IsRightAdjoint] :
    smallEtalePullbackCongr (rfl : f = f) A = Iso.refl _ := by
  have h : smallEtaleBaseChangeCongr (rfl : f = f) = Iso.refl _ := by
    apply Iso.ext; ext V : 2; apply MorphismProperty.Over.Hom.ext
    exact (smallEtaleBaseChangeCongr_hom_app_left rfl V).trans
      ((pullback.congrHom_hom rfl rfl).trans pullback.map_id)
  rw [smallEtalePullbackCongr, h, Functor.sheafPullbackIso_refl]

/-- `smallEtalePullbackCongr` sends a composite of equalities to the composite isomorphism. -/
@[simp]
theorem smallEtalePullbackCongr_trans {f f' f'' : X ⟶ Y} (h : f = f') (h' : f' = f'')
    (A : Type*) [Category* A] [(f.smallEtalePushforward A).IsRightAdjoint]
    [(f'.smallEtalePushforward A).IsRightAdjoint] [(f''.smallEtalePushforward A).IsRightAdjoint] :
    smallEtalePullbackCongr h A ≪≫ smallEtalePullbackCongr h' A =
      smallEtalePullbackCongr (h.trans h') A := by
  subst h h'
  simp

/-- `smallEtalePullbackCongr` sends the reversed equality to the inverse isomorphism. -/
@[simp]
theorem smallEtalePullbackCongr_symm {f f' : X ⟶ Y} (h : f = f') (A : Type*) [Category* A]
    [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint] :
    (smallEtalePullbackCongr h A).symm = smallEtalePullbackCongr h.symm A := by
  subst h
  simp

/-- The morphism-level form of `smallEtalePullbackCongr_trans`. -/
@[reassoc (attr := simp)]
theorem smallEtalePullbackCongr_hom_comp_hom {f f' f'' : X ⟶ Y} (h : f = f') (h' : f' = f'')
    (A : Type*) [Category* A] [(f.smallEtalePushforward A).IsRightAdjoint]
    [(f'.smallEtalePushforward A).IsRightAdjoint] [(f''.smallEtalePushforward A).IsRightAdjoint] :
    (smallEtalePullbackCongr h A).hom ≫ (smallEtalePullbackCongr h' A).hom =
      (smallEtalePullbackCongr (h.trans h') A).hom := by
  rw [← Iso.trans_hom, smallEtalePullbackCongr_trans]

/-- The morphism-level form of `smallEtalePullbackCongr_symm`. -/
@[simp]
theorem smallEtalePullbackCongr_inv {f f' : X ⟶ Y} (h : f = f') (A : Type*) [Category* A]
    [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint] :
    (smallEtalePullbackCongr h A).inv = (smallEtalePullbackCongr h.symm A).hom := by
  rw [← Iso.symm_hom, smallEtalePullbackCongr_symm]

section CommSq

variable {X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (A : Type*) [Category* A]
variable [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
variable [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]

/-- The two inverse-image composites of a commutative square identify via the
composition isomorphisms of small étale inverse image. -/
noncomputable def smallEtalePullbackSquareIso (h : f' ≫ g = g' ≫ f) :
    g.smallEtalePullback A ⋙ f'.smallEtalePullback A ≅
      f.smallEtalePullback A ⋙ g'.smallEtalePullback A := by
  have := f'.isRightAdjoint_smallEtalePushforward_comp g A
  have := g'.isRightAdjoint_smallEtalePushforward_comp f A
  exact (f'.smallEtalePullbackComp g A).symm ≪≫
    smallEtalePullbackCongr h A ≪≫ g'.smallEtalePullbackComp f A

/-- The square comparison is the composite of the inverse-image composition
comparisons and the identification of the two composite maps. -/
theorem smallEtalePullbackSquareIso_def (h : f' ≫ g = g' ≫ f) :
    letI := f'.isRightAdjoint_smallEtalePushforward_comp g A
    letI := g'.isRightAdjoint_smallEtalePushforward_comp f A
    f.smallEtalePullbackSquareIso g f' g' A h = (f'.smallEtalePullbackComp g A).symm ≪≫
      smallEtalePullbackCongr h A ≪≫ g'.smallEtalePullbackComp f A := by
  unfold smallEtalePullbackSquareIso
  rfl

/-- Interchanging the two paths around a commutative square inverts its inverse-image
comparison. -/
theorem smallEtalePullbackSquareIso_symm (h : f' ≫ g = g' ≫ f) :
    (f.smallEtalePullbackSquareIso g f' g' A h).symm =
      g.smallEtalePullbackSquareIso f g' f' A h.symm := by
  have := f'.isRightAdjoint_smallEtalePushforward_comp g A
  have := g'.isRightAdjoint_smallEtalePushforward_comp f A
  rw [smallEtalePullbackSquareIso_def, smallEtalePullbackSquareIso_def]
  simp [Iso.trans_assoc]

/-- The conjugate of the inverse-image square comparison is the corresponding composite
of direct-image comparison maps. -/
@[simp]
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
  have h₂ : conjugateEquiv adjG adjF (smallEtalePullbackCongr h A).hom =
      (smallEtalePushforwardCongr h.symm A).hom := by
    rw [smallEtalePushforwardCongr, smallEtaleBaseChangeCongr_symm]
    exact Functor.conjugateEquiv_sheafPullbackIso_hom (smallEtaleBaseChangeCongr h) A _ _
  rw [smallEtalePullbackSquareIso_def]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← conjugateEquiv_comp _ adjF _,
    ← conjugateEquiv_comp _ adjG _, conjugateEquiv_smallEtalePullbackComp_inv, h₂,
    conjugateEquiv_smallEtalePullbackComp_hom, Category.assoc]

end CommSq

/-- Pulling back a constant sheaf along any morphism of schemes `f : X ⟶ Y` recovers the constant
sheaf on `X` with the same value. -/
noncomputable abbrev smallEtalePullbackConstantSheafIso (f : X ⟶ Y) (A : Type*) [Category* A]
    [HasWeakSheafify (smallEtaleTopology Y) A] [HasWeakSheafify (smallEtaleTopology X) A]
    [(f.smallEtalePushforward A).IsRightAdjoint] (M : A) :
    (f.smallEtalePullback A).obj ((constantSheaf (smallEtaleTopology Y) A).obj M) ≅
      (constantSheaf (smallEtaleTopology X) A).obj M :=
  f.smallEtaleBaseChange.sheafPullbackConstantSheafIso A
    (smallEtaleTopology Y) (smallEtaleTopology X) M

/-- Along the identity of `X`, the constant-sheaf comparison is the identification
`smallEtalePullbackId` of the inverse image along `𝟙 X` with the identity functor. -/
theorem smallEtalePullbackId_hom_app_constantSheaf (X : Scheme.{u}) (A : Type*) [Category* A]
    [HasWeakSheafify (smallEtaleTopology X) A] (M : A) :
    (smallEtalePullbackId X A).hom.app ((constantSheaf (smallEtaleTopology X) A).obj M) =
      (smallEtalePullbackConstantSheafIso (𝟙 X) A M).hom :=
  (Functor.sheafPullbackId'_hom_app_constantSheaf (smallEtaleBaseChangeId X) A
    (smallEtaleTopology X) M).trans
      (Functor.sheafPullbackConstantSheafIso_hom _ A _ _ M).symm

/-- Along the identity of `X`, the constant-sheaf comparison and `smallEtalePullbackId` agree as
isomorphisms. -/
theorem smallEtalePullbackConstantSheafIso_id (X : Scheme.{u}) (A : Type*) [Category* A]
    [HasWeakSheafify (smallEtaleTopology X) A] (M : A) :
    smallEtalePullbackConstantSheafIso (𝟙 X) A M =
      (smallEtalePullbackId X A).app ((constantSheaf (smallEtaleTopology X) A).obj M) :=
  Iso.ext (smallEtalePullbackId_hom_app_constantSheaf X A M).symm

/-- **Inverse image of a constant sheaf along a composite.** The identification
`(f ≫ g)⁻¹ M ≅ M` is the composition isomorphism `(f ≫ g)⁻¹ M ≅ f⁻¹ g⁻¹ M`, followed by `f⁻¹` of
the identification `g⁻¹ M ≅ M` and the identification `f⁻¹ M ≅ M`. -/
@[reassoc]
theorem smallEtalePullbackComp_hom_app_constantSheaf (A : Type*) [Category* A]
    [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology Y) A]
    [HasWeakSheafify (smallEtaleTopology Z) A] (f : X ⟶ Y) (g : Y ⟶ Z)
    [(f.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint] (M : A) :
    (f.smallEtalePullbackComp g A).hom.app ((constantSheaf (smallEtaleTopology Z) A).obj M) ≫
        (f.smallEtalePullback A).map (g.smallEtalePullbackConstantSheafIso A M).hom ≫
        (f.smallEtalePullbackConstantSheafIso A M).hom =
      ((f ≫ g).smallEtalePullbackConstantSheafIso A M).hom := by
  have h := Functor.sheafPullbackComp'_hom_app_constantSheaf (smallEtaleBaseChangeComp f g).symm A
    (smallEtaleTopology Z) (smallEtaleTopology Y) (smallEtaleTopology X) M
  simp only [smallEtalePullbackComp, smallEtalePullbackConstantSheafIso, Iso.symm_hom,
    Functor.sheafPullbackConstantSheafIso_hom]
  rw [← h]
  exact Iso.inv_hom_id_app_assoc _ _ _

/-- The identification `(f ≫ g)⁻¹ M ≅ M` of `smallEtalePullbackConstantSheafIso`, as the composite
`(f ≫ g)⁻¹ M ≅ f⁻¹ g⁻¹ M ≅ f⁻¹ M ≅ M`. -/
theorem smallEtalePullbackConstantSheafIso_comp (A : Type*) [Category* A]
    [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology Y) A]
    [HasWeakSheafify (smallEtaleTopology Z) A] (f : X ⟶ Y) (g : Y ⟶ Z)
    [(f.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint] (M : A) :
    (f ≫ g).smallEtalePullbackConstantSheafIso A M =
      (f.smallEtalePullbackComp g A).app ((constantSheaf (smallEtaleTopology Z) A).obj M) ≪≫
        (f.smallEtalePullback A).mapIso (g.smallEtalePullbackConstantSheafIso A M) ≪≫
          f.smallEtalePullbackConstantSheafIso A M :=
  Iso.ext (smallEtalePullbackComp_hom_app_constantSheaf A f g M).symm

section ConstantSheafCommSq

variable {X' Y' : Scheme.{u}} (A : Type*) [Category* A]
  [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology Y) A]

/-- For equal morphisms `f = f'`, the identification `f⁻¹ ≅ f'⁻¹` of `smallEtalePullbackCongr`
is compatible with the identifications of the inverse images of a constant sheaf. -/
@[reassoc]
theorem smallEtalePullbackCongr_hom_app_constantSheaf {f f' : X ⟶ Y} (e : f = f')
    [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
    (M : A) :
    (smallEtalePullbackCongr e A).hom.app ((constantSheaf (smallEtaleTopology Y) A).obj M) ≫
        (f'.smallEtalePullbackConstantSheafIso A M).hom =
      (f.smallEtalePullbackConstantSheafIso A M).hom := by
  subst e
  simp

variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
  [HasWeakSheafify (smallEtaleTopology X') A] [HasWeakSheafify (smallEtaleTopology Y') A]
  [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
  [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]

/-- **The comparison of a commutative square is compatible with constant sheaves.** For
`f' ≫ g = g' ≫ f`, the comparison `f'⁻¹ g⁻¹ ≅ g'⁻¹ f⁻¹` of `smallEtalePullbackSquareIso`,
evaluated at a constant sheaf `M`, identifies the two identifications of `f'⁻¹ g⁻¹ M` and
`g'⁻¹ f⁻¹ M` with `M`. -/
@[reassoc]
theorem smallEtalePullbackSquareIso_hom_app_constantSheaf (h : f' ≫ g = g' ≫ f) (M : A) :
    (f.smallEtalePullbackSquareIso g f' g' A h).hom.app
        ((constantSheaf (smallEtaleTopology Y) A).obj M) ≫
        (g'.smallEtalePullback A).map (f.smallEtalePullbackConstantSheafIso A M).hom ≫
          (g'.smallEtalePullbackConstantSheafIso A M).hom =
      (f'.smallEtalePullback A).map (g.smallEtalePullbackConstantSheafIso A M).hom ≫
        (f'.smallEtalePullbackConstantSheafIso A M).hom := by
  have := f'.isRightAdjoint_smallEtalePushforward_comp g A
  have := g'.isRightAdjoint_smallEtalePushforward_comp f A
  rw [smallEtalePullbackSquareIso_def]
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    smallEtalePullbackComp_hom_app_constantSheaf, smallEtalePullbackCongr_hom_app_constantSheaf]
  rw [Iso.symm_hom, ← smallEtalePullbackComp_hom_app_constantSheaf, Iso.inv_hom_id_app_assoc]

/-- The inverse form of `smallEtalePullbackSquareIso_hom_app_constantSheaf`: the inverse of the
comparison `f'⁻¹ g⁻¹ ≅ g'⁻¹ f⁻¹` of a commutative square, evaluated at a constant sheaf `M`,
identifies the two identifications of `g'⁻¹ f⁻¹ M` and `f'⁻¹ g⁻¹ M` with `M`. -/
@[reassoc]
theorem smallEtalePullbackSquareIso_inv_app_constantSheaf (h : f' ≫ g = g' ≫ f) (M : A) :
    (f.smallEtalePullbackSquareIso g f' g' A h).inv.app
        ((constantSheaf (smallEtaleTopology Y) A).obj M) ≫
        (f'.smallEtalePullback A).map (g.smallEtalePullbackConstantSheafIso A M).hom ≫
          (f'.smallEtalePullbackConstantSheafIso A M).hom =
      (g'.smallEtalePullback A).map (f.smallEtalePullbackConstantSheafIso A M).hom ≫
        (g'.smallEtalePullbackConstantSheafIso A M).hom := by
  rw [← smallEtalePullbackSquareIso_hom_app_constantSheaf A f g f' g' h M,
    Iso.inv_hom_id_app_assoc]

end ConstantSheafCommSq

/-- When `j : X ⟶ Y` is étale, `j.smallEtalePullback A` identifies naturally with sheaf
precomposition along `j.smallEtaleMap : X.Etale ⥤ Y.Etale`. -/
noncomputable abbrev smallEtalePullbackIsoMapPushforward (j : X ⟶ Y) [Etale j]
    (A : Type*) [Category* A] :
    j.smallEtalePullback A ≅
      j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X) (smallEtaleTopology Y) :=
  j.smallEtaleMapBaseChangeAdj.sheafPullbackIso A (smallEtaleTopology X) (smallEtaleTopology Y)

/-- Inverse image along an étale morphism preserves all limits that exist in `A`. -/
instance preservesLimitsOfShape_smallEtalePullback_of_etale (j : X ⟶ Y) [Etale j]
    (A : Type*) [Category* A] (J : Type*) [Category* J] [HasLimitsOfShape J A] :
    PreservesLimitsOfShape J (j.smallEtalePullback A) :=
  preservesLimitsOfShape_of_natIso (j.smallEtalePullbackIsoMapPushforward A).symm

/-- Inverse image along an étale morphism preserves zero morphisms. -/
instance preservesZeroMorphisms_smallEtalePullback_of_etale (j : X ⟶ Y) [Etale j]
    (A : Type*) [Category* A] [HasZeroMorphisms A] :
    (j.smallEtalePullback A).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (j.smallEtalePullbackIsoMapPushforward A).symm

section EtaleMonoPushforward

variable (j : X ⟶ Y) [Etale j] [Mono j]

/-- **The counit `j^* j_* ⟶ 𝟭` is an isomorphism** for an étale monomorphism `j` (for instance an
open immersion) and any coefficient category `A`. -/
instance isIso_smallEtaleAdjunction_counit_of_etale_mono (A : Type*) [Category* A] :
    IsIso (j.smallEtaleAdjunction A).counit := by
  let adj := j.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous (E := A)
    (smallEtaleTopology X) (smallEtaleTopology Y)
  have : IsIso j.smallEtaleMapBaseChangeAdj.op.counit :=
    inferInstanceAs (IsIso (NatTrans.op j.smallEtaleMapBaseChangeAdj.unit))
  have : IsIso (j.smallEtaleMapBaseChangeAdj.op.whiskerLeft A).counit :=
    (NatTrans.isIso_iff_isIso_app _).2 fun P ↦ by
      dsimp [Adjunction.whiskerLeft]
      infer_instance
  have : IsIso adj.counit := (NatTrans.isIso_iff_isIso_app _).2 fun F ↦ by
    have : IsIso ((sheafToPresheaf (smallEtaleTopology X) A).map (adj.counit.app F)) :=
      inferInstanceAs (IsIso ((j.smallEtaleMapBaseChangeAdj.op.whiskerLeft A).counit.app F.obj))
    exact isIso_of_reflects_iso _ (sheafToPresheaf (smallEtaleTopology X) A)
  rw [← Adjunction.leftAdjointUniq_hom_counit (j.smallEtaleAdjunction A) adj]
  infer_instance

/-- **Direct image along an étale monomorphism is fully faithful** on small étale sheaves, with
values in any category `A`. -/
noncomputable def fullyFaithfulSmallEtalePushforwardOfEtaleMono (A : Type*) [Category* A] :
    (j.smallEtalePushforward A).FullyFaithful :=
  (j.smallEtaleAdjunction A).fullyFaithfulROfIsIsoCounit

instance full_smallEtalePushforward_of_etale_mono (A : Type*) [Category* A] :
    (j.smallEtalePushforward A).Full :=
  (j.fullyFaithfulSmallEtalePushforwardOfEtaleMono A).full

instance faithful_smallEtalePushforward_of_etale_mono (A : Type*) [Category* A] :
    (j.smallEtalePushforward A).Faithful :=
  (j.fullyFaithfulSmallEtalePushforwardOfEtaleMono A).faithful

/-- For an étale monomorphism `j`, restricting a direct image back to `X` recovers the sheaf:
`j^* j_* ≅ 𝟭`. -/
noncomputable def smallEtalePushforwardCompSmallEtalePullbackIso (A : Type*) [Category* A] :
    j.smallEtalePushforward A ⋙ j.smallEtalePullback A ≅ 𝟭 _ :=
  asIso (j.smallEtaleAdjunction A).counit

/-- The forward map of `j.smallEtalePushforwardCompSmallEtalePullbackIso A` is the counit of
`j^* ⊣ j_*`. -/
@[simp]
lemma smallEtalePushforwardCompSmallEtalePullbackIso_hom (A : Type*) [Category* A] :
    (j.smallEtalePushforwardCompSmallEtalePullbackIso A).hom = (j.smallEtaleAdjunction A).counit :=
  by rfl

/-- If `f ≫ j = g` where `j` is an étale monomorphism and `g_*` is a right adjoint, then `f_*`
is also a right adjoint. -/
lemma isRightAdjoint_smallEtalePushforward_of_comp_etale_mono {W : Scheme.{u}} (f : W ⟶ X)
    (g : W ⟶ Y) (h : f ≫ j = g) (A : Type*) [Category* A]
    [(g.smallEtalePushforward A).IsRightAdjoint] :
    (f.smallEtalePushforward A).IsRightAdjoint :=
  ((g.smallEtaleAdjunction A).restrictFullyFaithful
    (j.fullyFaithfulSmallEtalePushforwardOfEtaleMono A) (.id _)
    (Functor.rightUnitor _).symm
    (Functor.leftUnitor _ ≪≫ smallEtalePushforwardCongr h.symm A ≪≫
      f.smallEtalePushforwardComp j A)).isRightAdjoint

end EtaleMonoPushforward

section OpenVanishing

variable {A : Type*} [Category* A] [HasZeroMorphisms A]

/-- If a sheaf `G` on `Y` vanishes after restriction to an open subscheme `V` containing the image
of `j : X ⟶ Y`, then every morphism `G ⟶ j_* F` is zero. -/
theorem hom_smallEtalePushforward_eq_zero_of_isZero_smallEtalePullback_opens
    (V : Y.Opens) (j : X ⟶ Y) (hj : Set.range j ⊆ (V : Set Y))
    {G : Sheaf (smallEtaleTopology Y) A} (hG : IsZero ((V.ι.smallEtalePullback A).obj G))
    {F : Sheaf (smallEtaleTopology X) A} (φ : G ⟶ (j.smallEtalePushforward A).obj F) :
    φ = 0 := by
  have hsub : Set.range j ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact hj
  let j' : X ⟶ V.toScheme := IsOpenImmersion.lift V.ι j hsub
  have hj' : j' ≫ V.ι = j := IsOpenImmersion.lift_fac V.ι j hsub
  let e : (j.smallEtalePushforward A).obj F ≅
      (V.ι.smallEtalePushforward A).obj ((j'.smallEtalePushforward A).obj F) :=
    (smallEtalePushforwardCongr hj'.symm A ≪≫ j'.smallEtalePushforwardComp V.ι A).app F
  apply (cancel_mono e.hom).1
  rw [zero_comp]
  exact (V.ι.smallEtaleAdjunction A).eq_zero_of_isZero_left_obj hG (φ ≫ e.hom)

/-- If a sheaf `G` on `Y` vanishes after restriction to an open subscheme `V` containing the image
of `j : X ⟶ Y`, then `j^* G = 0`. -/
theorem isZero_smallEtalePullback_of_isZero_smallEtalePullback_opens
    (V : Y.Opens) (j : X ⟶ Y) [(j.smallEtalePushforward A).IsRightAdjoint]
    (hj : Set.range j ⊆ (V : Set Y)) {G : Sheaf (smallEtaleTopology Y) A}
    (hG : IsZero ((V.ι.smallEtalePullback A).obj G)) :
    IsZero ((j.smallEtalePullback A).obj G) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((j.smallEtaleAdjunction A).homEquiv G _).injective
  exact (hom_smallEtalePushforward_eq_zero_of_isZero_smallEtalePullback_opens V j hj hG _).trans
    (hom_smallEtalePushforward_eq_zero_of_isZero_smallEtalePullback_opens V j hj hG _).symm

end OpenVanishing

/-- Sections at the terminal object after inverse image along an étale morphism are
sections on the corresponding object of the original small étale site. -/
noncomputable def smallEtalePullbackCompSectionsIso (j : X ⟶ Y) [Etale j]
    (A : Type*) [Category* A] :
    j.smallEtalePullback A ⋙ (sheafSections (smallEtaleTopology X) A).obj
      (Opposite.op (Etale.mk (𝟙 X))) ≅
        (sheafSections (smallEtaleTopology Y) A).obj (Opposite.op (Etale.mk j)) :=
  Functor.isoWhiskerRight (j.smallEtalePullbackIsoMapPushforward A) _ ≪≫
    (sheafSections (smallEtaleTopology Y) A).mapIso j.smallEtaleMapObjIdIso.symm.op

/-- The section isomorphism evaluates the inverse-image restriction comparison and
then identifies the image of the identity neighbourhood with the given étale object. -/
@[simp]
theorem smallEtalePullbackCompSectionsIso_hom_app (j : X ⟶ Y) [Etale j]
    (A : Type*) [Category* A] (F : Sheaf (smallEtaleTopology Y) A) :
    (j.smallEtalePullbackCompSectionsIso A).hom.app F =
      ((j.smallEtalePullbackIsoMapPushforward A).hom.app F).hom.app (Opposite.op (Etale.mk (𝟙 X))) ≫
        F.obj.map j.smallEtaleMapObjIdIso.inv.op :=
  (rfl)

/-- For an isomorphism of schemes, preservation of finite colimits by the
small étale global section functor transfers from the source to the target. -/
theorem preservesFiniteColimits_terminalSections_of_iso {S T : Scheme.{u}}
    (j : T ⟶ S) [IsIso j] (A : Type*) [Category* A]
    [PreservesFiniteColimits ((sheafSections (smallEtaleTopology T) A).obj
      (Opposite.op (Etale.mk (𝟙 T))))] :
    PreservesFiniteColimits ((sheafSections (smallEtaleTopology S) A).obj
      (Opposite.op (Etale.mk (𝟙 S)))) := by
  let eScheme : T ≅ S := asIso j
  let e : Etale.mk j ≅ Etale.mk (𝟙 S) :=
    MorphismProperty.Over.isoMk eScheme (Category.comp_id j)
  exact preservesFiniteColimits_of_natIso
    (j.smallEtalePullbackCompSectionsIso A ≪≫ (sheafSections _ A).mapIso e.symm.op)

/-- Pulling back a representable étale sheaf along any morphism of schemes `f : X ⟶ Y` recovers
the representable sheaf of the base change. -/
noncomputable def yonedaCompSmallEtalePullbackIso (f : X ⟶ Y) :
    (smallEtaleTopology Y).yoneda ⋙ f.smallEtalePullback (Type u) ≅
      f.smallEtaleBaseChange ⋙ (smallEtaleTopology X).yoneda :=
  Functor.yonedaCompSheafPullbackIso f.smallEtaleBaseChange
    (smallEtaleTopology Y) (smallEtaleTopology X)

/-- For an étale morphism `j : X ⟶ Y`, precomposing a representable étale sheaf along
`j.smallEtaleMap` recovers the representable sheaf of the base change. -/
noncomputable def yonedaCompSmallEtaleMapPushforwardIso (j : X ⟶ Y) [Etale j] :
    (smallEtaleTopology Y).yoneda ⋙ j.smallEtaleMap.sheafPushforwardContinuous (Type u)
        (smallEtaleTopology X) (smallEtaleTopology Y) ≅
      j.smallEtaleBaseChange ⋙ (smallEtaleTopology X).yoneda :=
  Functor.isoWhiskerLeft (smallEtaleTopology Y).yoneda
      (j.smallEtalePullbackIsoMapPushforward (Type u)).symm ≪≫
    j.yonedaCompSmallEtalePullbackIso

/-- Evaluating the forward component of `j.yonedaCompSmallEtaleMapPushforwardIso` on a section
applies the base-change adjunction equivalence `j.smallEtaleMapBaseChangeAdj.homEquiv`. -/
@[simp]
lemma yonedaCompSmallEtaleMapPushforwardIso_hom_app_hom_app_apply (j : X ⟶ Y) [Etale j]
    (V : Y.Etale) (W : X.Etale) (s : j.smallEtaleMap.obj W ⟶ V) :
    dsimp% (((j.yonedaCompSmallEtaleMapPushforwardIso).hom.app V).hom.app (Opposite.op W)) s =
      j.smallEtaleMapBaseChangeAdj.homEquiv W V s :=
  j.smallEtaleMapBaseChangeAdj.sheafPullbackIso_inv_comp_yonedaCompSheafPullbackIso_hom_app_apply
    (smallEtaleTopology X) (smallEtaleTopology Y) V W s

/-- Evaluating the inverse component of `j.yonedaCompSmallEtaleMapPushforwardIso` on a section
applies the inverse base-change adjunction equivalence
`(j.smallEtaleMapBaseChangeAdj.homEquiv W V).symm`. -/
@[simp]
lemma yonedaCompSmallEtaleMapPushforwardIso_inv_app_hom_app_apply (j : X ⟶ Y) [Etale j]
    (V : Y.Etale) (W : X.Etale) (t : W ⟶ j.smallEtaleBaseChange.obj V) :
    dsimp% (((j.yonedaCompSmallEtaleMapPushforwardIso).inv.app V).hom.app (Opposite.op W)) t =
      (j.smallEtaleMapBaseChangeAdj.homEquiv W V).symm t :=
  j.smallEtaleMapBaseChangeAdj.yonedaCompSheafPullbackIso_inv_comp_sheafPullbackIso_hom_app_apply
    (smallEtaleTopology X) (smallEtaleTopology Y) V W t

/-- For an étale morphism `j : X ⟶ Y`, the forward component of `j.yonedaCompSmallEtalePullbackIso`
factors through `j.smallEtalePullbackIsoMapPushforward` and
`j.yonedaCompSmallEtaleMapPushforwardIso`. -/
lemma yonedaCompSmallEtalePullbackIso_hom_app_of_etale (j : X ⟶ Y) [Etale j] (V : Y.Etale) :
    j.yonedaCompSmallEtalePullbackIso.hom.app V =
      (j.smallEtalePullbackIsoMapPushforward (Type u)).hom.app
          ((smallEtaleTopology Y).yoneda.obj V) ≫
        j.yonedaCompSmallEtaleMapPushforwardIso.hom.app V := by
  simp [yonedaCompSmallEtaleMapPushforwardIso]

/-- For an étale morphism `j : X ⟶ Y`, the inverse component of `j.yonedaCompSmallEtalePullbackIso`
factors through `j.yonedaCompSmallEtaleMapPushforwardIso` and
`j.smallEtalePullbackIsoMapPushforward`. -/
lemma yonedaCompSmallEtalePullbackIso_inv_app_of_etale (j : X ⟶ Y) [Etale j] (V : Y.Etale) :
    j.yonedaCompSmallEtalePullbackIso.inv.app V =
      j.yonedaCompSmallEtaleMapPushforwardIso.inv.app V ≫
        (j.smallEtalePullbackIsoMapPushforward (Type u)).inv.app
          ((smallEtaleTopology Y).yoneda.obj V) := by
  simp [yonedaCompSmallEtaleMapPushforwardIso]

end PushforwardPullback

end Hom

namespace Etale

variable {S : Scheme.{u}} (U : S.Etale) (A : Type*) [Category* A]

instance isRightAdjoint_hom_smallEtalePushforward :
    (U.hom.smallEtalePushforward A).IsRightAdjoint :=
  Hom.isRightAdjoint_smallEtalePushforward_of_etale (U.hom : U.left ⟶ S) A

/-- For an étale `S`-scheme `U : S.Etale` and `g : S ⟶ T` whose direct image has a left adjoint,
direct image along `U.hom ≫ g` has a left adjoint. -/
instance isRightAdjoint_hom_comp_smallEtalePushforward {T : Scheme.{u}} (g : S ⟶ T)
    [(g.smallEtalePushforward A).IsRightAdjoint] :
    ((U.hom ≫ g).smallEtalePushforward A).IsRightAdjoint :=
  Hom.isRightAdjoint_smallEtalePushforward_comp (Y := S) U.hom g A

/-- For an étale `S`-scheme `U : S.Etale`, inverse image `U.hom.smallEtalePullback A` agrees
naturally with restricting sheaves on `S.Etale` to `CategoryTheory.Over U` and transporting across
`U.overSheafEquiv A`. -/
noncomputable def smallEtalePullbackIsoOver :
    (U.hom : U.left ⟶ S).smallEtalePullback A ≅
      (smallEtaleTopology S).overPullback A U ⋙ (U.overSheafEquiv A).functor :=
  (U.hom : U.left ⟶ S).smallEtalePullbackIsoMapPushforward A ≪≫
    (U.overPullbackCompOverSheafEquivIso A).symm

@[simp]
lemma smallEtalePullbackIsoOver_hom :
    (U.smallEtalePullbackIsoOver A).hom =
      ((U.hom : U.left ⟶ S).smallEtalePullbackIsoMapPushforward A).hom ≫
        (U.overPullbackCompOverSheafEquivIso A).inv := (rfl)

@[simp]
lemma smallEtalePullbackIsoOver_inv :
    (U.smallEtalePullbackIsoOver A).inv =
      (U.overPullbackCompOverSheafEquivIso A).hom ≫
        ((U.hom : U.left ⟶ S).smallEtalePullbackIsoMapPushforward A).inv := (rfl)

/-- On an étale sheaf `F` on `S`, `((U.hom : U.left ⟶ S).smallEtalePullback A).obj F` identifies
with `F.over U` transported across `U.overSheafEquiv A`. -/
noncomputable abbrev smallEtalePullbackObjIsoOver (F : Sheaf (smallEtaleTopology S) A) :
    ((U.hom : U.left ⟶ S).smallEtalePullback A).obj F ≅
      (U.overSheafEquiv A).functor.obj (F.over U) :=
  (U.smallEtalePullbackIsoOver A).app F

/-- Restricting étale sheaves on `S` to `Over U` is a left adjoint, for every coefficient
category `A`: up to `U.overSheafEquiv A`, it is the inverse image along the étale morphism
`U ⟶ S`. In particular it preserves all colimits. -/
instance isLeftAdjoint_overPullback :
    ((smallEtaleTopology S).overPullback A U).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso
    (Functor.isoWhiskerRight (U.smallEtalePullbackIsoOver A) (U.overSheafEquiv A).inverse ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (U.overSheafEquiv A).unitIso.symm ≪≫ Functor.rightUnitor _)

end Etale

/-- Inverse image along a covering family on the small étale site jointly detects
isomorphisms of sheaves. -/
theorem jointlyReflectIsomorphisms_smallEtalePullback {S : Scheme.{u}} {ι : Type*}
    (U : ι → S.Etale) (hU : (smallEtaleTopology S).CoversTop U) (A : Type*) [Category* A] :
    JointlyReflectIsomorphisms (C := Sheaf (smallEtaleTopology S) A)
      (D := fun i ↦ Sheaf (smallEtaleTopology (U i).left) A)
      (fun i ↦ Hom.smallEtalePullback (X := (U i).left) (Y := S) (U i).hom A) where
  isIso f hf := by
    apply (Sheaf.isIso_iff_of_coversTop hU f).2
    intro i
    let e := (U i).smallEtalePullbackIsoOver A
    have : IsIso (((smallEtaleTopology S).overPullback A (U i) ⋙
        ((U i).overSheafEquiv A).functor).map f) :=
      (NatIso.isIso_map_iff e f).1 (hf i)
    exact (isIso_iff_of_reflects_iso _ ((U i).overSheafEquiv A).functor).1 this

/-- Inverse image along a surjective étale morphism is faithful for any coefficient category `A`. -/
instance Hom.faithful_smallEtalePullback_of_surjective {U X : Scheme.{u}} (j : U ⟶ X)
    [Etale j] [Surjective j] (A : Type*) [Category* A] :
    (j.smallEtalePullback A).Faithful where
  map_injective {F G φ ψ} h := by
    let cov : Unit → X.Etale := fun _ ↦ Etale.mk j
    have hcov : (smallEtaleTopology X).CoversTop cov :=
      (coversTop_smallEtaleTopology_iff cov).2 fun x ↦
        let ⟨u, hu⟩ := j.surjective x
        ⟨(), u, hu⟩
    refine (hcov.jointlyFaithful_overPullback A).map_injective fun _ ↦ ?_
    have he := (Etale.mk j).smallEtalePullbackIsoOver A
    apply ((Etale.mk j).overSheafEquiv A).functor.map_injective
    have hφ := he.hom.naturality φ
    have hψ := he.hom.naturality ψ
    dsimp only [Functor.comp_map] at hφ hψ
    exact (cancel_epi (he.hom.app F)).1
      ((hφ.symm.trans (congrArg (· ≫ he.hom.app G) h)).trans hψ)

namespace Hom

section StalksAndExactness

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section PointFiber

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

/-- For a geometric point `s : Spec Ω ⟶ X`, lifts of `s` to `V ×_Y X` correspond bijectively to
lifts of `s ≫ f` to `V`, giving a natural isomorphism of point fibre functors. -/
noncomputable def pointSmallEtaleFiberCompIso :
    f.smallEtaleBaseChange ⋙ (pointSmallEtale s).fiber ≅ (pointSmallEtale (s ≫ f)).fiber :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight f.smallEtaleBaseChangeCompForgetIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Etale.forget Y)
      ((CategoryTheory.Over.mapPullbackAdj f).compCoyonedaIso.app
        (Opposite.op (CategoryTheory.Over.mk s))).symm

@[simp]
lemma pointSmallEtaleFiberCompIso_hom_app_left (V : Y.Etale)
    (φ : (f.smallEtaleBaseChange ⋙ (pointSmallEtale s).fiber).obj V) :
    dsimp% ((f.pointSmallEtaleFiberCompIso s).hom.app V φ).left =
      φ.left ≫ pullback.fst V.hom f := by
  have h : (f.pointSmallEtaleFiberCompIso s).hom.app V =
      (coyoneda.obj (Opposite.op (CategoryTheory.Over.mk s))).map
        (f.smallEtaleBaseChangeCompForgetIso.hom.app V) ≫
      ((CategoryTheory.Over.mapPullbackAdj f).homEquiv (CategoryTheory.Over.mk s)
        ((Etale.forget Y).obj V)).symm.toIso.hom :=
    (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  rw [h]
  exact congrArg (· ≫ pullback.fst V.hom f)
    (CategoryTheory.Comma.comp_left.trans
      ((congrArg (_ ≫ ·) (f.smallEtaleBaseChangeCompForgetIso_hom_app_left V)).trans
        (Category.comp_id _)))

@[simp]
lemma pointSmallEtaleFiberCompIso_inv_app_left (V : Y.Etale)
    (ψ : (pointSmallEtale (s ≫ f)).fiber.obj V) :
    dsimp% ((f.pointSmallEtaleFiberCompIso s).inv.app V ψ).left =
      pullback.lift ψ.left s (CategoryTheory.Over.w ψ) := by
  have h : ((f.pointSmallEtaleFiberCompIso s).hom.app V
      ((f.pointSmallEtaleFiberCompIso s).inv.app V ψ)).left = ψ.left :=
    congrArg (fun g : (pointSmallEtale (s ≫ f)).fiber.obj V ⟶ _ ↦ (g ψ).left)
      ((f.pointSmallEtaleFiberCompIso s).inv_hom_id_app V)
  rw [pointSmallEtaleFiberCompIso_hom_app_left] at h
  exact pullback.hom_ext (h.trans (pullback.lift_fst _ _ _).symm)
    ((CategoryTheory.Over.w ((f.pointSmallEtaleFiberCompIso s).inv.app V ψ)).trans
      (pullback.lift_snd _ _ _).symm)

/-- The inverse image of the point `pointSmallEtale s` of `X.Etale` along `f.smallEtaleBaseChange`
is isomorphic to `pointSmallEtale (s ≫ f)`. -/
noncomputable abbrev pointSmallEtaleComapIso :
    letI := initiallySmall_elements_of_iso.{u} (f.pointSmallEtaleFiberCompIso s)
    (pointSmallEtale s).comap f.smallEtaleBaseChange f.coverPreserving_smallEtaleBaseChange ≅
      pointSmallEtale (s ≫ f) :=
  (pointSmallEtale s).comapIsoOfFiberIso
    f.smallEtaleBaseChange f.coverPreserving_smallEtaleBaseChange (f.pointSmallEtaleFiberCompIso s)

/-- For an étale monomorphism `f` and a geometric point `s : Spec Ω ⟶ X`, lifts of `s ≫ f` to an
étale `X`-scheme regarded over `Y` are the lifts of `s`. -/
noncomputable def smallEtaleMapCompFiberIso [Etale f] [Mono f] :
    f.smallEtaleMap ⋙ (pointSmallEtale (s ≫ f)).fiber ≅ (pointSmallEtale s).fiber :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun t := CategoryTheory.Over.homMk t.left
          ((cancel_mono f).1 ((Category.assoc _ _ _).trans (CategoryTheory.Over.w t)))
        invFun t := CategoryTheory.Over.homMk t.left
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (CategoryTheory.Over.w t)))
        left_inv _ := rfl
        right_inv _ := rfl })
    -- `(pointSmallEtale s).fiber` is `Etale.forget X ⋙ coyoneda.obj (op (Over.mk s))`, which acts
    -- on morphisms by postcomposition, so both composites keep the underlying morphism.
    (fun _ ↦ by ext; rfl)

/-- The isomorphism `smallEtaleMapCompFiberIso` keeps the underlying morphism of a lift. -/
@[simp]
lemma smallEtaleMapCompFiberIso_hom_app_left [Etale f] [Mono f] (V : X.Etale)
    (t : (pointSmallEtale (s ≫ f)).fiber.obj (f.smallEtaleMap.obj V)) :
    dsimp% ((f.smallEtaleMapCompFiberIso s).hom.app V t).left = t.left :=
  -- The components of `smallEtaleMapCompFiberIso` are `Over.homMk t.left _`.
  (rfl)

/-- The inverse of `smallEtaleMapCompFiberIso` keeps the underlying morphism of a lift. -/
@[simp]
lemma smallEtaleMapCompFiberIso_inv_app_left [Etale f] [Mono f] (V : X.Etale)
    (t : (pointSmallEtale s).fiber.obj V) :
    dsimp% ((f.smallEtaleMapCompFiberIso s).inv.app V t).left = t.left :=
  -- The components of `smallEtaleMapCompFiberIso` are `Over.homMk t.left _`.
  (rfl)

section PointLift

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (t : Spec (.of Ω) ⟶ Y)

/-- A lift `s` of the geometric point `t` along `f` sends each lift of `t` to an étale
neighbourhood to its pullback over `s`. -/
noncomputable def pointSmallEtaleFiberMapOfLift (h : s ≫ f = t) :
    (pointSmallEtale t).fiber ⟶ f.smallEtaleBaseChange ⋙ (pointSmallEtale s).fiber :=
  eqToHom (congrArg (fun q ↦ (pointSmallEtale q).fiber) h.symm) ≫
    (f.pointSmallEtaleFiberCompIso s).inv

/-- The underlying lift is the unique scheme morphism into the pullback with the given
projections. -/
@[simp]
theorem pointSmallEtaleFiberMapOfLift_app_left (h : s ≫ f = t) (V : Y.Etale)
    (y : (pointSmallEtale t).fiber.obj V) :
    dsimp% ((f.pointSmallEtaleFiberMapOfLift s t h).app V y).left =
      pullback.lift y.left s ((Over.w y).trans h.symm) := by
  subst t
  simpa [pointSmallEtaleFiberMapOfLift] using
    f.pointSmallEtaleFiberCompIso_inv_app_left s V y

/-- Pulling back lifts along two consecutive morphisms agrees with pulling back once along
the composite and applying the small étale composition comparison. -/
theorem pointSmallEtaleFiberMapOfLift_comp
    (g : Y ⟶ Z) (r : Spec (.of Ω) ⟶ Z) (h : s ≫ f = t) (k : t ≫ g = r) :
    (f ≫ g).pointSmallEtaleFiberMapOfLift s r ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) h).trans k)) ≫
        Functor.whiskerRight (f.smallEtaleBaseChangeComp g).hom (pointSmallEtale s).fiber =
      g.pointSmallEtaleFiberMapOfLift t r k ≫
        Functor.whiskerLeft g.smallEtaleBaseChange (f.pointSmallEtaleFiberMapOfLift s t h) ≫
          (Functor.associator _ _ _).inv := by
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro y
  apply Over.OverMorphism.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, ConcreteCategory.id_apply]
  let hfg : s ≫ (f ≫ g) = r := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) h).trans k)
  let y₁ := (g.pointSmallEtaleFiberMapOfLift t r k).app V y
  -- The point fibre acts on a morphism of étale objects by postcomposing the underlying lift.
  change (((f ≫ g).pointSmallEtaleFiberMapOfLift s r hfg).app V y).left ≫
      ((f.smallEtaleBaseChangeComp g).hom.app V).left =
    ((f.pointSmallEtaleFiberMapOfLift s t h).app (g.smallEtaleBaseChange.obj V) y₁).left
  rw [pointSmallEtaleFiberMapOfLift_app_left, pointSmallEtaleFiberMapOfLift_app_left]
  have hy : y₁.left = pullback.lift y.left t ((Over.w y).trans k.symm) :=
    g.pointSmallEtaleFiberMapOfLift_app_left t r k V y
  have hy₁ : y₁.left ≫ pullback.fst V.hom g = y.left :=
    (congrArg (· ≫ pullback.fst V.hom g) hy).trans (pullback.lift_fst _ _ _)
  exact pullback_lift_smallEtaleBaseChangeComp_hom_app_left f g V y.left s y₁.left hy₁
    ((Over.w y₁).trans h.symm) ((Over.w y).trans hfg.symm)

/-- Pulling back lifts is compatible with the comparison for equal scheme morphisms. -/
theorem pointSmallEtaleFiberMapOfLift_congr
    {f' : X ⟶ Y} (e : f = f') (h : s ≫ f = t) :
    f.pointSmallEtaleFiberMapOfLift s t h ≫
        Functor.whiskerRight (smallEtaleBaseChangeCongr e).hom (pointSmallEtale s).fiber =
      f'.pointSmallEtaleFiberMapOfLift s t (e ▸ h) := by
  subst f'
  simp

/-- Pulling a geometric lift back along either path in a commutative square agrees under the
canonical comparison of the two iterated small étale pullbacks. These are the geometric component
equations in the proof of [Stacks, Tag 0959](https://stacks.math.columbia.edu/tag/0959). -/
theorem pointSmallEtaleFiberMapOfLift_commSq
    {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (w : f' ≫ g = g' ≫ f) (x' : Spec (.of Ω) ⟶ X') :
    (g.pointSmallEtaleFiberMapOfLift (x' ≫ f') (x' ≫ f' ≫ g) (Category.assoc _ _ _) ≫
          Functor.whiskerLeft g.smallEtaleBaseChange
            (f'.pointSmallEtaleFiberMapOfLift x' (x' ≫ f') rfl) ≫
          (Functor.associator _ _ _).inv) ≫
        Functor.whiskerRight (smallEtaleBaseChangeCommSq w).hom (pointSmallEtale x').fiber =
      f.pointSmallEtaleFiberMapOfLift (x' ≫ g') (x' ≫ f' ≫ g)
          ((Category.assoc _ _ _).trans (congrArg (x' ≫ ·) w.symm)) ≫
        Functor.whiskerLeft f.smallEtaleBaseChange
          (g'.pointSmallEtaleFiberMapOfLift x' (x' ≫ g') rfl) ≫
        (Functor.associator _ _ _).inv := by
  let y := x' ≫ f' ≫ g
  have h₁ : (x' ≫ f') ≫ g = y := Category.assoc _ _ _
  have h₂ : (x' ≫ g') ≫ f = y :=
    (Category.assoc _ _ _).trans (congrArg (x' ≫ ·) w.symm)
  have hfg : x' ≫ (f' ≫ g) = y := rfl
  rw [← pointSmallEtaleFiberMapOfLift_comp f' x' (x' ≫ f') g y rfl h₁,
    ← pointSmallEtaleFiberMapOfLift_comp g' x' (x' ≫ g') f y rfl h₂,
    smallEtaleBaseChangeCommSq_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  simp only [Functor.whiskerRight_comp, Category.assoc]
  let a := f'.smallEtaleBaseChangeComp g
  let Φ := (pointSmallEtale x').fiber
  have ha : Functor.whiskerRight a.hom Φ ≫ Functor.whiskerRight a.inv Φ = 𝟙 _ := by
    rw [← Functor.whiskerRight_comp, Iso.hom_inv_id, Functor.whiskerRight_id']
  rw [reassoc_of% ha]
  exact (reassoc_of% (pointSmallEtaleFiberMapOfLift_congr (f' ≫ g) x' y w hfg))
    (Functor.whiskerRight (g'.smallEtaleBaseChangeComp f).hom Φ)

end PointLift

end PointFiber

/-- **Stalk of an inverse image sheaf.** At a geometric point `s : Spec Ω ⟶ X`, the stalk of
`(f.smallEtalePullback A).obj F` identifies naturally with the stalk of `F` at `s ≫ f`. -/
noncomputable abbrev smallEtalePullbackCompSheafFiberIso
    (A : Type*) [Category* A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
    [(f.smallEtalePushforward A).IsRightAdjoint]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    f.smallEtalePullback A ⋙ (pointSmallEtale s).sheafFiber ≅
      (pointSmallEtale (s ≫ f)).sheafFiber :=
  (pointSmallEtale s).sheafPullbackCompSheafFiberIso
    f.smallEtaleBaseChange (f.pointSmallEtaleFiberCompIso s) A

/-- Inverse image of small étale sheaves preserves finite limits when `f.smallEtalePushforward A`
is a right adjoint and `A` is a concrete category with finite limits, `u`-products, `u`-small
colimits, and `AB5OfSize.{u, u}` whose forgetful functor reflects isomorphisms, preserves
`u`-small filtered colimits, and satisfies `HasSheafCompose` on `smallEtaleTopology X`. -/
instance preservesFiniteLimits_smallEtalePullback
    {A : Type*} [Category* A]
    [(f.smallEtalePushforward A).IsRightAdjoint]
    [HasFiniteLimits A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] [AB5OfSize.{u, u} A]
    {FA : A → A → Type*} {CD : A → Type u}
    [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)] :
    PreservesFiniteLimits (f.smallEtalePullback A) := by
  let p (x : X) : Spec (.of (SeparableClosure (X.residueField x))) ⟶ X :=
    (SpecToEquivOfField (SeparableClosure (X.residueField x)) _).invFun
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩
  have hΦ : JointlyReflectIsomorphisms fun x : X ↦ (pointSmallEtale (p x)).sheafFiber (A := A) :=
    ⟨fun φ h ↦
      have : ∀ Φ : (ObjectProperty.ofObj fun x : X ↦ pointSmallEtale (p x)).FullSubcategory,
          IsIso (Φ.obj.sheafFiber.map φ) := fun ⟨_, ⟨x⟩⟩ ↦ h x
      ((isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms A).isIso φ⟩
  exact f.smallEtaleBaseChange.preservesFiniteLimits_sheafPullback_of_jointlyReflectIsomorphisms.{u}
    (fun x ↦ pointSmallEtale (p x)) (fun x ↦ pointSmallEtale (p x ≫ f))
    (fun x ↦ f.pointSmallEtaleFiberCompIso (p x)) hΦ

end StalksAndExactness

end Hom

end AlgebraicGeometry.Scheme
