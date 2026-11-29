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
public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Point.Comap
public import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.CategoryTheory.Sites.Sheaf

/-!
# Direct and inverse image of sheaves on the small étale site

For a morphism of schemes `f : X ⟶ Y`, base change `f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale`
preserves finite limits and covering sieves, giving direct image `f.smallEtalePushforward A` and
(via the dense affine étale subsite `AffineEtale.Spec Y` when `A` has `u`-small limits/colimits and
weak sheafification) inverse image `f.smallEtalePullback A`:

* **Pseudofunctoriality**: `smallEtalePullbackId`, `smallEtalePullbackComp`,
  `smallEtalePullbackSquareIso`, `smallEtalePullbackCongr`, `smallEtalePullbackConstantSheafIso`
  (with naturality `smallEtalePullbackConstantSheafIso_hom_naturality`, `_inv_naturality`), and
  `yonedaCompSmallEtalePullbackIso`.
* **Étale morphism case**: for étale `j : X ⟶ Y`, `j.smallEtaleMap ⊣ j.smallEtaleBaseChange`
  yields `isRightAdjoint_smallEtalePushforward_of_etale`, `smallEtalePullbackIsoMapPushforward`,
  `smallEtalePullbackCompSectionsIso`, `yonedaCompSmallEtaleMapPushforwardIso`, and
  `AlgebraicGeometry.Scheme.Etale.smallEtalePullbackIsoOver`; restriction to `Over U` is
  therefore a left adjoint (`AlgebraicGeometry.Scheme.Etale.isLeftAdjoint_overPullback`).
* **Geometric stalks and exactness**: `smallEtalePullbackCompSheafFiberIso` identifies stalks at
  `s : Spec Ω ⟶ X` with stalks at `s ≫ f`, and `preservesFiniteLimits_smallEtalePullback` deduces
  left exactness from the conservative family of geometric points. For an étale monomorphism
  `j`, `smallEtaleMapCompFiberIso` identifies the fibre at `s ≫ j` of an étale `X`-scheme regarded
  over `Y` with its fibre at `s`.
* **Local evaluation**: `smallEtaleBaseChangeSelfDiag` is the diagonal section, and
  `evalUnitSelf` pulls a section of a sheaf over an étale `S`-scheme `u : U ⟶ S` back to the
  terminal object of `U.Etale`.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé VII, §3–4 and Exposé VIII, §3.
* The Stacks Project, [Tag 0400](https://stacks.math.columbia.edu/tag/0400).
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
  have := Functor.isEquivalence_of_isOneHypercoverDense.{u}
    (AffineEtale.Spec Y) (AffineEtale.topology Y) (smallEtaleTopology Y) A
  have := Functor.isContinuous_comp (AffineEtale.Spec Y) f.smallEtaleBaseChange
    (AffineEtale.topology Y) (smallEtaleTopology Y) (smallEtaleTopology X)
  have := Functor.isRightAdjoint_sheafPushforwardContinuous_of_essentiallySmall.{u}
    (AffineEtale.Spec Y ⋙ f.smallEtaleBaseChange) A (AffineEtale.topology Y) (smallEtaleTopology X)
  Functor.isRightAdjoint_sheafPushforwardContinuous_of_isEquivalence f.smallEtaleBaseChange A
    (smallEtaleTopology Y) (smallEtaleTopology X) (AffineEtale.topology Y) (AffineEtale.Spec Y)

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

/-- Naturality of `smallEtalePullbackConstantSheafIso.hom` in the constant value. -/
@[reassoc]
lemma smallEtalePullbackConstantSheafIso_hom_naturality (f : X ⟶ Y) (A : Type*) [Category* A]
    [HasWeakSheafify (smallEtaleTopology Y) A] [HasWeakSheafify (smallEtaleTopology X) A]
    [(f.smallEtalePushforward A).IsRightAdjoint] {M N : A} (φ : M ⟶ N) :
    (f.smallEtalePullback A).map ((constantSheaf (smallEtaleTopology Y) A).map φ) ≫
        (f.smallEtalePullbackConstantSheafIso A N).hom =
      (f.smallEtalePullbackConstantSheafIso A M).hom ≫
        (constantSheaf (smallEtaleTopology X) A).map φ := by
  simp only [Functor.sheafPullbackConstantSheafIso_hom]
  exact f.smallEtaleBaseChange.sheafPullbackConstantSheafHom_naturality A
    (smallEtaleTopology Y) (smallEtaleTopology X) φ

/-- Naturality of `smallEtalePullbackConstantSheafIso.inv` in the constant value. -/
@[reassoc]
lemma smallEtalePullbackConstantSheafIso_inv_naturality (f : X ⟶ Y) (A : Type*) [Category* A]
    [HasWeakSheafify (smallEtaleTopology Y) A] [HasWeakSheafify (smallEtaleTopology X) A]
    [(f.smallEtalePushforward A).IsRightAdjoint] {M N : A} (φ : M ⟶ N) :
    (constantSheaf (smallEtaleTopology X) A).map φ ≫
        (f.smallEtalePullbackConstantSheafIso A N).inv =
      (f.smallEtalePullbackConstantSheafIso A M).inv ≫
        (f.smallEtalePullback A).map ((constantSheaf (smallEtaleTopology Y) A).map φ) :=
  f.smallEtaleBaseChange.sheafPullbackConstantSheafIso_inv_naturality A
    (smallEtaleTopology Y) (smallEtaleTopology X) φ

/-- When `j : X ⟶ Y` is étale, `j.smallEtalePullback A` identifies naturally with sheaf
precomposition along `j.smallEtaleMap : X.Etale ⥤ Y.Etale`. -/
noncomputable abbrev smallEtalePullbackIsoMapPushforward (j : X ⟶ Y) [Etale j]
    (A : Type*) [Category* A] :
    j.smallEtalePullback A ≅
      j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X) (smallEtaleTopology Y) :=
  j.smallEtaleMapBaseChangeAdj.sheafPullbackIso A (smallEtaleTopology X) (smallEtaleTopology Y)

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

section EvalUnitSelf

/-- For an étale morphism `u : U ⟶ S`, the diagonal
`Etale.mk (𝟙 U) ⟶ u.smallEtaleBaseChange.obj (Etale.mk u)`. -/
noncomputable def smallEtaleBaseChangeSelfDiag {S U : Scheme.{u}} (u : U ⟶ S) [Etale u] :
    Etale.mk (𝟙 U) ⟶ u.smallEtaleBaseChange.obj (Etale.mk u) :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 U) (𝟙 U) rfl) (pullback.lift_snd _ _ _)

/-- On underlying schemes, `u.smallEtaleBaseChangeSelfDiag` is the diagonal `pullback.lift (𝟙 U)
(𝟙 U) rfl`. -/
lemma smallEtaleBaseChangeSelfDiag_left {S U : Scheme.{u}} (u : U ⟶ S) [Etale u] :
    u.smallEtaleBaseChangeSelfDiag.left = pullback.lift (𝟙 U) (𝟙 U) rfl :=
  (rfl)

/-- Composing `u.smallEtaleBaseChangeSelfDiag` with the first pullback projection gives `𝟙 U`. -/
@[simp]
lemma smallEtaleBaseChangeSelfDiag_left_fst {S U : Scheme.{u}} (u : U ⟶ S) [Etale u] :
    u.smallEtaleBaseChangeSelfDiag.left ≫ pullback.fst u u = 𝟙 U :=
  pullback.lift_fst _ _ _

/-- Reassociated form of `smallEtaleBaseChangeSelfDiag_left_fst`. -/
@[simp]
lemma smallEtaleBaseChangeSelfDiag_left_fst_assoc {S U : Scheme.{u}} (u : U ⟶ S) [Etale u]
    {Z : Scheme.{u}} (h : U ⟶ Z) :
    u.smallEtaleBaseChangeSelfDiag.left ≫ pullback.fst u u ≫ h = h :=
  (Category.assoc _ _ _).symm.trans
    ((eq_whisker (smallEtaleBaseChangeSelfDiag_left_fst u) h).trans (Category.id_comp h))

/-- Composing `u.smallEtaleBaseChangeSelfDiag` with the second pullback projection gives `𝟙 U`. -/
@[simp]
lemma smallEtaleBaseChangeSelfDiag_left_snd {S U : Scheme.{u}} (u : U ⟶ S) [Etale u] :
    u.smallEtaleBaseChangeSelfDiag.left ≫ pullback.snd u u = 𝟙 U :=
  pullback.lift_snd _ _ _

/-- Reassociated form of `smallEtaleBaseChangeSelfDiag_left_snd`. -/
@[simp]
lemma smallEtaleBaseChangeSelfDiag_left_snd_assoc {S U : Scheme.{u}} (u : U ⟶ S) [Etale u]
    {Z : Scheme.{u}} (h : U ⟶ Z) :
    u.smallEtaleBaseChangeSelfDiag.left ≫ pullback.snd u u ≫ h = h :=
  (Category.assoc _ _ _).symm.trans
    ((eq_whisker (smallEtaleBaseChangeSelfDiag_left_snd u) h).trans (Category.id_comp h))

/-- Pulling a section of `F` over `Etale.mk u` back to the terminal object `Etale.mk (𝟙 U)` of
`U.Etale` along the adjunction unit and the diagonal `u.smallEtaleBaseChangeSelfDiag`. -/
noncomputable def evalUnitSelf {S U : Scheme.{u}} (u : U ⟶ S) [Etale u]
    {A : Type*} [Category* A] (F : Sheaf (smallEtaleTopology S) A) :
    F.obj.obj (Opposite.op (Etale.mk u)) ⟶
      ((u.smallEtalePullback A).obj F).obj.obj (Opposite.op (Etale.mk (𝟙 U))) :=
  ((u.smallEtaleAdjunction A).unit.app F).hom.app (Opposite.op (Etale.mk u)) ≫
    ((u.smallEtalePullback A).obj F).obj.map (u.smallEtaleBaseChangeSelfDiag).op

/-- `evalUnitSelf` is natural in the sheaf `F`. -/
@[reassoc]
lemma evalUnitSelf_naturality {S U : Scheme.{u}} (u : U ⟶ S) [Etale u]
    {A : Type*} [Category* A] {F G : Sheaf (smallEtaleTopology S) A} (φ : F ⟶ G) :
    φ.hom.app (Opposite.op (Etale.mk u)) ≫ u.evalUnitSelf G =
      u.evalUnitSelf F ≫
        ((u.smallEtalePullback A).map φ).hom.app (Opposite.op (Etale.mk (𝟙 U))) := by
  have h₁ := NatTrans.congr_app
    (congrArg (·.hom) ((u.smallEtaleAdjunction A).unit.naturality φ))
    (Opposite.op (Etale.mk u))
  have h₂ := ((u.smallEtalePullback A).map φ).hom.naturality (u.smallEtaleBaseChangeSelfDiag).op
  exact (Category.assoc _ _ _).symm.trans <|
    (eq_whisker h₁ _).trans <|
    (Category.assoc _ _ _).trans <|
    (whisker_eq _ h₂.symm).trans (Category.assoc _ _ _).symm

/-- On a constant sheaf, `evalUnitSelf` sends the canonical section over `Etale.mk u` to the
canonical section over `Etale.mk (𝟙 U)` transported by `smallEtalePullbackConstantSheafIso`. -/
@[reassoc]
lemma toSheafify_comp_evalUnitSelf {S U : Scheme.{u}} (u : U ⟶ S) [Etale u]
    (A : Type*) [Category* A] [HasWeakSheafify (smallEtaleTopology S) A]
    [HasWeakSheafify (smallEtaleTopology U) A] (M : A) :
    (toSheafify (smallEtaleTopology S) ((Functor.const S.Etaleᵒᵖ).obj M)).app
        (Opposite.op (Etale.mk u)) ≫
        u.evalUnitSelf ((constantSheaf (smallEtaleTopology S) A).obj M) =
      (toSheafify (smallEtaleTopology U) ((Functor.const U.Etaleᵒᵖ).obj M)).app
          (Opposite.op (Etale.mk (𝟙 U))) ≫
        (u.smallEtalePullbackConstantSheafIso A M).inv.hom.app
          (Opposite.op (Etale.mk (𝟙 U))) := by
  have hw := NatTrans.congr_app
    (u.smallEtaleBaseChange.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv
      A (smallEtaleTopology S) (smallEtaleTopology U) M) (Opposite.op (Etale.mk u))
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app] at hw
  have hnat := ((u.smallEtalePullbackConstantSheafIso A M).inv.hom.naturality
    (u.smallEtaleBaseChangeSelfDiag).op).symm
  have hrest := toSheafify_app_const_comp_map (smallEtaleTopology U) M
    (u.smallEtaleBaseChangeSelfDiag).op
  exact (Category.assoc _ _ _).symm.trans <|
    (eq_whisker hw.symm _).trans <|
    (Category.assoc _ _ _).trans <|
    (whisker_eq _ hnat).trans <|
    (Category.assoc _ _ _).symm.trans (eq_whisker hrest _)

/-- If `φ : F ⟶ const N` sends a section `s` over `Etale.mk u` to the constant section `n`, then
`u^* φ` composed with `smallEtalePullbackConstantSheafIso.hom` sends `u.evalUnitSelf F s` to the
constant section `n` over `Etale.mk (𝟙 U)`. -/
lemma smallEtalePullback_map_comp_constantSheafIso_evalUnitSelf {S U : Scheme.{u}}
    (u : U ⟶ S) [Etale u] {A : Type*} [Category* A]
    [HasWeakSheafify (smallEtaleTopology S) A] [HasWeakSheafify (smallEtaleTopology U) A]
    {FA : A → A → Type*} {CD : A → Type*} [∀ X Y, FunLike (FA X Y) (CD X) (CD Y)]
    [ConcreteCategory A FA]
    {F : Sheaf (smallEtaleTopology S) A} {N : A}
    (φ : F ⟶ (constantSheaf (smallEtaleTopology S) A).obj N)
    {s : ToType (F.obj.obj (Opposite.op (Etale.mk u)))} {n : ToType N}
    (h : φ.hom.app (Opposite.op (Etale.mk u)) s =
      (toSheafify (smallEtaleTopology S) ((Functor.const S.Etaleᵒᵖ).obj N)).app
        (Opposite.op (Etale.mk u)) n) :
    (((u.smallEtalePullback A).map φ ≫
        (u.smallEtalePullbackConstantSheafIso A N).hom).hom.app
          (Opposite.op (Etale.mk (𝟙 U)))) (u.evalUnitSelf F s) =
      (toSheafify (smallEtaleTopology U) ((Functor.const U.Etaleᵒᵖ).obj N)).app
        (Opposite.op (Etale.mk (𝟙 U))) n := by
  have he := congrArg (u.evalUnitSelf ((constantSheaf (smallEtaleTopology S) A).obj N)) h
  have hl := ConcreteCategory.congr_hom (u.evalUnitSelf_naturality φ) s
  have hr := ConcreteCategory.congr_hom (u.toSheafify_comp_evalUnitSelf A N) n
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hl hr
  have he' := congrArg
    ((u.smallEtalePullbackConstantSheafIso A N).hom.hom.app (Opposite.op (Etale.mk (𝟙 U))))
    (hl.symm.trans (he.trans hr))
  rw [Sheaf.inv_hom_id_hom_app_apply] at he'
  simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] using he'

end EvalUnitSelf

end Hom

namespace Etale

variable {S : Scheme.{u}} (U : S.Etale) (A : Type*) [Category* A]

instance isRightAdjoint_hom_smallEtalePushforward :
    (U.hom.smallEtalePushforward A).IsRightAdjoint :=
  Hom.isRightAdjoint_smallEtalePushforward_of_etale (U.hom : U.left ⟶ S) A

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
