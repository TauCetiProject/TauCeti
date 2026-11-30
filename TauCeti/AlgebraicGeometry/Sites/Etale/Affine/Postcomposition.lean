/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.SourceTopology
public import TauCeti.CategoryTheory.Functor.KanExtension.PointwiseAdjunction

import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Sites.Equivalence
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# Étale postcomposition on affine-source sites

Étale postcomposition preserves affine sources. Base change preserves them when the
transition is affine. The restricted adjunction computes pointwise presheaf pullback, and
the resulting presheaf is a sheaf when applied to a small étale sheaf.

## References

* The Stacks Project, [Section 59.34](https://stacks.math.columbia.edu/tag/04I0), for the
  small étale base-change functor, and [Theorem 59.51.3](https://stacks.math.columbia.edu/tag/09YQ),
  for the reduction to affine objects in the continuity argument.
-/

public section

open CategoryTheory Limits Bicategory Opposite

namespace TauCeti.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]

/-- Postcomposition with an étale morphism on the affine-source sites. -/
noncomputable abbrev affineEtalePost : X.AffineEtaleSource ⥤ Y.AffineEtaleSource :=
  Y.affineEtaleSource.lift (X.affineEtaleSource.ι ⋙ f.smallEtaleMap) (fun U ↦ U.property)

/-- Inclusion commutes with étale postcomposition. -/
noncomputable def affineEtalePostCompιIso :
    affineEtalePost f ⋙ Y.affineEtaleSource.ι ≅ X.affineEtaleSource.ι ⋙ f.smallEtaleMap :=
  Y.affineEtaleSource.liftCompιIso _ _

/-- Postcomposition preserves the underlying morphism of affine sources. -/
@[simp]
theorem affineEtalePost_map_left {U V : X.AffineEtaleSource} (p : U ⟶ V) :
    HEq ((affineEtalePost f).map p).hom.left p.hom.left := by
  apply heq_of_eq
  exact f.smallEtaleMap_map_left p.hom

private noncomputable def restrictPostAdjunction
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι) :
    affineEtalePost f ⊣ R :=
  f.smallEtaleMapBaseChangeAdj.restrictFullyFaithful
    X.affineEtaleSource.fullyFaithfulι Y.affineEtaleSource.fullyFaithfulι (Iso.refl _) e

private theorem restrictPostAdjunction_inclusion
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι) :
    (∀ U : X.AffineEtaleSource,
      X.affineEtaleSource.ι.map ((restrictPostAdjunction f e).unit.app U) =
        f.smallEtaleMapBaseChangeAdj.unit.app U.obj ≫ e.hom.app ((affineEtalePost f).obj U)) ∧
    (∀ U : Y.AffineEtaleSource,
      Y.affineEtaleSource.ι.map ((restrictPostAdjunction f e).counit.app U) =
        f.smallEtaleMap.map (e.inv.app U) ≫ f.smallEtaleMapBaseChangeAdj.counit.app U.obj) := by
  constructor <;> intro U
  · refine (Adjunction.map_restrictFullyFaithful_unit_app f.smallEtaleMapBaseChangeAdj
      X.affineEtaleSource.fullyFaithfulι Y.affineEtaleSource.fullyFaithfulι
      (L := affineEtalePost f) (Iso.refl _) e U).trans ?_
    let V := f.smallEtaleMap.obj U.obj
    let q := f.smallEtaleMapBaseChangeAdj.unit.app U.obj
    let k := e.hom.app ((affineEtalePost f).obj U)
    exact (congrArg (fun m ↦ q ≫ m ≫ k) (f.smallEtaleBaseChange.map_id V)).trans
      (congrArg (q ≫ ·) (Category.id_comp k))
  · refine (Adjunction.map_restrictFullyFaithful_counit_app f.smallEtaleMapBaseChangeAdj
      X.affineEtaleSource.fullyFaithfulι Y.affineEtaleSource.fullyFaithfulι
      (L := affineEtalePost f) (Iso.refl _) e U).trans ?_
    exact Category.id_comp _

section Adjunction

variable [IsAffineHom f]

/-- The étale postcomposition and base-change adjunction restricts to affine sources. -/
noncomputable def affineEtalePostAdjunction :
    affineEtalePost f ⊣ f.affineEtaleSourceBaseChange :=
  restrictPostAdjunction f f.affineEtaleSourceBaseChangeCompιIso.symm

/-- The included unit is the small étale unit followed by the base-change comparison. -/
theorem affineEtalePostAdjunction_unit_app_left (U : X.AffineEtaleSource) :
    ((affineEtalePostAdjunction f).unit.app U).hom.left =
      (f.smallEtaleMapBaseChangeAdj.unit.app U.obj).left ≫
        (f.affineEtaleSourceBaseChangeCompιIso.inv.app ((affineEtalePost f).obj U)).left := by
  exact congrArg (fun a ↦ a.left)
    ((restrictPostAdjunction_inclusion f f.affineEtaleSourceBaseChangeCompιIso.symm).1 U)

/-- The counit is the first pullback projection after the base-change comparison. -/
@[simp]
theorem affineEtalePostAdjunction_counit_app_left (U : Y.AffineEtaleSource) :
    ((affineEtalePostAdjunction f).counit.app U).hom.left =
      (f.affineEtaleSourceBaseChangeCompιIso.hom.app U).left ≫ pullback.fst U.obj.hom f := by
  have h := congrArg (fun a ↦ a.left)
    ((restrictPostAdjunction_inclusion f f.affineEtaleSourceBaseChangeCompιIso.symm).2 U)
  let k := f.affineEtaleSourceBaseChangeCompιIso.hom.app U
  let q := f.smallEtaleMapBaseChangeAdj.counit.app U.obj
  exact h.trans <| (congrArg (· ≫ q.left) (f.smallEtaleMap_map_left k)).trans
    (congrArg (k.left ≫ ·) (f.smallEtaleMapBaseChangeAdj_counit_app_left U.obj))

/-- The unit followed by the comparison and first pullback projection is the identity. -/
@[simp]
theorem affineEtalePostAdjunction_unit_app_left_fst (U : X.AffineEtaleSource) :
    ((affineEtalePostAdjunction f).unit.app U).hom.left ≫
      (f.affineEtaleSourceBaseChangeCompιIso.hom.app ((affineEtalePost f).obj U)).left ≫
        pullback.fst (f.smallEtaleMap.obj U.obj).hom f = 𝟙 U.obj.left := by
  let V := (affineEtalePost f).obj U
  let e := f.affineEtaleSourceBaseChangeCompιIso.app V
  have he : e.inv.left ≫ e.hom.left = 𝟙 _ :=
    congrArg (fun k ↦ k.left) e.inv_hom_id
  let q := (f.smallEtaleMapBaseChangeAdj.unit.app U.obj).left
  have hq : q ≫ pullback.fst (f.smallEtaleMap.obj U.obj).hom f = 𝟙 U.obj.left :=
    (congrArg (· ≫ pullback.fst (f.smallEtaleMap.obj U.obj).hom f)
      (f.smallEtaleMapBaseChangeAdj_unit_app_left U.obj)).trans (pullback.lift_fst _ _ _)
  let pr := pullback.fst (f.smallEtaleMap.obj U.obj).hom f
  have hassoc : (q ≫ e.inv.left) ≫ e.hom.left ≫ pr =
      q ≫ (e.inv.left ≫ e.hom.left) ≫ pr :=
    (Category.assoc q e.inv.left (e.hom.left ≫ pr)).trans
      (congrArg (q ≫ ·) (Category.assoc e.inv.left e.hom.left pr).symm)
  exact (congrArg (· ≫ e.hom.left ≫ pr) (affineEtalePostAdjunction_unit_app_left f U)).trans <|
    hassoc.trans <| (congrArg (fun k ↦ q ≫ k ≫ pr) he).trans <|
      (congrArg (q ≫ ·) (Category.id_comp pr)).trans hq

end Adjunction

/-- Restriction of a small étale sheaf along étale postcomposition is a sheaf on
the affine-source site of the domain. -/
theorem isSheaf_affineEtalePost_comp {A : Type*} [Category* A]
    (F : Sheaf Y.smallEtaleTopology A) :
    Presheaf.IsSheaf X.affineEtaleSourceTopology
      ((affineEtalePost f).op ⋙ Y.affineEtaleSource.ι.op ⋙ F.obj) := by
  have hG : Presheaf.IsSheaf X.smallEtaleTopology (f.smallEtaleMap.op ⋙ F.obj) :=
    f.smallEtaleMap.op_comp_isSheaf X.smallEtaleTopology Y.smallEtaleTopology F
  exact X.affineEtaleSource.ι.op_comp_isSheaf_of_isSheaf _ _ _ hG

/-- Étale postcomposition is continuous for the affine-source topologies. -/
instance affineEtalePost_isContinuous : (affineEtalePost f).IsContinuous
    X.affineEtaleSourceTopology Y.affineEtaleSourceTopology where
  op_comp_isSheaf_of_types G := by
    let e := Functor.IsDenseSubsite.sheafEquiv Y.affineEtaleSourceTopology
      Y.smallEtaleTopology Y.affineEtaleSource.ι (Type (u + 1))
    let F := e.functor.obj G
    have h := isSheaf_affineEtalePost_comp f F
    let φ := (sheafToPresheaf Y.affineEtaleSourceTopology _).mapIso (e.unitIso.app G)
    exact (isSheaf_iff_isSheaf_of_type _ _).mp <|
      (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (affineEtalePost f).op φ)).mpr h

section Stages

variable {X Y : AffineScheme.{u}} (f : X ⟶ Y) [Etale (AffineScheme.forgetToScheme.map f)]

/-- The restricted adjunction over affine bases for the stage pseudofunctor. -/
noncomputable def affineEtalePostStageAdjunction :
    affineEtalePost (AffineScheme.forgetToScheme.map f) ⊣
      (affineEtalePseudofunctor.map f.op.toLoc).toFunctor :=
  restrictPostAdjunction (AffineScheme.forgetToScheme.map f) (Iso.refl _)

/-- Following the affine-stage unit by the first pullback projection is the identity. -/
@[simp]
theorem affineEtalePostStageAdjunction_unit_app_left_fst (U : X.obj.AffineEtaleSource) :
    ((affineEtalePostStageAdjunction f).unit.app U).hom.left ≫
      pullback.fst ((affineEtalePost (AffineScheme.forgetToScheme.map f)).obj U).obj.hom
        (AffineScheme.forgetToScheme.map f) = 𝟙 U.obj.left := by
  let g := AffineScheme.forgetToScheme.map f
  have h := (restrictPostAdjunction_inclusion g (R :=
    (affineEtalePseudofunctor.map f.op.toLoc).toFunctor) (Iso.refl _)).1 U
  have hu : ((affineEtalePostStageAdjunction f).unit.app U).hom.left =
      (g.smallEtaleMapBaseChangeAdj.unit.app U.obj).left := by
    exact congrArg (fun a ↦ a.left) (h.trans (Category.comp_id _))
  let pr := pullback.fst (g.smallEtaleMap.obj U.obj).hom g
  exact (congrArg (· ≫ pr) hu).trans <|
    (congrArg (· ≫ pr) (g.smallEtaleMapBaseChangeAdj_unit_app_left U.obj)).trans
      (pullback.lift_fst _ _ _)

/-- The plain presheaf pullback along an étale arrow between affine schemes has a
pointwise Kan presentation by étale postcomposition. -/
noncomputable abbrev affineEtalePostLeftExtension {A : Type*} [Category* A]
    (P : Y.obj.AffineEtaleSourceᵒᵖ ⥤ A) :
    Functor.LeftExtension (affineEtalePseudofunctor.map f.op.toLoc).toFunctor.op P :=
  Adjunction.leftExtension (affineEtalePostStageAdjunction f).op P

/-- The affine-stage presentation is a pointwise left Kan extension. -/
noncomputable def affineEtalePostLeftExtensionIsPointwise {A : Type*} [Category* A]
    (P : Y.obj.AffineEtaleSourceᵒᵖ ⥤ A) :
    (affineEtalePostLeftExtension f P).IsPointwiseLeftKanExtension :=
  Adjunction.leftExtensionIsPointwise (affineEtalePostStageAdjunction f).op P

/-- Each evaluation of this stage presentation is a pointwise left Kan extension. -/
noncomputable def affineEtalePostLeftExtensionIsPointwiseAt {A : Type*} [Category* A]
    (P : Y.obj.AffineEtaleSourceᵒᵖ ⥤ A) (W : X.obj.AffineEtaleSourceᵒᵖ) :
    (affineEtalePostLeftExtension f P).IsPointwiseLeftKanExtensionAt W :=
  affineEtalePostLeftExtensionIsPointwise f P W

/-- Along an étale transition the pointwise Kan extension of any affine-source sheaf
already satisfies the sheaf condition. -/
theorem isSheaf_affineEtalePostLeftExtension_of_isSheaf {A : Type*} [Category* A]
    (P : Y.obj.AffineEtaleSourceᵒᵖ ⥤ A) (hP : Presheaf.IsSheaf Y.obj.affineEtaleSourceTopology P) :
    Presheaf.IsSheaf X.obj.affineEtaleSourceTopology (affineEtalePostLeftExtension f P).right := by
  let g := AffineScheme.forgetToScheme.map f
  let : (affineEtalePost g).IsContinuous X.obj.affineEtaleSourceTopology
    Y.obj.affineEtaleSourceTopology := affineEtalePost_isContinuous g
  exact (congrArg (Presheaf.IsSheaf X.obj.affineEtaleSourceTopology)
    (Adjunction.leftExtension_right (affineEtalePostStageAdjunction f).op P)).mpr
      ((affineEtalePost g).op_comp_isSheaf_of_isSheaf _ _ _ hP)

/-- For an étale transition, the pointwise presheaf pullback of a small étale sheaf
is already a sheaf on the affine-source site. -/
theorem isSheaf_affineEtalePostLeftExtension {A : Type*} [Category* A]
    (F : Sheaf Y.obj.smallEtaleTopology A) :
    Presheaf.IsSheaf X.obj.affineEtaleSourceTopology
      (affineEtalePostLeftExtension f (Y.obj.affineEtaleSource.ι.op ⋙ F.obj)).right :=
  isSheaf_affineEtalePostLeftExtension_of_isSheaf f _
    (Y.obj.affineEtaleSource.ι.op_comp_isSheaf _ _ F)

end Stages

end TauCeti.AlgebraicGeometry.Scheme
