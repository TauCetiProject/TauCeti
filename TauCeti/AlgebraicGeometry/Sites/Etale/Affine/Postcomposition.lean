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
-- Exposed so `((affineEtalePost f).obj U).obj` reduces to `f.smallEtaleMap.obj U.obj` in
-- dependent morphism types.
@[expose]
noncomputable def affineEtalePost : X.AffineEtaleSource ⥤ Y.AffineEtaleSource :=
  Y.affineEtaleSource.lift (X.affineEtaleSource.ι ⋙ f.smallEtaleMap) (fun U ↦ U.property)

/-- Postcomposition sends an affine source to its small étale postcomposition. -/
@[simp]
theorem affineEtalePost_obj_obj (U : X.AffineEtaleSource) :
    ((affineEtalePost f).obj U).obj = f.smallEtaleMap.obj U.obj := (rfl)

/-- Postcomposition preserves the underlying morphism of affine sources. -/
@[simp]
theorem affineEtalePost_map_left {U V : X.AffineEtaleSource} (p : U ⟶ V) :
    ((affineEtalePost f).map p).hom.left = p.hom.left := (rfl)

private noncomputable def restrictPostAdjunction
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι) :
    affineEtalePost f ⊣ R :=
  f.smallEtaleMapBaseChangeAdj.restrictFullyFaithful
    X.affineEtaleSource.fullyFaithfulι Y.affineEtaleSource.fullyFaithfulι (Iso.refl _) e

private theorem restrictPostAdjunction_unit_app_left
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι)
    (U : X.AffineEtaleSource) :
    ((restrictPostAdjunction f e).unit.app U).hom.left =
      (f.smallEtaleMapBaseChangeAdj.unit.app U.obj).left ≫
        (e.hom.app ((affineEtalePost f).obj U)).left := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app
    f.smallEtaleMapBaseChangeAdj X.affineEtaleSource.fullyFaithfulι
    Y.affineEtaleSource.fullyFaithfulι (L := affineEtalePost f) (Iso.refl _) e U
  rw [Iso.refl_hom, NatTrans.id_app] at h
  -- The identity lives over `ι ⋙ smallEtaleMap` but is typed over `affineEtalePost f ⋙ ι`;
  -- matching the two needs unfolding `affineEtalePost`, which `rw` does not do.
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact congrArg (·.left) h

private theorem restrictPostAdjunction_counit_app_left
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι)
    (U : Y.AffineEtaleSource) :
    ((restrictPostAdjunction f e).counit.app U).hom.left =
      (e.inv.app U).left ≫ pullback.fst U.obj.hom f := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app
    f.smallEtaleMapBaseChangeAdj X.affineEtaleSource.fullyFaithfulι
    Y.affineEtaleSource.fullyFaithfulι (L := affineEtalePost f) (Iso.refl _) e U
  rw [Iso.refl_inv, NatTrans.id_app] at h
  -- As for the unit, the identity is typed over `affineEtalePost f ⋙ ι`.
  erw [Category.id_comp] at h
  rw [← f.smallEtaleMapBaseChangeAdj_counit_app_left]
  exact congrArg (·.left) h

/-- The unit followed by the comparison and first projection is the identity, by the
triangle identity and the counit formula. -/
private theorem restrictPostAdjunction_unit_app_left_fst
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι)
    (U : X.AffineEtaleSource) :
    ((restrictPostAdjunction f e).unit.app U).hom.left ≫
      (e.inv.app ((affineEtalePost f).obj U)).left ≫
        pullback.fst ((affineEtalePost f).obj U).obj.hom f = 𝟙 U.obj.left := by
  rw [← restrictPostAdjunction_counit_app_left]
  exact congrArg (·.hom.left) ((restrictPostAdjunction f e).left_triangle_components U)

section Adjunction

variable [IsAffineHom f]

/-- The étale postcomposition and base-change adjunction restricts to affine sources. -/
noncomputable def affineEtalePostAdjunction :
    affineEtalePost f ⊣ f.affineEtaleSourceBaseChange :=
  restrictPostAdjunction f f.affineEtaleSourceBaseChangeCompιIso.symm

/-- The included unit is the small étale unit followed by the base-change comparison. -/
@[reassoc]
theorem affineEtalePostAdjunction_unit_app_left (U : X.AffineEtaleSource) :
    ((affineEtalePostAdjunction f).unit.app U).hom.left =
      (f.smallEtaleMapBaseChangeAdj.unit.app U.obj).left ≫
        (f.affineEtaleSourceBaseChangeCompιIso.inv.app ((affineEtalePost f).obj U)).left :=
  restrictPostAdjunction_unit_app_left f _ U

/-- The counit is the first pullback projection after the base-change comparison. -/
@[simp]
theorem affineEtalePostAdjunction_counit_app_left (U : Y.AffineEtaleSource) :
    ((affineEtalePostAdjunction f).counit.app U).hom.left =
      (f.affineEtaleSourceBaseChangeCompιIso.hom.app U).left ≫ pullback.fst U.obj.hom f :=
  restrictPostAdjunction_counit_app_left f _ U

/-- The unit followed by the comparison and first pullback projection is the identity. -/
@[simp]
theorem affineEtalePostAdjunction_unit_app_left_fst (U : X.AffineEtaleSource) :
    ((affineEtalePostAdjunction f).unit.app U).hom.left ≫
      (f.affineEtaleSourceBaseChangeCompιIso.hom.app ((affineEtalePost f).obj U)).left ≫
        pullback.fst ((affineEtalePost f).obj U).obj.hom f = 𝟙 U.obj.left :=
  restrictPostAdjunction_unit_app_left_fst f _ U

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

section LeftExtension

variable [IsAffineHom f] {A : Type*} [Category* A]

/-- The plain presheaf pullback along an affine étale morphism has a pointwise Kan
presentation by étale postcomposition. -/
noncomputable abbrev affineEtalePostLeftExtension (P : Y.AffineEtaleSourceᵒᵖ ⥤ A) :
    Functor.LeftExtension f.affineEtaleSourceBaseChange.op P :=
  Adjunction.leftExtension (affineEtalePostAdjunction f).op P

/-- The postcomposition presentation is a pointwise left Kan extension. -/
noncomputable def affineEtalePostLeftExtensionIsPointwise (P : Y.AffineEtaleSourceᵒᵖ ⥤ A) :
    (affineEtalePostLeftExtension f P).IsPointwiseLeftKanExtension :=
  Adjunction.leftExtensionIsPointwise (affineEtalePostAdjunction f).op P

/-- Along an affine étale morphism the pointwise Kan extension of any affine-source sheaf
already satisfies the sheaf condition. -/
theorem isSheaf_affineEtalePostLeftExtension_of_isSheaf (P : Y.AffineEtaleSourceᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf Y.affineEtaleSourceTopology P) :
    Presheaf.IsSheaf X.affineEtaleSourceTopology (affineEtalePostLeftExtension f P).right := by
  rw [Adjunction.leftExtension_right]
  exact (affineEtalePost f).op_comp_isSheaf_of_isSheaf _ _ _ hP

/-- For an affine étale morphism, the pointwise presheaf pullback of a small étale sheaf
is already a sheaf on the affine-source site. -/
theorem isSheaf_affineEtalePostLeftExtension (F : Sheaf Y.smallEtaleTopology A) :
    Presheaf.IsSheaf X.affineEtaleSourceTopology
      (affineEtalePostLeftExtension f (Y.affineEtaleSource.ι.op ⋙ F.obj)).right :=
  isSheaf_affineEtalePostLeftExtension_of_isSheaf f _
    (Y.affineEtaleSource.ι.op_comp_isSheaf _ _ F)

end LeftExtension

section Stages

variable {X Y : AffineScheme.{u}} (f : X ⟶ Y) [Etale (AffineScheme.forgetToScheme.map f)]

/-- The restricted adjunction over affine bases, with the stage pseudofunctor's map as its
right adjoint. Its left Kan extension `Adjunction.leftExtension` presents stage pullback. -/
-- The comparison is `Iso.refl`: the pseudofunctor's map unfolds through the abbreviations
-- `affineEtalePseudofunctor` and `smallEtaleOnAffinePseudofunctor` to the lift of
-- `ι ⋙ smallEtaleBaseChange`, as `affineEtalePseudofunctor_map_toFunctor` records by `rfl`.
-- `affineEtaleSourceBaseChange` is not exposed, so the adjunction is restricted directly
-- rather than transported from `affineEtalePostAdjunction`.
noncomputable def affineEtalePostStageAdjunction :
    affineEtalePost (AffineScheme.forgetToScheme.map f) ⊣
      (affineEtalePseudofunctor.map f.op.toLoc).toFunctor :=
  restrictPostAdjunction (AffineScheme.forgetToScheme.map f) (Iso.refl _)

/-- The included affine-stage unit is the small étale unit. -/
@[reassoc]
theorem affineEtalePostStageAdjunction_unit_app_left (U : X.obj.AffineEtaleSource) :
    ((affineEtalePostStageAdjunction f).unit.app U).hom.left =
      ((AffineScheme.forgetToScheme.map f).smallEtaleMapBaseChangeAdj.unit.app U.obj).left := by
  have h := restrictPostAdjunction_unit_app_left (AffineScheme.forgetToScheme.map f)
    (R := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor) (Iso.refl _) U
  rw [Iso.refl_hom, NatTrans.id_app] at h
  -- The identity is typed over `(affineEtalePseudofunctor.map f.op.toLoc).toFunctor ⋙ ι`,
  -- which `rw` does not unfold to the small étale base change.
  erw [Scheme.Etale.id_left, Category.comp_id] at h
  exact h

/-- The affine-stage counit is the first pullback projection. -/
@[simp]
theorem affineEtalePostStageAdjunction_counit_app_left (U : Y.obj.AffineEtaleSource) :
    ((affineEtalePostStageAdjunction f).counit.app U).hom.left =
      pullback.fst U.obj.hom (AffineScheme.forgetToScheme.map f) := by
  have h := restrictPostAdjunction_counit_app_left (AffineScheme.forgetToScheme.map f)
    (R := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor) (Iso.refl _) U
  rw [Iso.refl_inv] at h
  -- As for the unit, the identity is typed over the pseudofunctor's map followed by `ι`.
  erw [NatTrans.id_app, Scheme.Etale.id_left, Category.id_comp] at h
  exact h

/-- Following the affine-stage unit by the first pullback projection is the identity. -/
@[simp]
theorem affineEtalePostStageAdjunction_unit_app_left_fst (U : X.obj.AffineEtaleSource) :
    ((affineEtalePostStageAdjunction f).unit.app U).hom.left ≫
      pullback.fst ((affineEtalePost (AffineScheme.forgetToScheme.map f)).obj U).obj.hom
        (AffineScheme.forgetToScheme.map f) = 𝟙 U.obj.left := by
  have h := restrictPostAdjunction_unit_app_left_fst (AffineScheme.forgetToScheme.map f)
    (R := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor) (Iso.refl _) U
  rw [Iso.refl_inv, NatTrans.id_app] at h
  -- As for the counit, the identity is typed over the pseudofunctor's map followed by `ι`.
  erw [Scheme.Etale.id_left, Category.id_comp] at h
  exact h

end Stages

end TauCeti.AlgebraicGeometry.Scheme
