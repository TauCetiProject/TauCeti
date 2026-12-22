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

Étale postcomposition `Scheme.Hom.affineEtaleSourceMap` preserves affine sources and is
continuous for the affine-source topologies. Along an affine étale morphism it is left adjoint
to the affine-source base change `Scheme.Hom.affineEtaleSourceBaseChange` from
`TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Pseudofunctor`. Applying
`Adjunction.leftExtensionIsPointwise` to the opposite of this adjunction presents presheaf
pullback as a pointwise left Kan extension, and the result is a sheaf when applied to an
affine-source sheaf. Over affine bases, `affineEtaleSourceMapStageAdjunction` is the same
adjunction with the stage pseudofunctor's map as its right adjoint, together with its unit and
counit formulas.

## References

* The Stacks Project, [Section 59.34](https://stacks.math.columbia.edu/tag/04I0), for the
  small étale base-change functor, and [Theorem 59.51.3](https://stacks.math.columbia.edu/tag/09YQ),
  for the reduction to affine objects in the continuity argument.
-/

public section

open CategoryTheory Limits Bicategory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]

/-- Postcomposition with an étale morphism on the affine-source sites. -/
-- Exposed so `((affineEtaleSourceMap f).obj U).obj` reduces to `f.smallEtaleMap.obj U.obj` in
-- dependent morphism types.
@[expose]
noncomputable def affineEtaleSourceMap : X.AffineEtaleSource ⥤ Y.AffineEtaleSource :=
  Y.affineEtaleSource.lift (X.affineEtaleSource.ι ⋙ f.smallEtaleMap) (fun U ↦ U.property)

/-- Postcomposition sends an affine source to its small étale postcomposition. -/
@[simp]
theorem affineEtaleSourceMap_obj_obj (U : X.AffineEtaleSource) :
    ((affineEtaleSourceMap f).obj U).obj = f.smallEtaleMap.obj U.obj := (rfl)

/-- Postcomposition preserves the underlying morphism of affine sources. -/
@[simp]
theorem affineEtaleSourceMap_map_left {U V : X.AffineEtaleSource} (p : U ⟶ V) :
    ((affineEtaleSourceMap f).map p).hom.left = p.hom.left := (rfl)

private noncomputable def restrictMapAdjunction
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι) :
    affineEtaleSourceMap f ⊣ R :=
  f.smallEtaleMapBaseChangeAdj.restrictFullyFaithful
    X.affineEtaleSource.fullyFaithfulι Y.affineEtaleSource.fullyFaithfulι (Iso.refl _) e

private theorem restrictMapAdjunction_unit_app_left
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι)
    (U : X.AffineEtaleSource) :
    ((restrictMapAdjunction f e).unit.app U).hom.left =
      (f.smallEtaleMapBaseChangeAdj.unit.app U.obj).left ≫
        (e.hom.app ((affineEtaleSourceMap f).obj U)).left := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app
    f.smallEtaleMapBaseChangeAdj X.affineEtaleSource.fullyFaithfulι
    Y.affineEtaleSource.fullyFaithfulι (L := affineEtaleSourceMap f) (Iso.refl _) e U
  rw [Iso.refl_hom, NatTrans.id_app] at h
  -- The identity lives over `ι ⋙ smallEtaleMap` but is typed over `affineEtaleSourceMap f ⋙ ι`;
  -- matching the two needs unfolding `affineEtaleSourceMap`, which `rw` does not do.
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact congrArg (·.left) h

private theorem restrictMapAdjunction_counit_app_left
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι)
    (U : Y.AffineEtaleSource) :
    ((restrictMapAdjunction f e).counit.app U).hom.left =
      (e.inv.app U).left ≫ pullback.fst U.obj.hom f := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app
    f.smallEtaleMapBaseChangeAdj X.affineEtaleSource.fullyFaithfulι
    Y.affineEtaleSource.fullyFaithfulι (L := affineEtaleSourceMap f) (Iso.refl _) e U
  rw [Iso.refl_inv, NatTrans.id_app] at h
  -- As for the unit, the identity is typed over `affineEtaleSourceMap f ⋙ ι`.
  erw [Category.id_comp] at h
  rw [← f.smallEtaleMapBaseChangeAdj_counit_app_left]
  exact congrArg (·.left) h

/-- The unit followed by the comparison and first projection is the identity, by the
triangle identity and the counit formula. -/
private theorem restrictMapAdjunction_unit_app_left_fst
    {R : Y.AffineEtaleSource ⥤ X.AffineEtaleSource}
    (e : Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange ≅ R ⋙ X.affineEtaleSource.ι)
    (U : X.AffineEtaleSource) :
    ((restrictMapAdjunction f e).unit.app U).hom.left ≫
      (e.inv.app ((affineEtaleSourceMap f).obj U)).left ≫
        pullback.fst ((affineEtaleSourceMap f).obj U).obj.hom f = 𝟙 U.obj.left := by
  rw [← restrictMapAdjunction_counit_app_left]
  exact congrArg (·.hom.left) ((restrictMapAdjunction f e).left_triangle_components U)

section Adjunction

variable [IsAffineHom f]

/-- The étale postcomposition and base-change adjunction restricts to affine sources. -/
noncomputable def affineEtaleSourceMapAdjunction :
    affineEtaleSourceMap f ⊣ f.affineEtaleSourceBaseChange :=
  restrictMapAdjunction f f.affineEtaleSourceBaseChangeCompιIso.symm

/-- The included unit is the small étale unit followed by the base-change comparison. -/
@[reassoc]
theorem affineEtaleSourceMapAdjunction_unit_app_left (U : X.AffineEtaleSource) :
    ((affineEtaleSourceMapAdjunction f).unit.app U).hom.left =
      (f.smallEtaleMapBaseChangeAdj.unit.app U.obj).left ≫
        (f.affineEtaleSourceBaseChangeCompιIso.inv.app ((affineEtaleSourceMap f).obj U)).left :=
  restrictMapAdjunction_unit_app_left f _ U

/-- The counit is the first pullback projection after the base-change comparison. -/
@[simp]
theorem affineEtaleSourceMapAdjunction_counit_app_left (U : Y.AffineEtaleSource) :
    ((affineEtaleSourceMapAdjunction f).counit.app U).hom.left =
      (f.affineEtaleSourceBaseChangeCompιIso.hom.app U).left ≫ pullback.fst U.obj.hom f :=
  restrictMapAdjunction_counit_app_left f _ U

/-- The unit followed by the comparison and first pullback projection is the identity. -/
@[simp]
theorem affineEtaleSourceMapAdjunction_unit_app_left_fst (U : X.AffineEtaleSource) :
    ((affineEtaleSourceMapAdjunction f).unit.app U).hom.left ≫
      (f.affineEtaleSourceBaseChangeCompιIso.hom.app ((affineEtaleSourceMap f).obj U)).left ≫
        pullback.fst ((affineEtaleSourceMap f).obj U).obj.hom f = 𝟙 U.obj.left :=
  restrictMapAdjunction_unit_app_left_fst f _ U

end Adjunction

/-- Restriction of a small étale sheaf along étale postcomposition is a sheaf on
the affine-source site of the domain. -/
theorem isSheaf_affineEtaleSourceMap_comp {A : Type*} [Category* A]
    (F : Sheaf Y.smallEtaleTopology A) :
    Presheaf.IsSheaf X.affineEtaleSourceTopology
      ((affineEtaleSourceMap f).op ⋙ Y.affineEtaleSource.ι.op ⋙ F.obj) := by
  have hG : Presheaf.IsSheaf X.smallEtaleTopology (f.smallEtaleMap.op ⋙ F.obj) :=
    f.smallEtaleMap.op_comp_isSheaf X.smallEtaleTopology Y.smallEtaleTopology F
  exact X.affineEtaleSource.ι.op_comp_isSheaf_of_isSheaf _ _ _ hG

/-- Étale postcomposition is continuous for the affine-source topologies. -/
instance isContinuous_affineEtaleSourceMap : (affineEtaleSourceMap f).IsContinuous
    X.affineEtaleSourceTopology Y.affineEtaleSourceTopology where
  op_comp_isSheaf_of_types G := by
    let e := Functor.IsDenseSubsite.sheafEquiv Y.affineEtaleSourceTopology
      Y.smallEtaleTopology Y.affineEtaleSource.ι (Type (u + 1))
    let F := e.functor.obj G
    have h := isSheaf_affineEtaleSourceMap_comp f F
    let φ := (sheafToPresheaf Y.affineEtaleSourceTopology _).mapIso (e.unitIso.app G)
    exact (isSheaf_iff_isSheaf_of_type _ _).mp <|
      (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (affineEtaleSourceMap f).op φ)).mpr h

section LeftExtension

variable [IsAffineHom f] {A : Type*} [Category* A]

/-- Along an affine étale morphism, the left extension of an affine-source sheaf given by the
opposite of `affineEtaleSourceMapAdjunction` is again a sheaf. That extension is pointwise by
`Adjunction.leftExtensionIsPointwise`. -/
theorem isSheaf_affineEtaleSourceMapAdjunction_leftExtension_of_isSheaf
    (P : Y.AffineEtaleSourceᵒᵖ ⥤ A) (hP : Presheaf.IsSheaf Y.affineEtaleSourceTopology P) :
    Presheaf.IsSheaf X.affineEtaleSourceTopology
      (Adjunction.leftExtension (affineEtaleSourceMapAdjunction f).op P).right := by
  rw [Adjunction.leftExtension_right]
  exact (affineEtaleSourceMap f).op_comp_isSheaf_of_isSheaf _ _ _ hP

/-- For an affine étale morphism, the left extension of the restriction of a small étale sheaf
given by the opposite of `affineEtaleSourceMapAdjunction` is a sheaf on the affine-source
site. -/
theorem isSheaf_affineEtaleSourceMapAdjunction_leftExtension (F : Sheaf Y.smallEtaleTopology A) :
    Presheaf.IsSheaf X.affineEtaleSourceTopology
      (Adjunction.leftExtension (affineEtaleSourceMapAdjunction f).op
        (Y.affineEtaleSource.ι.op ⋙ F.obj)).right :=
  isSheaf_affineEtaleSourceMapAdjunction_leftExtension_of_isSheaf f _
    (Y.affineEtaleSource.ι.op_comp_isSheaf _ _ F)

end LeftExtension

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry

section Stages

variable {X Y : AffineScheme.{u}} (f : X ⟶ Y) [Etale (AffineScheme.forgetToScheme.map f)]

/-- The restricted adjunction over affine bases, with the stage pseudofunctor's map as its
right adjoint. -/
-- The comparison is `Iso.refl`: the pseudofunctor's map unfolds through the abbreviations
-- `affineEtalePseudofunctor` and `smallEtaleOnAffinePseudofunctor` to the lift of
-- `ι ⋙ smallEtaleBaseChange`, as `affineEtalePseudofunctor_map_toFunctor` records by `rfl`.
-- `affineEtaleSourceBaseChange` is not exposed, so the adjunction is restricted directly
-- rather than transported from `affineEtaleSourceMapAdjunction`.
noncomputable def affineEtaleSourceMapStageAdjunction :
    (AffineScheme.forgetToScheme.map f).affineEtaleSourceMap ⊣
      (affineEtalePseudofunctor.map f.op.toLoc).toFunctor :=
  (AffineScheme.forgetToScheme.map f).restrictMapAdjunction (Iso.refl _)

/-- The included affine-stage unit is the small étale unit. -/
@[reassoc]
theorem affineEtaleSourceMapStageAdjunction_unit_app_left (U : X.obj.AffineEtaleSource) :
    ((affineEtaleSourceMapStageAdjunction f).unit.app U).hom.left =
      ((AffineScheme.forgetToScheme.map f).smallEtaleMapBaseChangeAdj.unit.app U.obj).left := by
  have h := (AffineScheme.forgetToScheme.map f).restrictMapAdjunction_unit_app_left
    (R := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor) (Iso.refl _) U
  rw [Iso.refl_hom, NatTrans.id_app] at h
  -- The identity is typed over `(affineEtalePseudofunctor.map f.op.toLoc).toFunctor ⋙ ι`,
  -- which `rw` does not unfold to the small étale base change.
  erw [Scheme.Etale.id_left, Category.comp_id] at h
  exact h

/-- The affine-stage counit is the first pullback projection. -/
@[simp]
theorem affineEtaleSourceMapStageAdjunction_counit_app_left (U : Y.obj.AffineEtaleSource) :
    ((affineEtaleSourceMapStageAdjunction f).counit.app U).hom.left =
      pullback.fst U.obj.hom (AffineScheme.forgetToScheme.map f) := by
  have h := (AffineScheme.forgetToScheme.map f).restrictMapAdjunction_counit_app_left
    (R := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor) (Iso.refl _) U
  rw [Iso.refl_inv] at h
  -- As for the unit, the identity is typed over the pseudofunctor's map followed by `ι`.
  erw [NatTrans.id_app, Scheme.Etale.id_left, Category.id_comp] at h
  exact h

/-- Following the affine-stage unit by the first pullback projection is the identity. -/
@[simp]
theorem affineEtaleSourceMapStageAdjunction_unit_app_left_fst (U : X.obj.AffineEtaleSource) :
    ((affineEtaleSourceMapStageAdjunction f).unit.app U).hom.left ≫
      pullback.fst ((AffineScheme.forgetToScheme.map f).affineEtaleSourceMap.obj U).obj.hom
        (AffineScheme.forgetToScheme.map f) = 𝟙 U.obj.left := by
  have h := (AffineScheme.forgetToScheme.map f).restrictMapAdjunction_unit_app_left_fst
    (R := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor) (Iso.refl _) U
  rw [Iso.refl_inv, NatTrans.id_app] at h
  -- As for the counit, the identity is typed over the pseudofunctor's map followed by `ι`.
  erw [Scheme.Etale.id_left, Category.id_comp] at h
  exact h

end Stages

end TauCeti.AlgebraicGeometry.Scheme
