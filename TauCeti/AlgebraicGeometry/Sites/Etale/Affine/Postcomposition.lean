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

For an étale morphism of affine schemes, postcomposition and base change preserve
affine sources. The restricted adjunction computes pointwise presheaf pullback, and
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
variable {X Y : AffineScheme.{u}} (f : X ⟶ Y) [Etale (AffineScheme.forgetToScheme.map f)]

/-- Postcomposition with an étale morphism between affine schemes on the affine-source sites. -/
noncomputable abbrev affineEtalePost :
    X.obj.AffineEtaleSource ⥤ Y.obj.AffineEtaleSource :=
  Y.obj.affineEtaleSource.lift
    (X.obj.affineEtaleSource.ι ⋙ (AffineScheme.forgetToScheme.map f).smallEtaleMap)
    (fun U ↦ U.property)

/-- Inclusion commutes with postcomposition along an étale arrow of affine schemes. -/
noncomputable def affineEtalePostCompιIso :
    affineEtalePost f ⋙ Y.obj.affineEtaleSource.ι ≅
      X.obj.affineEtaleSource.ι ⋙ (AffineScheme.forgetToScheme.map f).smallEtaleMap :=
  Y.obj.affineEtaleSource.liftCompιIso _ _

/-- The étale postcomposition and base-change adjunction restricts to affine sources. -/
noncomputable def affineEtalePostAdjunction :
    affineEtalePost f ⊣ (affineEtalePseudofunctor.map f.op.toLoc).toFunctor :=
  (AffineScheme.forgetToScheme.map f).smallEtaleMapBaseChangeAdj.restrictFullyFaithful
    X.obj.affineEtaleSource.fullyFaithfulι Y.obj.affineEtaleSource.fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

/-- The counit of affine étale postcomposition is the first pullback projection. -/
theorem affineEtalePostAdjunction_counit_app_left (U : Y.obj.AffineEtaleSource) :
    HEq ((affineEtalePostAdjunction f).counit.app U).hom.left
      (pullback.fst U.obj.hom (AffineScheme.forgetToScheme.map f)) := by
  apply heq_of_eq
  let g : X.obj ⟶ Y.obj := AffineScheme.forgetToScheme.map f
  let : Etale g := ‹Etale (AffineScheme.forgetToScheme.map f)›
  let h := Adjunction.map_restrictFullyFaithful_counit_app g.smallEtaleMapBaseChangeAdj
    X.obj.affineEtaleSource.fullyFaithfulι Y.obj.affineEtaleSource.fullyFaithfulι
    (L := affineEtalePost f) (R := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor)
    (Iso.refl _) (Iso.refl _) U
  have he : (Y.obj.affineEtaleSource.ι.map ((affineEtalePostAdjunction f).counit.app U)) =
      g.smallEtaleMapBaseChangeAdj.counit.app U.obj := by
    unfold affineEtalePostAdjunction
    refine h.trans ?_
    let V := g.smallEtaleBaseChange.obj U.obj
    let q := g.smallEtaleMapBaseChangeAdj.counit.app U.obj
    exact (congrArg (fun k ↦ 𝟙 (g.smallEtaleMap.obj V) ≫ k ≫ q)
        (g.smallEtaleMap.map_id V)).trans <|
      (Category.id_comp _).trans (Category.id_comp _)
  exact (congrArg (fun a ↦ a.left) he).trans
    (g.smallEtaleMapBaseChangeAdj_counit_app_left U.obj)

/-- The unit of étale postcomposition preserves the underlying source
when followed by the first pullback projection. -/
theorem affineEtalePostAdjunction_unit_app_left_fst (U : X.obj.AffineEtaleSource) :
    (dsimp% ((affineEtalePostAdjunction f).unit.app U).hom.left) ≫
      pullback.fst ((affineEtalePost f).obj U).obj.hom (AffineScheme.forgetToScheme.map f) =
      𝟙 U.obj.left := by
  let g : X.obj ⟶ Y.obj := AffineScheme.forgetToScheme.map f
  let : Etale g := ‹Etale (AffineScheme.forgetToScheme.map f)›
  let h := Adjunction.map_restrictFullyFaithful_unit_app g.smallEtaleMapBaseChangeAdj
    X.obj.affineEtaleSource.fullyFaithfulι Y.obj.affineEtaleSource.fullyFaithfulι
    (L := affineEtalePost f) (R := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor)
    (Iso.refl _) (Iso.refl _) U
  have he : (X.obj.affineEtaleSource.ι.map ((affineEtalePostAdjunction f).unit.app U)) =
      g.smallEtaleMapBaseChangeAdj.unit.app U.obj := by
    unfold affineEtalePostAdjunction
    refine h.trans ?_
    let V := g.smallEtaleMap.obj U.obj
    -- Both comparison isomorphisms of the restriction are identities on the included objects.
    change g.smallEtaleMapBaseChangeAdj.unit.app U.obj ≫
      g.smallEtaleBaseChange.map (𝟙 V) ≫ 𝟙 _ = _
    exact (congrArg (fun k ↦ g.smallEtaleMapBaseChangeAdj.unit.app U.obj ≫ k ≫ 𝟙 _)
      (g.smallEtaleBaseChange.map_id V)).trans
      ((congrArg (g.smallEtaleMapBaseChangeAdj.unit.app U.obj ≫ ·)
        (Category.comp_id _)).trans (Category.comp_id _))
  rw [show ((affineEtalePostAdjunction f).unit.app U).hom.left =
      (g.smallEtaleMapBaseChangeAdj.unit.app U.obj).left from
    congrArg (fun k ↦ k.left) he]
  rw [g.smallEtaleMapBaseChangeAdj_unit_app_left]
  exact (pullback.lift_fst _ _ _)

/-- Postcomposition preserves the underlying morphism of affine sources. -/
theorem affineEtalePost_map_left {U V : X.obj.AffineEtaleSource} (p : U ⟶ V) :
    HEq ((affineEtalePost f).map p).hom.left p.hom.left := by
  apply heq_of_eq
  unfold affineEtalePost
  exact (AffineScheme.forgetToScheme.map f).smallEtaleMap_map_left p.hom

/-- Restriction of a small étale sheaf along étale postcomposition is a sheaf on
the affine-source site of the domain. -/
theorem isSheaf_affineEtalePost_comp {A : Type*} [Category* A]
    (F : Sheaf Y.obj.smallEtaleTopology A) :
    Presheaf.IsSheaf X.obj.affineEtaleSourceTopology
      ((affineEtalePost f).op ⋙ Y.obj.affineEtaleSource.ι.op ⋙ F.obj) := by
  let g : X.obj ⟶ Y.obj := AffineScheme.forgetToScheme.map f
  have : Etale g := ‹Etale (AffineScheme.forgetToScheme.map f)›
  have hG : Presheaf.IsSheaf X.obj.smallEtaleTopology (g.smallEtaleMap.op ⋙ F.obj) :=
    g.smallEtaleMap.op_comp_isSheaf X.obj.smallEtaleTopology Y.obj.smallEtaleTopology F
  exact X.obj.affineEtaleSource.ι.op_comp_isSheaf_of_isSheaf _ _ _ hG

/-- Étale postcomposition is continuous for the affine-source topologies. -/
instance : (affineEtalePost f).IsContinuous
    X.obj.affineEtaleSourceTopology Y.obj.affineEtaleSourceTopology where
  op_comp_isSheaf_of_types G := by
    let e := Functor.IsDenseSubsite.sheafEquiv Y.obj.affineEtaleSourceTopology
      Y.obj.smallEtaleTopology Y.obj.affineEtaleSource.ι (Type (u + 1))
    let F := e.functor.obj G
    have h := isSheaf_affineEtalePost_comp f F
    let φ := (sheafToPresheaf Y.obj.affineEtaleSourceTopology _).mapIso (e.unitIso.app G)
    exact (isSheaf_iff_isSheaf_of_type _ _).mp <|
      (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (affineEtalePost f).op φ)).mpr h

/-- The plain presheaf pullback along an étale arrow between affine schemes has a
pointwise Kan presentation by étale postcomposition. -/
noncomputable abbrev affineEtalePostLeftExtension {A : Type*} [Category* A]
    (P : Y.obj.AffineEtaleSourceᵒᵖ ⥤ A) :
    Functor.LeftExtension (affineEtalePseudofunctor.map f.op.toLoc).toFunctor.op P :=
  Adjunction.leftExtension (affineEtalePostAdjunction f).op P

/-- Each evaluation of this stage presentation is a pointwise left Kan extension. -/
noncomputable def affineEtalePostLeftExtensionIsPointwiseAt {A : Type*} [Category* A]
    (P : Y.obj.AffineEtaleSourceᵒᵖ ⥤ A) (W : X.obj.AffineEtaleSourceᵒᵖ) :
    (affineEtalePostLeftExtension f P).IsPointwiseLeftKanExtensionAt W :=
  Adjunction.leftExtensionIsPointwiseAt (affineEtalePostAdjunction f).op P W

/-- Along an étale transition the pointwise Kan extension of any affine-source sheaf
already satisfies the sheaf condition. -/
theorem isSheaf_affineEtalePostLeftExtension_of_isSheaf {A : Type*} [Category* A]
    (P : Y.obj.AffineEtaleSourceᵒᵖ ⥤ A) (hP : Presheaf.IsSheaf Y.obj.affineEtaleSourceTopology P) :
    Presheaf.IsSheaf X.obj.affineEtaleSourceTopology (affineEtalePostLeftExtension f P).right := by
  rw [Adjunction.leftExtension_right]
  exact (affineEtalePost f).op_comp_isSheaf_of_isSheaf _ _ _ hP

/-- For an étale transition, the pointwise presheaf pullback of a small étale sheaf
is already a sheaf on the affine-source site. -/
theorem isSheaf_affineEtalePostLeftExtension {A : Type*} [Category* A]
    (F : Sheaf Y.obj.smallEtaleTopology A) :
    Presheaf.IsSheaf X.obj.affineEtaleSourceTopology
      (affineEtalePostLeftExtension f (Y.obj.affineEtaleSource.ι.op ⋙ F.obj)).right := by
  rw [Adjunction.leftExtension_right]
  exact isSheaf_affineEtalePost_comp f F

end TauCeti.AlgebraicGeometry.Scheme
