/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pseudofunctor

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# Affine étale base change over affine schemes

Étale objects with affine source form a full subpseudofunctor of the small étale
pseudofunctor over affine schemes. The fibrewise equivalence with the concrete affine
étale site gives its continuous base-change functors.

## References

* [Stacks Project, Lemma 34.4.12](https://stacks.math.columbia.edu/tag/04HR)
* [Stacks Project, Lemma 59.51.2](https://stacks.math.columbia.edu/tag/0EYL)
-/

public section

open CategoryTheory Bicategory Opposite Limits

namespace AlgebraicGeometry.Scheme

universe u

/-- The affine-source property of objects of the étale site. -/
abbrev affineEtaleSource (S : Scheme.{u}) : ObjectProperty S.Etale :=
  fun U ↦ IsAffine U.left

/-- The full subcategory of the small étale category on objects with affine source. -/
abbrev AffineEtaleSource (S : Scheme.{u}) := (affineEtaleSource S).FullSubcategory

/-- The presentation of an affine étale object as an object with affine source. -/
noncomputable def affineEtaleSourceSpec (S : Scheme.{u}) : S.AffineEtale ⥤ S.AffineEtaleSource :=
  (affineEtaleSource S).lift (AffineEtale.Spec S) (fun U ↦
    inferInstanceAs (IsAffine (Spec U.left.unop)))

instance (S : Scheme.{u}) : (affineEtaleSourceSpec S).IsEquivalence where
  faithful := inferInstanceAs (((affineEtaleSource S).lift (AffineEtale.Spec S) _).Faithful)
  full := inferInstanceAs (((affineEtaleSource S).lift (AffineEtale.Spec S) _).Full)
  essSurj := ⟨fun U ↦ by
    have : IsAffine U.obj.left := U.property
    have : Etale U.obj.hom := U.obj.prop
    let V := AffineEtale.mk (U.obj.left.isoSpec.inv ≫ U.obj.hom)
    refine ⟨V, ⟨(affineEtaleSource S).ι.preimageIso ?_⟩⟩
    exact MorphismProperty.Over.isoMk U.obj.left.isoSpec.symm rfl⟩

/-- Forgetting the affine-source witness recovers the usual affine étale inclusion. -/
theorem affineEtaleSourceSpec_comp_ι (S : Scheme.{u}) :
    affineEtaleSourceSpec S ⋙ (affineEtaleSource S).ι = AffineEtale.Spec S := by
  unfold affineEtaleSourceSpec
  rfl

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry

universe u

/-- The small étale pseudofunctor restricted to affine base schemes. -/
noncomputable abbrev smallEtaleOnAffinePseudofunctor :
    LocallyDiscrete AffineScheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  AffineScheme.forgetToScheme.op.toPseudofunctor.comp smallEtalePseudofunctor

/-- The affine-source property in each fibre of the restricted small étale pseudofunctor. -/
noncomputable abbrev affineEtaleSourceProperty :
    smallEtaleOnAffinePseudofunctor.{u}.ObjectProperty where
  prop X := _root_.AlgebraicGeometry.Scheme.affineEtaleSource X.as.unop.obj

instance : (@affineEtaleSourceProperty.{u}).IsClosedUnderMapObj where
  map_obj := fun {X Y U} hU f ↦ by
    have : IsAffine ((𝟭 Scheme).obj U.left) := hU
    let g := AffineScheme.forgetToScheme.map f.as.unop
    have : IsAffine (AffineScheme.forgetToScheme.obj X.as.unop) :=
      inferInstanceAs (IsAffine X.as.unop.obj)
    have : IsAffine (AffineScheme.forgetToScheme.obj Y.as.unop) :=
      inferInstanceAs (IsAffine Y.as.unop.obj)
    -- The map of the restricted small étale pseudofunctor is ordinary étale base change.
    change IsAffine ((g.smallEtaleBaseChange.obj U).left)
    have : IsAffineHom g := isAffineHom_of_isAffine g
    exact IsAffine.of_isPullback (g.isPullback_smallEtaleBaseChange_obj U)

/-- The contravariant pseudofunctor of étale objects with affine source over affine schemes. -/
noncomputable abbrev affineEtalePseudofunctor :
    LocallyDiscrete AffineScheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  affineEtaleSourceProperty.fullsubcategory

/-- The coherent inclusions of the affine-source fibres in the full small étale fibres. -/
noncomputable abbrev affineEtalePseudofunctorInclusion :
    Pseudofunctor.StrongTrans affineEtalePseudofunctor.{u} smallEtaleOnAffinePseudofunctor.{u} :=
  affineEtaleSourceProperty.ι

/-- Base change on the concrete affine étale categories of two affine schemes. -/
noncomputable def affineEtaleBaseChange {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    Y.obj.AffineEtale ⥤ X.obj.AffineEtale :=
  Y.obj.affineEtaleSourceSpec ⋙
    affineEtaleSourceProperty.map f.op.toLoc ⋙ X.obj.affineEtaleSourceSpec.asEquivalence.inverse

/-- After applying `Spec`, affine étale base change agrees with small étale base change. -/
noncomputable def affineEtaleBaseChangeSpecIso {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    affineEtaleBaseChange f ⋙ _root_.AlgebraicGeometry.Scheme.AffineEtale.Spec X.obj ≅
      _root_.AlgebraicGeometry.Scheme.AffineEtale.Spec Y.obj ⋙
        (AffineScheme.forgetToScheme.map f).smallEtaleBaseChange :=
  Functor.isoWhiskerLeft (Y.obj.affineEtaleSourceSpec ⋙ affineEtaleSourceProperty.map f.op.toLoc)
    (Functor.isoWhiskerRight X.obj.affineEtaleSourceSpec.asEquivalence.counitIso
      X.obj.affineEtaleSource.ι)

/-- Base change between affine schemes is continuous for the affine étale topologies. -/
instance {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    (affineEtaleBaseChange f).IsContinuous (Scheme.AffineEtale.topology Y.obj)
      (Scheme.AffineEtale.topology X.obj) where
  op_comp_isSheaf_of_types G := by
    let SX := _root_.AlgebraicGeometry.Scheme.AffineEtale.Spec X.obj
    let SY := _root_.AlgebraicGeometry.Scheme.AffineEtale.Spec Y.obj
    let L := SX.sheafPushforwardContinuous (Type (u + 1))
      (Scheme.AffineEtale.topology X.obj) X.obj.smallEtaleTopology
    have : L.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _
    -- Extend the affine sheaf along the dense affine inclusion.
    let F := L.asEquivalence.inverse.obj G
    let E := Functor.isoWhiskerRight (NatIso.op (affineEtaleBaseChangeSpecIso f)) F.obj
    let g : X.obj ⟶ Y.obj := AffineScheme.forgetToScheme.map f
    have : g.smallEtaleBaseChange.IsContinuous Y.obj.smallEtaleTopology X.obj.smallEtaleTopology :=
      Scheme.Hom.isContinuous_smallEtaleBaseChange g
    have := Functor.isContinuous_comp SY g.smallEtaleBaseChange
      (Scheme.AffineEtale.topology Y.obj) Y.obj.smallEtaleTopology X.obj.smallEtaleTopology
    have h := (SY ⋙ g.smallEtaleBaseChange).op_comp_isSheaf
      (Scheme.AffineEtale.topology Y.obj) X.obj.smallEtaleTopology F
    -- Restrict its full étale base-change presheaf using the comparison square.
    have h' := (Presheaf.isSheaf_of_iso_iff E).mp h
    let φ := (sheafToPresheaf (Scheme.AffineEtale.topology X.obj) _).mapIso
      (L.asEquivalence.counitIso.app G)
    have h'' := (Presheaf.isSheaf_of_iso_iff
      (Functor.isoWhiskerLeft (affineEtaleBaseChange f).op φ)).mp h'
    exact (isSheaf_iff_isSheaf_of_type _ _).mp h''

end TauCeti.AlgebraicGeometry.Scheme
