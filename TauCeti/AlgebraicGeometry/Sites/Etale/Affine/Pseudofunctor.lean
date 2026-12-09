/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pseudofunctor

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Affine étale base change

Étale objects with affine source form a full subpseudofunctor of the small étale
pseudofunctor over affine schemes. The fibrewise equivalence with the concrete affine
étale site gives continuous base change along affine morphisms of arbitrary schemes.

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
@[simp]
theorem affineEtaleSourceSpec_comp_ι (S : Scheme.{u}) :
    affineEtaleSourceSpec S ⋙ (affineEtaleSource S).ι = AffineEtale.Spec S := by
  unfold affineEtaleSourceSpec
  rfl

namespace Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- The pullback of an affine-source étale object along an affine morphism again has
affine source. -/
theorem isAffine_smallEtaleBaseChange_obj (U : Y.AffineEtaleSource) :
    IsAffine ((f.smallEtaleBaseChange.obj U.obj).left) := by
  have : IsAffine ((𝟭 Scheme).obj U.obj.left) := U.property
  exact IsAffine.of_isPullback (f.isPullback_smallEtaleBaseChange_obj U.obj)

/-- Base change along an affine morphism on the affine-source subcategories. -/
noncomputable def affineEtaleSourceBaseChange : Y.AffineEtaleSource ⥤ X.AffineEtaleSource :=
  X.affineEtaleSource.lift (Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange)
    f.isAffine_smallEtaleBaseChange_obj

/-- The inclusion of the affine-source subcategory commutes with affine base change. -/
noncomputable def affineEtaleSourceBaseChangeCompιIso :
    f.affineEtaleSourceBaseChange ⋙ X.affineEtaleSource.ι ≅
      Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange :=
  X.affineEtaleSource.liftCompιIso _ _

/-- Base change along an affine morphism on the concrete affine étale categories. -/
noncomputable def affineEtaleBaseChange : Y.AffineEtale ⥤ X.AffineEtale :=
  (Y.affineEtaleSourceSpec ⋙ f.affineEtaleSourceBaseChange) ⋙
    X.affineEtaleSourceSpec.asEquivalence.inverse

/-- After applying `Spec`, affine étale base change agrees with small étale base change. -/
noncomputable def affineEtaleBaseChangeSpecIso :
    f.affineEtaleBaseChange ⋙ AffineEtale.Spec X ≅
      AffineEtale.Spec Y ⋙ f.smallEtaleBaseChange :=
  let S := Y.affineEtaleSourceSpec
  let T := X.affineEtaleSourceSpec
  let B := f.affineEtaleSourceBaseChange
  let L := X.affineEtaleSource.ι
  Functor.isoWhiskerLeft f.affineEtaleBaseChange
      (eqToIso (affineEtaleSourceSpec_comp_ι X).symm) ≪≫
    Functor.associator (S ⋙ B) T.asEquivalence.inverse (T ⋙ L) ≪≫
    Functor.isoWhiskerLeft (S ⋙ B) (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft (S ⋙ B)
      (Functor.isoWhiskerRight T.asEquivalence.counitIso L ≪≫ Functor.leftUnitor L) ≪≫
    Functor.associator S B L ≪≫
    Functor.isoWhiskerLeft S f.affineEtaleSourceBaseChangeCompιIso ≪≫
    (Functor.associator S Y.affineEtaleSource.ι f.smallEtaleBaseChange).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (affineEtaleSourceSpec_comp_ι Y)) f.smallEtaleBaseChange

/-- Base change along an affine morphism is continuous for the affine étale topologies. -/
instance {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] :
    f.affineEtaleBaseChange.IsContinuous (Scheme.AffineEtale.topology Y)
      (Scheme.AffineEtale.topology X) where
  op_comp_isSheaf_of_types G := by
    let SX := Scheme.AffineEtale.Spec X
    let SY := Scheme.AffineEtale.Spec Y
    let L := SX.sheafPushforwardContinuous (Type (u + 1))
      (Scheme.AffineEtale.topology X) X.smallEtaleTopology
    have : L.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _
    -- Extend the affine sheaf along the dense affine inclusion.
    let F := L.asEquivalence.inverse.obj G
    let E := Functor.isoWhiskerRight (NatIso.op f.affineEtaleBaseChangeSpecIso) F.obj
    have : f.smallEtaleBaseChange.IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
      Scheme.Hom.isContinuous_smallEtaleBaseChange f
    have := Functor.isContinuous_comp SY f.smallEtaleBaseChange
      (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology X.smallEtaleTopology
    have h := (SY ⋙ f.smallEtaleBaseChange).op_comp_isSheaf
      (Scheme.AffineEtale.topology Y) X.smallEtaleTopology F
    -- Restrict its full étale base-change presheaf using the comparison square.
    have h' := (Presheaf.isSheaf_of_iso_iff E).mp h
    let φ := (sheafToPresheaf (Scheme.AffineEtale.topology X) _).mapIso
      (L.asEquivalence.counitIso.app G)
    have h'' := (Presheaf.isSheaf_of_iso_iff
      (Functor.isoWhiskerLeft f.affineEtaleBaseChange.op φ)).mp h'
    exact (isSheaf_iff_isSheaf_of_type _ _).mp h''

end Hom

/-- Pullbacks of affine-source étale objects again have affine source. -/
instance (X : Scheme.{u}) : (X.affineEtaleSource).IsClosedUnderLimitsOfShape WalkingCospan where
  limitsOfShape_le U := by
    rintro ⟨L⟩
    let F := Scheme.Etale.forget X ⋙ Over.forget X
    have (i : WalkingCospan) : IsAffine ((L.diag ⋙ F).obj i) := L.prop_diag_obj i
    exact Scheme.isAffine_of_isLimit _ (isLimitOfPreserves F L.isLimit)

/-- Base change along an affine morphism preserves pairwise pullbacks of affine sources. -/
instance Hom.preservesPullbacks_affineEtaleSourceBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] : PreservesLimitsOfShape WalkingCospan f.affineEtaleSourceBaseChange := by
  have : PreservesLimitsOfShape WalkingCospan
      (f.affineEtaleSourceBaseChange ⋙ X.affineEtaleSource.ι) :=
    preservesLimitsOfShape_of_natIso f.affineEtaleSourceBaseChangeCompιIso.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ X.affineEtaleSource.ι

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

universe u

instance (S : Scheme.{u}) : EssentiallySmall.{u} S.AffineEtaleSource :=
  (essentiallySmall_congr S.affineEtaleSourceSpec.asEquivalence).mp inferInstance

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

universe u

/-- The inclusion of affine-source étale objects in the scheme over-category. -/
abbrev AffineScheme.affineEtaleForgetOver (X : AffineScheme.{u}) :
    X.obj.AffineEtaleSource ⥤ Over X.obj :=
  X.obj.affineEtaleSource.ι ⋙ _root_.AlgebraicGeometry.Scheme.Etale.forget X.obj

end AlgebraicGeometry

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
    let g := AffineScheme.forgetToScheme.map f.as.unop
    have : IsAffine (AffineScheme.forgetToScheme.obj X.as.unop) :=
      inferInstanceAs (IsAffine X.as.unop.obj)
    have : IsAffine (AffineScheme.forgetToScheme.obj Y.as.unop) :=
      inferInstanceAs (IsAffine Y.as.unop.obj)
    -- The map of the restricted small étale pseudofunctor is ordinary étale base change.
    change IsAffine ((g.smallEtaleBaseChange.obj U).left)
    have : IsAffineHom g := isAffineHom_of_isAffine g
    exact g.isAffine_smallEtaleBaseChange_obj ⟨U, hU⟩

/-- The contravariant pseudofunctor of étale objects with affine source over affine schemes. -/
noncomputable abbrev affineEtalePseudofunctor :
    LocallyDiscrete AffineScheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  affineEtaleSourceProperty.fullsubcategory

/-- The coherent inclusions of the affine-source fibres in the full small étale fibres. -/
noncomputable abbrev affineEtalePseudofunctorInclusion :
    Pseudofunctor.StrongTrans affineEtalePseudofunctor.{u} smallEtaleOnAffinePseudofunctor.{u} :=
  affineEtaleSourceProperty.ι

/-- On an arrow of affine schemes, the pseudofunctor's map is definitionally the
affine-source base-change functor. -/
theorem affineEtalePseudofunctor_map_toFunctor {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    (affineEtalePseudofunctor.map f.op.toLoc).toFunctor =
      @Scheme.Hom.affineEtaleSourceBaseChange _ _ (AffineScheme.forgetToScheme.map f)
        (by
          let : IsAffine (AffineScheme.forgetToScheme.obj X) :=
            inferInstanceAs (IsAffine X.obj)
          let : IsAffine (AffineScheme.forgetToScheme.obj Y) :=
            inferInstanceAs (IsAffine Y.obj)
          exact isAffineHom_of_isAffine (AffineScheme.forgetToScheme.map f)) := by
  -- The restriction and the lift use the same small étale functor, and proof
  -- irrelevance identifies the object-property witnesses.
  rfl

open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat AffineScheme

private theorem affineEtaleInclusion_mapPullHom {X Z : AffineScheme.{u}} (g : X ⟶ Z)
    {U V : Z.obj.AffineEtaleSource}
    (φ : (affineEtalePseudofunctor.map g.op.toLoc).toFunctor.obj U ⟶
      (affineEtalePseudofunctor.map g.op.toLoc).toFunctor.obj V) :
    affineEtalePseudofunctorInclusion.mapPullHom φ = φ.hom := by
  erw [Pseudofunctor.StrongTrans.mapPullHom_def]
  -- The full-subcategory inclusion has identity naturality comparisons.
  change 𝟙 _ ≫ φ.hom ≫ 𝟙 _ = _
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The pullback of a morphism of affine étale objects, viewed in the scheme over-category. -/
theorem affineEtalePullHom_forget_eq {X Y Z : AffineScheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (d : X ⟶ Z) (h : a ≫ b = d) {U V : Z.obj.AffineEtaleSource}
    (φ : (affineEtalePseudofunctor.map b.op.toLoc).toFunctor.obj U ⟶
      (affineEtalePseudofunctor.map b.op.toLoc).toFunctor.obj V) :
    (affineEtaleForgetOver X).map (pullHom (F := affineEtalePseudofunctor) φ a d d h h) =
      (Over.pullbackCompIsoOfEq (show AffineScheme.forgetToScheme.map a ≫
        AffineScheme.forgetToScheme.map b = AffineScheme.forgetToScheme.map d by
          rw [← AffineScheme.forgetToScheme.map_comp, h])).inv.app
            ((affineEtaleForgetOver Z).obj U) ≫
        (Over.pullback (AffineScheme.forgetToScheme.map a)).map
          ((affineEtaleForgetOver Y).map φ) ≫
        (Over.pullbackCompIsoOfEq (show AffineScheme.forgetToScheme.map a ≫
          AffineScheme.forgetToScheme.map b = AffineScheme.forgetToScheme.map d by
            rw [← AffineScheme.forgetToScheme.map_comp, h])).hom.app
              ((affineEtaleForgetOver Z).obj V) := by
  have he := affineEtalePseudofunctorInclusion.mapPullHom_pullHom φ a d d h h
  erw [affineEtaleInclusion_mapPullHom d, affineEtaleInclusion_mapPullHom b] at he
  have hh := pullHom_toPseudofunctor_comp smallEtalePseudofunctor AffineScheme.forgetToScheme
    φ.hom a d d h h
  exact (congrArg ((_root_.AlgebraicGeometry.Scheme.Etale.forget X.obj).map)
    (he.trans hh)).trans
      (_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePullHom_forget_eq _ _ _ _ φ.hom)

end TauCeti.AlgebraicGeometry.Scheme
