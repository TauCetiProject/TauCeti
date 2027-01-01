/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.BaseChange
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.SchemeSite
public import TauCeti.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LocalProperties

/-!
# Localization of the small étale site of an algebraic space

For an algebraic space `V` étale over `F`, the slice of the small étale site of `F` over `V` is the
small étale site of `V`, with the same coverings. Hence restricting a sheaf on `F` to `V` is
precomposing it with composition along `V ⟶ F`, and composition with an étale morphism is
continuous and cocontinuous (Stacks, Lemma 66.18.11 (03LP)).

For an étale morphism `a : h_U ⟶ F` from a scheme, for instance an étale atlas, the slice over `U`
is in this way the small étale site of the scheme `U`. So a sheaf on `F` restricts to a sheaf on
the small étale site of `U`, by the functor `Spaces.AlgSpace.etaleRestrict a ha`, and if `a` is
surjective on points, then a morphism of sheaves on `F` is an isomorphism exactly when its
restriction to `U` is.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.isDenseSubsite_iteratedSliceEquiv_inverse`:
  the equivalence `CategoryTheory.MorphismProperty.Over.iteratedSliceEquiv` between the slice over
  `V` and the small étale site of `V` identifies their topologies.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.isContinuous_compose` and
  `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.isCocontinuous_compose`: composition with
  an étale morphism is continuous and cocontinuous.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.overSheafEquiv`: sheaves on the slice over
  `V` are sheaves on the small étale site of `V`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.coversTop_of_surjectiveOnPoints` and
  `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.isIso_iff_isIso_compose`: if `V ⟶ F` is
  étale and surjective on points, then `V` covers `F`, and isomorphisms of sheaves are detected
  on `V`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.etaleRestrict`: the functor from schemes étale over `U`
  to algebraic spaces étale over `F`, for an étale morphism `h_U ⟶ F`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.overEtaleSheafEquiv`: sheaves on the slice over `U` are
  sheaves on the small étale site of the scheme `U`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.isIso_iff_isIso_etaleRestrict`: isomorphisms of sheaves
  are detected on an étale atlas.

## References

* [Stacks Project, Lemma 66.18.11](https://stacks.math.columbia.edu/tag/03LP)
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces.AlgSpace

open _root_.AlgebraicGeometry

universe v w u

variable {F G : AlgSpace.{u}}

namespace SmallEtale

section Slice

variable (V : SmallEtale F)

/-- **Localization.** For an algebraic space `V` étale over `F`, the slice of the small étale site
of `F` over `V` is the small étale site of `V`, by `MorphismProperty.Over.iteratedSliceEquiv V`.
This equivalence identifies the étale topology on the small étale site of `V` with the localized
topology on the slice. -/
instance isDenseSubsite_iteratedSliceEquiv_inverse :
    (MorphismProperty.Over.iteratedSliceEquiv V).inverse.IsDenseSubsite (smallEtaleTopology V.left)
      ((smallEtaleTopology F).over V) where
  functorPushforward_mem_iff {W S} := by
    obtain ⟨ι, Z, φ, rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows, ofArrows_mem_smallEtaleTopology_iff,
      ofArrows_mem_smallEtaleTopology_iff]
    -- Both sides are now about the same morphisms of algebraic spaces, by
    -- `MorphismProperty.Over.iteratedSliceBackward_map_left_left`, but their targets are written
    -- differently: as `W.left` and as `((iteratedSliceBackward V).obj W).left.left`.
    exact Iff.rfl

end Slice

section Compose

variable (f : F ⟶ G) (hf : IsEtaleSpace f.hom)

/-- **Composition with an étale morphism is continuous** for the étale topologies
(Stacks, Lemma 66.18.11 (03LP)). -/
@[stacks 03LP]
instance isContinuous_compose :
    (compose f hf).IsContinuous (smallEtaleTopology F) (smallEtaleTopology G) :=
  let V : SmallEtale G := .mk f hf
  have := Functor.isContinuous_comp (MorphismProperty.Over.iteratedSliceEquiv V).inverse
    (CategoryTheory.Over.forget V) (smallEtaleTopology V.left) ((smallEtaleTopology G).over V)
    (smallEtaleTopology G)
  Functor.isContinuous_of_iso
    (F₁ := (MorphismProperty.Over.iteratedSliceEquiv V).inverse ⋙ CategoryTheory.Over.forget V)
    (MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V)
    (smallEtaleTopology V.left) (smallEtaleTopology G)

/-- **Composition with an étale morphism is cocontinuous**: a covering of `U ⟶ F ⟶ G` in the small
étale site of `G` is refined by the image of a covering of `U ⟶ F` in the small étale site of `F`
(Stacks, Lemma 66.18.11 (03LP)). -/
@[stacks 03LP]
instance isCocontinuous_compose :
    (compose f hf).IsCocontinuous (smallEtaleTopology F) (smallEtaleTopology G) :=
  ((composeBaseChangeAdj f hf).isCocontinuous_iff_coverPreserving _ _).2
    (coverPreserving_baseChange f)

/-- The case of `isContinuous_compose` for the structure morphism of an object `V` of the small
étale site. Instance search does not find it from `isContinuous_compose`, because the target of
`V.hom` is `(Functor.fromPUnit F).obj V.right`, which it does not unfold to `F`. -/
instance isContinuous_compose_hom (V : SmallEtale F) :
    (compose V.hom V.prop).IsContinuous (smallEtaleTopology V.left) (smallEtaleTopology F) :=
  isContinuous_compose V.hom V.prop

end Compose

section Sheaves

variable (V : SmallEtale F) (A : Type v) [Category.{w} A]

/-- Sheaves on the slice of the small étale site of `F` over `V` are sheaves on the small étale
site of `V`. -/
noncomputable abbrev overSheafEquiv :
    Sheaf ((smallEtaleTopology F).over V) A ≌ Sheaf (smallEtaleTopology V.left) A :=
  (MorphismProperty.Over.iteratedSliceEquiv V).sheafCongr _ _ A

/-- Restricting a sheaf on `F` to the slice over `V`, and regarding it as a sheaf on the small étale
site of `V`, is precomposing it with composition along `V ⟶ F`. -/
noncomputable def overPullbackCompOverSheafEquivIso :
    (smallEtaleTopology F).overPullback A V ⋙ (overSheafEquiv V A).functor ≅
      (compose V.hom V.prop).sheafPushforwardContinuous A (smallEtaleTopology V.left)
        (smallEtaleTopology F) :=
  letI := isContinuous_compose_hom V
  Functor.sheafPushforwardContinuousComp'
    (F := (MorphismProperty.Over.iteratedSliceEquiv V).inverse)
    (FG := compose (G := F) V.hom V.prop)
    (MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V) A
    (smallEtaleTopology V.left) ((smallEtaleTopology F).over V) (smallEtaleTopology F)

@[simp]
theorem overPullbackCompOverSheafEquivIso_hom_app_hom_app (P : Sheaf (smallEtaleTopology F) A)
    (W : (SmallEtale V.left)ᵒᵖ) :
    ((overPullbackCompOverSheafEquivIso V A).hom.app P).hom.app W =
      P.obj.map ((MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V).inv.app W.unop).op :=
  letI := isContinuous_compose_hom V
  Functor.sheafPushforwardContinuousComp'_hom_app_hom_app
    (F := (MorphismProperty.Over.iteratedSliceEquiv V).inverse)
    (FG := compose (G := F) V.hom V.prop) ..

@[simp]
theorem overPullbackCompOverSheafEquivIso_inv_app_hom_app (P : Sheaf (smallEtaleTopology F) A)
    (W : (SmallEtale V.left)ᵒᵖ) :
    ((overPullbackCompOverSheafEquivIso V A).inv.app P).hom.app W =
      P.obj.map ((MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V).hom.app W.unop).op :=
  letI := isContinuous_compose_hom V
  Functor.sheafPushforwardContinuousComp'_inv_app_hom_app
    (F := (MorphismProperty.Over.iteratedSliceEquiv V).inverse)
    (FG := compose (G := F) V.hom V.prop) ..

variable {V}

/-- If the étale morphism `V ⟶ F` is surjective on points, every algebraic space étale over `F` is
covered by spaces with a morphism to `V` over `F`. -/
theorem coversTop_of_surjectiveOnPoints (h : SurjectiveOnPoints V.hom.hom) :
    (smallEtaleTopology F).CoversTop fun _ : Unit ↦ V := fun T ↦ by
  refine (mem_smallEtaleTopology_iff _).2 fun p ↦ ?_
  let W := (baseChange T.hom).obj V
  have hW : SurjectiveOnPoints W.hom.hom := MorphismProperty.of_isPullback
    ((isPullback_baseChange T.hom V).map toPresheaf) h
  obtain ⟨q, hq⟩ := SurjectiveOnPoints.iff_surjective_map.1 hW p
  exact ⟨(compose T.hom T.prop).obj W, MorphismProperty.Over.homMk W.hom, q,
    ⟨⟨⟩, ⟨(composeBaseChangeAdj T.hom T.prop).counit.app V⟩⟩, hq⟩

variable {A} in
/-- **Isomorphisms of sheaves are detected on an étale cover.** If the étale morphism `V ⟶ F` is
surjective on points, a morphism of sheaves on the small étale site of `F` is an isomorphism if and
only if its restriction to the small étale site of `V` is. -/
theorem isIso_iff_isIso_compose (h : SurjectiveOnPoints V.hom.hom)
    {P Q : Sheaf (smallEtaleTopology F) A} (φ : P ⟶ Q) :
    IsIso φ ↔ IsIso (((compose V.hom V.prop).sheafPushforwardContinuous A
      (smallEtaleTopology V.left) (smallEtaleTopology F)).map φ) := by
  rw [Sheaf.isIso_iff_of_coversTop (coversTop_of_surjectiveOnPoints h), Unique.forall_iff,
    ← isIso_iff_of_reflects_iso _ (overSheafEquiv V A).functor]
  exact NatIso.isIso_map_iff (overPullbackCompOverSheafEquivIso V A) φ

end Sheaves

end SmallEtale

/-! ### Restriction to an étale atlas -/

open SmallEtale SmallEtaleScheme

section Atlas

variable {U : Scheme.{u}} (a : ofScheme.obj U ⟶ F) (ha : IsEtaleSpace a.hom)

/-- For an étale morphism `a : h_U ⟶ F` from a scheme, for instance an étale atlas, the functor
sending a scheme `W` étale over `U` to `h_W ⟶ h_U ⟶ F`. Precomposition with it restricts sheaves
from `F` to `U`. -/
-- Exposed so that `((etaleRestrict a ha).obj W).left` reduces in dependent types.
@[expose]
noncomputable def etaleRestrict : U.Etale ⥤ SmallEtale F :=
  ofEtale U ⋙ toSmallEtale _ ⋙ compose a ha

/-- Unfolds `etaleRestrict`. -/
theorem etaleRestrict_def :
    etaleRestrict a ha = ofEtale U ⋙ toSmallEtale _ ⋙ compose a ha :=
  (rfl)

/-- The object `h_W ⟶ h_U ⟶ F` is the image of `W ⟶ U`. -/
@[simp]
theorem etaleRestrict_obj (W : U.Etale) :
    (etaleRestrict a ha).obj W =
      .mk (ofScheme.map W.hom ≫ a) ((IsEtaleSpace.yoneda_map_iff.2 W.prop).comp ha) :=
  (rfl)

@[simp]
theorem etaleRestrict_map_left {W W' : U.Etale} (φ : W ⟶ W') :
    ((etaleRestrict a ha).map φ).left = ofScheme.map φ.left :=
  (rfl)

instance isContinuous_etaleRestrict :
    (etaleRestrict a ha).IsContinuous U.smallEtaleTopology (smallEtaleTopology F) :=
  have := Functor.isContinuous_comp (toSmallEtale _) (compose a ha)
    (smallEtaleSchemeTopology (ofScheme.obj U)) (smallEtaleTopology _) (smallEtaleTopology F)
  Functor.isContinuous_comp (ofEtale U) (toSmallEtale _ ⋙ compose a ha) U.smallEtaleTopology
    (smallEtaleSchemeTopology (ofScheme.obj U)) (smallEtaleTopology F)

instance isCocontinuous_etaleRestrict :
    (etaleRestrict a ha).IsCocontinuous U.smallEtaleTopology (smallEtaleTopology F) :=
  have := isCocontinuous_comp (L := smallEtaleTopology F) (toSmallEtale _) (compose a ha)
    (smallEtaleSchemeTopology (ofScheme.obj U)) (smallEtaleTopology _)
  isCocontinuous_comp (L := smallEtaleTopology F) (ofEtale U) (toSmallEtale _ ⋙ compose a ha)
    U.smallEtaleTopology (smallEtaleSchemeTopology (ofScheme.obj U))

variable (A : Type v) [Category.{w} A] [HasLimitsOfSize.{0, 0} A]

/-- **The small étale site of an algebraic space over an étale atlas.** For an étale morphism
`a : h_U ⟶ F` from a scheme, sheaves on the slice of the small étale site of `F` over `h_U` are
sheaves on the small étale site of the scheme `U`. -/
noncomputable abbrev overEtaleSheafEquiv :
    Sheaf ((smallEtaleTopology F).over (.mk a ha)) A ≌ Sheaf U.smallEtaleTopology A :=
  (overSheafEquiv (.mk a ha) A).trans (etaleSheafEquiv U A).symm

/-- `overEtaleSheafEquiv a ha A` restricts a sheaf on the slice over `h_U` to the schemes étale
over `U`. -/
theorem overEtaleSheafEquiv_functor_obj_obj
    (Q : Sheaf ((smallEtaleTopology F).over (.mk a ha)) A) :
    ((overEtaleSheafEquiv a ha A).functor.obj Q).obj = (ofEtale U ⋙ toSmallEtale _ ⋙
      MorphismProperty.Over.iteratedSliceBackward (SmallEtale.mk a ha)).op ⋙ Q.obj :=
  etaleSheafEquiv_inverse_obj_obj U A _

/-- Restricting a sheaf on `F` to the slice over `h_U`, and regarding it as a sheaf on the small
étale site of the scheme `U`, is precomposing it with `etaleRestrict a ha`. -/
noncomputable def overPullbackCompOverEtaleSheafEquivIso :
    (smallEtaleTopology F).overPullback A (.mk a ha) ⋙ (overEtaleSheafEquiv a ha A).functor ≅
      (etaleRestrict a ha).sheafPushforwardContinuous A U.smallEtaleTopology
        (smallEtaleTopology F) :=
  letI := Functor.isContinuous_comp (toSmallEtale _) (compose a ha)
    (smallEtaleSchemeTopology (ofScheme.obj U)) (smallEtaleTopology _) (smallEtaleTopology F)
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (etaleSheafEquiv_inverse U A)) ≪≫
      Functor.isoWhiskerRight (overPullbackCompOverSheafEquivIso (.mk a ha) A) _ ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Functor.sheafPushforwardContinuousComp (toSmallEtale _)
            (compose a ha) A (smallEtaleSchemeTopology (ofScheme.obj U))
              (smallEtaleTopology (ofScheme.obj U)) (smallEtaleTopology F)) _ ≪≫
            Functor.sheafPushforwardContinuousComp' (eqToIso (etaleRestrict_def a ha).symm) A
              U.smallEtaleTopology (smallEtaleSchemeTopology (ofScheme.obj U))
                (smallEtaleTopology F)

/-- On a scheme `W` étale over `U`, the comparison is restriction along the isomorphism between
`h_W ⟶ h_U ⟶ F` and the object of the slice over `h_U` corresponding to `W`. -/
@[simp]
theorem overPullbackCompOverEtaleSheafEquivIso_hom_app_hom_app
    (P : Sheaf (smallEtaleTopology F) A) (W : U.Etaleᵒᵖ) :
    ((overPullbackCompOverEtaleSheafEquivIso a ha A).hom.app P).hom.app W =
      eqToHom (Functor.congr_obj (overEtaleSheafEquiv_functor_obj_obj a ha A
          (((smallEtaleTopology F).overPullback A (.mk a ha)).obj P)) W) ≫
        P.obj.map ((MorphismProperty.Over.iteratedSliceBackwardCompForgetIso
          (SmallEtale.mk a ha)).inv.app ((ofEtale U ⋙ toSmallEtale _).obj W.unop)).op := by
  simp only [overPullbackCompOverEtaleSheafEquivIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, eqToIso.hom, eqToIso.inv,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.comp_obj, eqToHom_app, Category.id_comp,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    Functor.sheafPushforwardContinuous_map_hom_app,
    overPullbackCompOverSheafEquivIso_hom_app_hom_app,
    Functor.sheafPushforwardContinuousComp_hom_app_hom_app,
    Functor.sheafPushforwardContinuousComp'_hom_app_hom_app]
  -- The remaining factors are identities, by the definition of `etaleRestrict`.
  erw [Category.id_comp, P.obj.map_id, Category.comp_id, Category.comp_id]
  rfl

/-- The inverse of the comparison is restriction along the inverse isomorphism; see
`overPullbackCompOverEtaleSheafEquivIso_hom_app_hom_app`. -/
@[simp]
theorem overPullbackCompOverEtaleSheafEquivIso_inv_app_hom_app
    (P : Sheaf (smallEtaleTopology F) A) (W : U.Etaleᵒᵖ) :
    ((overPullbackCompOverEtaleSheafEquivIso a ha A).inv.app P).hom.app W =
      P.obj.map ((MorphismProperty.Over.iteratedSliceBackwardCompForgetIso
          (SmallEtale.mk a ha)).hom.app ((ofEtale U ⋙ toSmallEtale _).obj W.unop)).op ≫
        eqToHom (Functor.congr_obj (overEtaleSheafEquiv_functor_obj_obj a ha A
          (((smallEtaleTopology F).overPullback A (.mk a ha)).obj P)) W).symm := by
  simp only [overPullbackCompOverEtaleSheafEquivIso, Iso.trans_inv, Iso.symm_inv,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, eqToIso.hom, eqToIso.inv,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.comp_obj, eqToHom_app, Category.assoc,
    Category.id_comp, Category.comp_id,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    Functor.sheafPushforwardContinuous_map_hom_app,
    overPullbackCompOverSheafEquivIso_inv_app_hom_app,
    Functor.sheafPushforwardContinuousComp_inv_app_hom_app,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
  -- The remaining factors are identities, by the definition of `etaleRestrict`.
  erw [P.obj.map_id, Category.id_comp, Category.id_comp]
  rfl

omit [HasLimitsOfSize.{0, 0} A] in
variable {A} in
/-- **Isomorphisms of sheaves are detected on an étale atlas.** If `a : h_U ⟶ F` is étale and
surjective on points, a morphism of sheaves on the small étale site of `F` is an isomorphism if and
only if its restriction to the small étale site of `U` is. -/
theorem isIso_iff_isIso_etaleRestrict (h : SurjectiveOnPoints a.hom)
    {P Q : Sheaf (smallEtaleTopology F) A} (φ : P ⟶ Q) :
    IsIso φ ↔ IsIso (((etaleRestrict a ha).sheafPushforwardContinuous A U.smallEtaleTopology
      (smallEtaleTopology F)).map φ) := by
  refine ⟨fun _ ↦ inferInstance, fun hφ ↦ (isIso_iff_isIso_compose (V := .mk a ha) h φ).2 ?_⟩
  -- Schemes étale over `U` are dense in the small étale site of `h_U`, so the restriction of `φ`
  -- to `h_U` is an isomorphism.
  let ψ := ((compose a ha).sheafPushforwardContinuous A (smallEtaleTopology (ofScheme.obj U))
    (smallEtaleTopology F)).map φ
  let ψ' := ((toSmallEtale (ofScheme.obj U)).sheafPushforwardContinuous A
    (smallEtaleSchemeTopology _) (smallEtaleTopology _)).map ψ
  have := Functor.IsDenseSubsite.isCoverDense U.smallEtaleTopology
    (smallEtaleSchemeTopology (ofScheme.obj U)) (ofEtale U)
  have := Functor.IsDenseSubsite.isLocallyFull U.smallEtaleTopology
    (smallEtaleSchemeTopology (ofScheme.obj U)) (ofEtale U)
  -- By the definition of `etaleRestrict`, the restriction of `ψ'` to schemes étale over `U` is the
  -- restriction of `φ` along `etaleRestrict a ha`.
  have hφ' : IsIso (Functor.whiskerLeft (ofEtale U).op ψ'.hom) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ A).map
      (((etaleRestrict a ha).sheafPushforwardContinuous A U.smallEtaleTopology
        (smallEtaleTopology F)).map φ)))
  have hψ' : IsIso ψ' := Functor.IsCoverDense.iso_of_restrict_iso (G := ofEtale U) ψ' hφ'
  exact Functor.IsCoverDense.iso_of_restrict_iso (G := toSmallEtale (ofScheme.obj U)) ψ
    (Functor.map_isIso (sheafToPresheaf _ A) ψ')

end Atlas

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
