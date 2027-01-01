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

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.iteratedSliceEquiv`: the slice over `V` is
  the small étale site of `V`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.isContinuous_compose` and
  `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.isCocontinuous_compose`: composition with
  an étale morphism is continuous and cocontinuous.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.overSheafEquiv`: sheaves on the slice over
  `V` are sheaves on the small étale site of `V`.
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
of `F` over `V` is the small étale site of `V`. -/
-- Exposed so that the objects and morphisms in its image reduce in dependent types.
@[expose]
def iteratedSliceEquiv : CategoryTheory.Over V ≌ SmallEtale V.left :=
  MorphismProperty.Over.iteratedSliceEquiv V

@[simp]
theorem iteratedSliceEquiv_functor_obj_left (W : CategoryTheory.Over V) :
    ((iteratedSliceEquiv V).functor.obj W).left = W.left.left :=
  (rfl)

@[simp]
theorem iteratedSliceEquiv_functor_obj_hom (W : CategoryTheory.Over V) :
    ((iteratedSliceEquiv V).functor.obj W).hom = W.hom.left :=
  (rfl)

@[simp]
theorem iteratedSliceEquiv_functor_map_left {W W' : CategoryTheory.Over V} (φ : W ⟶ W') :
    ((iteratedSliceEquiv V).functor.map φ).left = φ.left.left :=
  (rfl)

@[simp]
theorem iteratedSliceEquiv_inverse_obj_left (W : SmallEtale V.left) :
    ((iteratedSliceEquiv V).inverse.obj W).left = (compose V.hom V.prop).obj W :=
  (rfl)

@[simp]
theorem iteratedSliceEquiv_inverse_obj_hom_left (W : SmallEtale V.left) :
    ((iteratedSliceEquiv V).inverse.obj W).hom.left = W.hom :=
  (rfl)

@[simp]
theorem iteratedSliceEquiv_inverse_map_left {W W' : SmallEtale V.left} (φ : W ⟶ W') :
    ((iteratedSliceEquiv V).inverse.map φ).left = (compose V.hom V.prop).map φ :=
  (rfl)

/-- The inverse of `iteratedSliceEquiv V`, followed by the functor forgetting the morphism to `V`,
is composition with the étale morphism `V ⟶ F`. -/
def iteratedSliceEquivInverseCompForgetIso :
    (iteratedSliceEquiv V).inverse ⋙ CategoryTheory.Over.forget V ≅ compose V.hom V.prop :=
  MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V

@[simp]
theorem iteratedSliceEquivInverseCompForgetIso_hom_app_left (W : SmallEtale V.left) :
    ((iteratedSliceEquivInverseCompForgetIso V).hom.app W).left = 𝟙 W.left :=
  MorphismProperty.Over.iteratedSliceBackwardCompForgetIso_hom_app_left V W

@[simp]
theorem iteratedSliceEquivInverseCompForgetIso_inv_app_left (W : SmallEtale V.left) :
    ((iteratedSliceEquivInverseCompForgetIso V).inv.app W).left = 𝟙 W.left :=
  MorphismProperty.Over.iteratedSliceBackwardCompForgetIso_inv_app_left V W

/-- The equivalence `iteratedSliceEquiv V` identifies the étale topology on the small étale site of
`V` with the localized topology on the slice over `V`. -/
instance isDenseSubsite_iteratedSliceEquiv_inverse :
    (iteratedSliceEquiv V).inverse.IsDenseSubsite (smallEtaleTopology V.left)
      ((smallEtaleTopology F).over V) where
  functorPushforward_mem_iff {W S} := by
    obtain ⟨ι, Z, φ, rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows, ofArrows_mem_smallEtaleTopology_iff,
      ofArrows_mem_smallEtaleTopology_iff]
    simp only [iteratedSliceEquiv_inverse_map_left]
    -- Both sides are now about the same morphisms of algebraic spaces, by `compose_map_left`, but
    -- their targets are written differently: as `W.left` and as `((compose _ _).obj W).left`.
    exact Iff.rfl

/-- For `V` étale over `F`, composition with `V ⟶ F` is continuous. -/
instance isContinuous_compose_hom :
    (compose V.hom V.prop).IsContinuous (smallEtaleTopology V.left) (smallEtaleTopology F) :=
  have := Functor.isContinuous_comp (iteratedSliceEquiv V).inverse (CategoryTheory.Over.forget V)
    (smallEtaleTopology V.left) ((smallEtaleTopology F).over V) (smallEtaleTopology F)
  Functor.isContinuous_of_iso (iteratedSliceEquivInverseCompForgetIso V)
    (smallEtaleTopology V.left) (smallEtaleTopology F)

/-- For `V` étale over `F`, composition with `V ⟶ F` is cocontinuous. -/
instance isCocontinuous_compose_hom :
    (compose V.hom V.prop).IsCocontinuous (smallEtaleTopology V.left) (smallEtaleTopology F) :=
  have := isCocontinuous_comp (L := smallEtaleTopology F) (iteratedSliceEquiv V).inverse
    (CategoryTheory.Over.forget V) (smallEtaleTopology V.left) ((smallEtaleTopology F).over V)
  Functor.IsCocontinuous.of_iso (iteratedSliceEquivInverseCompForgetIso V)

end Slice

section Compose

variable (f : F ⟶ G) (hf : IsEtaleSpace f.hom)

/-- **Composition with an étale morphism is continuous** for the étale topologies
(Stacks, Lemma 66.18.11 (03LP)). -/
@[stacks 03LP]
instance isContinuous_compose :
    (compose f hf).IsContinuous (smallEtaleTopology F) (smallEtaleTopology G) :=
  isContinuous_compose_hom (.mk f hf)

/-- **Composition with an étale morphism is cocontinuous**: a covering of `U ⟶ F ⟶ G` in the small
étale site of `G` is refined by the image of a covering of `U ⟶ F` in the small étale site of `F`
(Stacks, Lemma 66.18.11 (03LP)). -/
@[stacks 03LP]
instance isCocontinuous_compose :
    (compose f hf).IsCocontinuous (smallEtaleTopology F) (smallEtaleTopology G) :=
  isCocontinuous_compose_hom (.mk f hf)

end Compose

section Sheaves

variable (V : SmallEtale F) (A : Type v) [Category.{w} A]

/-- Sheaves on the slice of the small étale site of `F` over `V` are sheaves on the small étale
site of `V`. -/
noncomputable abbrev overSheafEquiv :
    Sheaf ((smallEtaleTopology F).over V) A ≌ Sheaf (smallEtaleTopology V.left) A :=
  (iteratedSliceEquiv V).sheafCongr _ _ A

/-- Restricting a sheaf on `F` to the slice over `V`, and regarding it as a sheaf on the small étale
site of `V`, is precomposing it with composition along `V ⟶ F`. -/
noncomputable def overPullbackCompOverSheafEquivIso :
    (smallEtaleTopology F).overPullback A V ⋙ (overSheafEquiv V A).functor ≅
      (compose V.hom V.prop).sheafPushforwardContinuous A (smallEtaleTopology V.left)
        (smallEtaleTopology F) :=
  letI := isContinuous_compose_hom V
  Functor.sheafPushforwardContinuousComp' (iteratedSliceEquivInverseCompForgetIso V) A
    (smallEtaleTopology V.left) ((smallEtaleTopology F).over V) (smallEtaleTopology F)

@[simp]
theorem overPullbackCompOverSheafEquivIso_hom_app_hom_app (P : Sheaf (smallEtaleTopology F) A)
    (W : (SmallEtale V.left)ᵒᵖ) :
    ((overPullbackCompOverSheafEquivIso V A).hom.app P).hom.app W =
      P.obj.map ((iteratedSliceEquivInverseCompForgetIso V).inv.app W.unop).op :=
  letI := isContinuous_compose_hom V
  Functor.sheafPushforwardContinuousComp'_hom_app_hom_app ..

@[simp]
theorem overPullbackCompOverSheafEquivIso_inv_app_hom_app (P : Sheaf (smallEtaleTopology F) A)
    (W : (SmallEtale V.left)ᵒᵖ) :
    ((overPullbackCompOverSheafEquivIso V A).inv.app P).hom.app W =
      P.obj.map ((iteratedSliceEquivInverseCompForgetIso V).hom.app W.unop).op :=
  letI := isContinuous_compose_hom V
  Functor.sheafPushforwardContinuousComp'_inv_app_hom_app ..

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

/-- Restricting a sheaf on `F` to the slice over `h_U`, and regarding it as a sheaf on the small
étale site of the scheme `U`, is precomposing it with `etaleRestrict a ha`. -/
noncomputable def overPullbackCompOverEtaleSheafEquivIso :
    (smallEtaleTopology F).overPullback A (.mk a ha) ⋙ (overEtaleSheafEquiv a ha A).functor ≅
      (etaleRestrict a ha).sheafPushforwardContinuous A U.smallEtaleTopology
        (smallEtaleTopology F) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (overPullbackCompOverSheafEquivIso (.mk a ha) A) _ ≪≫
      Functor.isoWhiskerLeft _ (eqToIso (etaleSheafEquiv_inverse U A)) ≪≫
        -- both functors are precomposition with the composite functor `etaleRestrict a ha`
        Iso.refl ((etaleRestrict a ha).sheafPushforwardContinuous A U.smallEtaleTopology
          (smallEtaleTopology F))

omit [HasLimitsOfSize.{0, 0} A] in
variable {a} in
/-- If the étale morphism `a : h_U ⟶ F` is surjective on points, every algebraic space étale over
`F` is covered by spaces with a morphism to `h_U` over `F`. -/
theorem coversTop_of_surjectiveOnPoints (h : SurjectiveOnPoints a.hom) :
    (smallEtaleTopology F).CoversTop fun _ : Unit ↦ SmallEtale.mk a ha := fun V ↦ by
  refine (mem_smallEtaleTopology_iff _).2 fun p ↦ ?_
  let W := (baseChange V.hom).obj (.mk a ha)
  have hW : SurjectiveOnPoints W.hom.hom := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback a V.hom).map toPresheaf) h
  obtain ⟨q, hq⟩ := SurjectiveOnPoints.iff_surjective_map.1 hW p
  exact ⟨(compose V.hom V.prop).obj W, MorphismProperty.Over.homMk W.hom, q,
    ⟨⟨⟩, ⟨(composeBaseChangeAdj V.hom V.prop).counit.app (.mk a ha)⟩⟩, hq⟩

omit [HasLimitsOfSize.{0, 0} A] in
variable {A} in
/-- **Isomorphisms of sheaves are detected on an étale atlas.** If `a : h_U ⟶ F` is étale and
surjective on points, a morphism of sheaves on the small étale site of `F` is an isomorphism if and
only if its restriction to the small étale site of `U` is. -/
theorem isIso_iff_isIso_etaleRestrict (h : SurjectiveOnPoints a.hom)
    {P Q : Sheaf (smallEtaleTopology F) A} (φ : P ⟶ Q) :
    IsIso φ ↔ IsIso (((etaleRestrict a ha).sheafPushforwardContinuous A U.smallEtaleTopology
      (smallEtaleTopology F)).map φ) := by
  refine ⟨fun _ ↦ inferInstance, fun hφ ↦ ?_⟩
  -- Schemes étale over `U` are dense in the small étale site of `h_U`, so the restriction of `φ`
  -- to `h_U` is an isomorphism.
  let ψ := ((compose a ha).sheafPushforwardContinuous A (smallEtaleTopology (ofScheme.obj U))
    (smallEtaleTopology F)).map φ
  let ψ' := ((toSmallEtale (ofScheme.obj U)).sheafPushforwardContinuous A
    (smallEtaleSchemeTopology _) (smallEtaleTopology _)).map ψ
  have hψ : IsIso ψ := by
    have := Functor.IsDenseSubsite.isCoverDense U.smallEtaleTopology
      (smallEtaleSchemeTopology (ofScheme.obj U)) (ofEtale U)
    have := Functor.IsDenseSubsite.isLocallyFull U.smallEtaleTopology
      (smallEtaleSchemeTopology (ofScheme.obj U)) (ofEtale U)
    have hψ' : IsIso ψ' := Functor.IsCoverDense.iso_of_restrict_iso (G := ofEtale U) ψ'
      (@Functor.map_isIso _ _ _ _ _ _ (sheafToPresheaf _ A) _ hφ)
    exact Functor.IsCoverDense.iso_of_restrict_iso (G := toSmallEtale (ofScheme.obj U)) ψ
      (Functor.map_isIso (sheafToPresheaf _ A) ψ')
  rw [Sheaf.isIso_iff_of_coversTop (coversTop_of_surjectiveOnPoints ha h), Unique.forall_iff,
    ← isIso_iff_of_reflects_iso _ (overSheafEquiv (.mk a ha) A).functor]
  exact (NatIso.isIso_map_iff (overPullbackCompOverSheafEquivIso (.mk a ha) A) φ).2 hψ

end Atlas

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
