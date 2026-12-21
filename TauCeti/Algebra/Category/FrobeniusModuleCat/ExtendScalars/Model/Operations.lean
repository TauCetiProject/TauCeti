/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Determinant
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Model.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.FiniteExact
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Preadditive
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Direct sums, tensor products, duals, and determinants on scalar extension models

This file equips `TauCeti.FrobeniusModuleCat.ScalarExtensionModel f hf` with its preadditive,
zero-object, binary-biproduct, symmetric monoidal, and rigid structures induced componentwise
through the categorical pullback instances. It shows that `ScalarExtensionModel.baseChange hsq` is
additive (hence preserves binary biproducts) and strong monoidal (and braided), with explicit
projections onto its source and target components. On cores, it constructs the determinant
endofunctor `detCore f hf` using functoriality of `detIso` and naturality of `extendScalarsDetIso`
from `Determinant.lean`. The natural isomorphism `detCoreBaseChangeIso` compares taking the
determinant before and after base change. The target map is scalar extension along `f'` of the
source map, conjugated by the two model comparisons.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoricalPullback MonoidalCategory TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section BaseChangeOperations

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {σ : R →+* R} {τ : S →+* S} {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f : R →+* S} {hf : f.comp σ = τ.comp f}
  {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {hi : i.comp σ = σ'.comp i}
  {j : S →+* S'} {hj : j.comp τ = τ'.comp j}

namespace ScalarExtensionModel

@[simp] theorem tensorObj_comparison (x y : ScalarExtensionModel f hf) :
    (x ⊗ y).comparison =
      (Functor.Monoidal.μIso (extendScalarsFiniteProjective f hf) x.fst y.fst).symm ≪≫
        tensorIso x.comparison y.comparison := by
  rw [comparison_eq_iso, tensorObj_iso, comparison_eq_iso, comparison_eq_iso]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.id_μ, Category.comp_id]

@[simp] theorem tensorUnit_comparison (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    (𝟙_ (ScalarExtensionModel f hf)).comparison =
      (Functor.Monoidal.εIso (extendScalarsFiniteProjective f hf)).symm := by
  rw [comparison_eq_iso, tensorUnit_iso]
  exact Iso.ext (Category.comp_id _)

@[simp] theorem rightDual_comparison (x : ScalarExtensionModel f hf) :
    xᘁ.comparison = dualIso x := by
  rw [comparison_eq_iso, rightDual_iso]

/-- Base change of scalar extension models is additive. -/
instance additive_baseChange (hsq : f'.comp i = j.comp f) :
    (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).Additive :=
  haveI : (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq ⋙ π₁ _ _).Additive :=
    by rw [baseChange_comp_π₁]; infer_instance
  haveI : (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq ⋙ π₂ _ _).Additive :=
    by rw [baseChange_comp_π₂]; infer_instance
  Functor.additive_of_comp_categoricalPullback_π _

/-- The comparison is monoidal, so the two scalar extension functors lift together. -/
instance baseChangeComparison_isMonoidal (hsq : f'.comp i = j.comp f) :
    NatTrans.IsMonoidal
      (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun x y ↦ by
    have h := NatTrans.IsMonoidal.tensor (τ := (extendScalarsFiniteProjectiveSquareIso
      (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom) x.fst y.fst
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    rw [Functor.LaxMonoidal.comp_μ, π₁_comp_μ, Functor.LaxMonoidal.comp_μ, π₂_comp_μ]
    simp only [Functor.comp_obj, Category.id_comp,
      Category.comp_id, Functor.LaxMonoidal.id_μ,
      baseChangeComparison_hom_app, comparison_eq_iso, tensorObj_fst, tensorObj_iso, Iso.trans_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, tensorIso_hom]
    -- Reduce the projected objects of the composite functors before applying naturality.
    erw [Category.assoc, reassoc_of% h, ← CategoryTheory.Functor.map_comp,
      Functor.Monoidal.μ_δ_assoc]
    simp only [Functor.id_obj]
    -- The second projection computes the tensor comparison on the target modules.
    erw [← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc]
    -- Tensoring the two comparison arrows computes componentwise in the pullback.
    rfl

/-- The strong monoidal structure on `baseChange hsq` lifts those of
`extendScalarsFiniteProjective i hi` and `extendScalarsFiniteProjective j hj`. -/
noncomputable instance baseChangeMonoidal (hsq : f'.comp i = j.comp f) :
    (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).Monoidal :=
  liftMonoidal _ _ (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)

/-- The source projection of the unit comparison for `baseChange`. -/
@[simp] theorem baseChange_ε_fst (hsq : f'.comp i = j.comp f) :
    (Functor.LaxMonoidal.ε (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).fst =
      Functor.LaxMonoidal.ε (extendScalarsFiniteProjective i hi) := by
  exact (liftMonoidal_ε_fst _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).trans
      (π₁_comp_ε _)

/-- The target projection of the unit comparison for `baseChange`. -/
@[simp] theorem baseChange_ε_snd (hsq : f'.comp i = j.comp f) :
    (Functor.LaxMonoidal.ε (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).snd =
      Functor.LaxMonoidal.ε (extendScalarsFiniteProjective j hj) := by
  exact (liftMonoidal_ε_snd _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).trans
      (π₂_comp_ε _)

/-- The source projection of the tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_μ_fst (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.LaxMonoidal.μ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).fst =
      Functor.LaxMonoidal.μ (extendScalarsFiniteProjective i hi) x.fst y.fst := by
  exact (liftMonoidal_μ_fst _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).trans
      (π₁_comp_μ _ x y)

/-- The target projection of the tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_μ_snd (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.LaxMonoidal.μ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).snd =
      Functor.LaxMonoidal.μ (extendScalarsFiniteProjective j hj) x.snd y.snd := by
  exact (liftMonoidal_μ_snd _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).trans
      (π₂_comp_μ _ x y)

/-- The source projection of the inverse unit comparison for `baseChange`. -/
@[simp] theorem baseChange_η_fst (hsq : f'.comp i = j.comp f) :
    (Functor.OplaxMonoidal.η (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).fst =
      Functor.OplaxMonoidal.η (extendScalarsFiniteProjective i hi) := by
  exact (liftMonoidal_η_fst _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).trans
      (π₁_comp_η _)

/-- The target projection of the inverse unit comparison for `baseChange`. -/
@[simp] theorem baseChange_η_snd (hsq : f'.comp i = j.comp f) :
    (Functor.OplaxMonoidal.η (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).snd =
      Functor.OplaxMonoidal.η (extendScalarsFiniteProjective j hj) := by
  exact (liftMonoidal_η_snd _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).trans
      (π₂_comp_η _)

/-- The source projection of the inverse tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_δ_fst (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.OplaxMonoidal.δ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).fst =
      Functor.OplaxMonoidal.δ (extendScalarsFiniteProjective i hi) x.fst y.fst := by
  exact (liftMonoidal_δ_fst _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).trans
      (π₁_comp_δ _ x y)

/-- The target projection of the inverse tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_δ_snd (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.OplaxMonoidal.δ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).snd =
      Functor.OplaxMonoidal.δ (extendScalarsFiniteProjective j hj) x.snd y.snd := by
  exact (liftMonoidal_δ_snd _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).trans
      (π₂_comp_δ _ x y)

@[simp] theorem baseChange_mapRightDualIso_hom_fst (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapRightDualIso x).hom.fst =
      ((extendScalarsFiniteProjective i hi).mapRightDualIso x.fst).hom := by
  let F := extendScalarsFiniteProjective i hi
  refine ExactPairing.rightHom_ext (X := F.obj x.fst) (Y := (F.obj x.fst)ᘁ) ?_
  refine Eq.trans ?_ (F.mapRightDualIso_hom_whiskerRight_evaluation x.fst).symm
  have h := congrArg (fun u ↦ u.fst)
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation
      (F := baseChange (hf' := hf') (hi := hi) (hj := hj) hsq) x)
  simp only [comp_fst, whiskerRight_fst, evaluation_fst, baseChange_μ_fst,
    baseChange_map_fst, baseChange_η_fst] at h
  exact h

@[simp] theorem baseChange_mapRightDualIso_hom_snd (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapRightDualIso x).hom.snd =
      ((extendScalarsFiniteProjective j hj).mapRightDualIso x.snd).hom := by
  let F := extendScalarsFiniteProjective j hj
  refine ExactPairing.rightHom_ext (X := F.obj x.snd) (Y := (F.obj x.snd)ᘁ) ?_
  refine Eq.trans ?_ (F.mapRightDualIso_hom_whiskerRight_evaluation x.snd).symm
  have h := congrArg (fun u ↦ u.snd)
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation
      (F := baseChange (hf' := hf') (hi := hi) (hj := hj) hsq) x)
  simp only [comp_snd, whiskerRight_snd, evaluation_snd, baseChange_μ_snd,
    baseChange_map_snd, baseChange_η_snd] at h
  exact h

/-- Base change of scalar extension models is braided monoidal. -/
noncomputable instance baseChangeBraided (hsq : f'.comp i = j.comp f) :
    (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).Braided :=
  liftBraided _ _ _ _ (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)

end ScalarExtensionModel

end BaseChangeOperations

section Determinant

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-- The determinant endofunctor on the core of scalar extension models. -/
-- The object must reduce in the types of the comparison and map projection equations.
@[expose] noncomputable def ScalarExtensionModel.detCore (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    Core (ScalarExtensionModel f hf) ⥤ Core (ScalarExtensionModel f hf) :=
  let coreFstIso {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
      x.of.fst.obj ≅ y.of.fst.obj :=
    (π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso
  let coreSndIso {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
      x.of.snd.obj ≅ y.of.snd.obj :=
    (π₂ _ _ ⋙ (isFiniteProjective τ).ι).mapIso a.iso
  { obj x :=
      ⟨ScalarExtensionModel.mk
        ⟨x.of.fst.obj.det, isFiniteProjective_det _⟩
        ⟨x.of.snd.obj.det, isFiniteProjective_det _⟩
        ((isFiniteProjective τ).isoMk
          (extendScalarsDetIso f hf x.of.fst.obj ≪≫
            detIso ((isFiniteProjective τ).ι.mapIso x.of.iso)))⟩
    map {x y} a :=
      ⟨mkIso ((isFiniteProjective σ).isoMk (detIso (coreFstIso a)))
        ((isFiniteProjective τ).isoMk (detIso (coreSndIso a)))
        (ObjectProperty.hom_ext _ <| by
          have hw : (extendScalars f hf).mapIso (coreFstIso a) ≪≫
              (isFiniteProjective τ).ι.mapIso y.of.iso =
              (isFiniteProjective τ).ι.mapIso x.of.iso ≪≫ coreSndIso a :=
            Iso.ext (congrArg (fun u ↦ u.hom) a.iso.hom.w)
          simp only [ScalarExtensionModel.mk, ObjectProperty.FullSubcategory.comp_hom,
            extendScalarsFiniteProjective_map_hom, ObjectProperty.isoMk_hom,
            ObjectProperty.homMk_hom, Iso.trans_hom, Functor.id_map]
          rw [← Category.assoc, extendScalarsDetIso_hom_naturality_iso, Category.assoc,
            ← detIso_trans_hom, Category.assoc, ← detIso_trans_hom, hw])⟩
    map_id _ := CoreHom.ext <| Iso.ext <| CategoricalPullback.hom_ext
      (ObjectProperty.hom_ext _ (detIso_refl_hom _)) (ObjectProperty.hom_ext _ (detIso_refl_hom _))
    map_comp a b := CoreHom.ext <| Iso.ext <| CategoricalPullback.hom_ext
      (ObjectProperty.hom_ext _ (detIso_trans_hom (coreFstIso a) (coreFstIso b)))
      (ObjectProperty.hom_ext _ (detIso_trans_hom (coreSndIso a) (coreSndIso b))) }

namespace ScalarExtensionModel

@[simp] theorem detCore_obj_fst (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCore f hf).obj x).of.fst.obj = x.of.fst.obj.det := (rfl)

@[simp] theorem detCore_obj_snd (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCore f hf).obj x).of.snd.obj = x.of.snd.obj.det := (rfl)

@[simp] theorem detCore_obj_iso (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    (isFiniteProjective τ).ι.mapIso ((detCore f hf).obj x).of.iso =
      extendScalarsDetIso f hf x.of.fst.obj ≪≫
        detIso (show (extendScalars f hf).obj x.of.fst.obj ≅ x.of.snd.obj from
          (isFiniteProjective τ).ι.mapIso x.of.iso) :=
  -- The inclusion forgets the finite-projectivity witness and preserves the underlying map.
  (Iso.ext rfl)

@[simp] theorem detCore_map_fst (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    (π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso ((detCore f hf).map a).iso =
      detIso (show x.of.fst.obj ≅ y.of.fst.obj from
        (π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso) :=
  -- The inclusion forgets the finite-projectivity witness and preserves the underlying map.
  (Iso.ext rfl)

@[simp] theorem detCore_map_snd (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    (π₂ _ _ ⋙ (isFiniteProjective τ).ι).mapIso ((detCore f hf).map a).iso =
      detIso (show x.of.snd.obj ≅ y.of.snd.obj from
        (π₂ _ _ ⋙ (isFiniteProjective τ).ι).mapIso a.iso) :=
  -- The inclusion forgets the finite-projectivity witness and preserves the underlying map.
  (Iso.ext rfl)

-- Including a finite-projective object leaves the underlying Frobenius module as the endpoint.
@[simp] theorem detCore_obj_comparison_hom (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCore f hf).obj x).of.comparison.hom.hom =
      (extendScalarsDetIso f hf x.of.fst.obj).hom ≫
        (detIso (show (extendScalars f hf).obj x.of.fst.obj ≅ x.of.snd.obj from
          (isFiniteProjective τ).ι.mapIso x.of.comparison)).hom := by
  rw [comparison_eq_iso, comparison_eq_iso]
  exact congrArg Iso.hom (detCore_obj_iso f hf x)

-- The composite projection and inclusion recover the underlying endpoints of the component.
@[simp] theorem detCore_map_hom_fst (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    ((detCore f hf).map a).iso.hom.fst.hom =
      (detIso (show x.of.fst.obj ≅ y.of.fst.obj from
        (π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso)).hom :=
  congrArg Iso.hom (detCore_map_fst f hf a)

@[simp] theorem detCore_map_hom_snd (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    ((detCore f hf).map a).iso.hom.snd.hom =
      (detIso (show x.of.snd.obj ≅ y.of.snd.obj from
        (π₂ _ _ ⋙ (isFiniteProjective τ).ι).mapIso a.iso)).hom :=
  congrArg Iso.hom (detCore_map_snd f hf a)

end ScalarExtensionModel

end Determinant
section DeterminantBaseChange

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {σ : R →+* R} {τ : S →+* S} {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f : R →+* S} {hf : f.comp σ = τ.comp f}
  {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {hi : i.comp σ = σ'.comp i}
  {j : S →+* S'} {hj : j.comp τ = τ'.comp j}

namespace ScalarExtensionModel

/-- Determinant commutes with base change. The target component is the scalar extension
along `f'` of the source component, conjugated by the comparisons of the two models. -/
noncomputable def detCoreBaseChangeIso (hsq : f'.comp i = j.comp f) :
    detCore f hf ⋙ (baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).core ≅
      (baseChange (hf := hf) (hi := hi) (hj := hj) hsq).core ⋙ detCore f' hf' :=
  NatIso.ofComponents (fun x ↦ Core.isoMk (isoOfFst
    ((isFiniteProjective σ').isoMk (extendScalarsDetIso i hi x.of.fst.obj)))) fun {x y} a ↦ by
      apply CoreHom.ext
      apply Iso.ext
      apply hom_ext_of_faithful
      simp only [coreCategory_comp_iso, Iso.trans_hom, comp_fst, Core.isoMk_hom_iso,
        isoOfFst_hom_fst]
      apply ObjectProperty.hom_ext
      exact extendScalarsDetIso_hom_naturality_iso (M := x.of.fst.obj) (N := y.of.fst.obj) i hi
        ((π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso)

@[simp] theorem detCoreBaseChangeIso_hom_app_fst (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app x).iso.hom.fst.hom =
      (extendScalarsDetIso i hi x.of.fst.obj).hom := by
  simp only [detCoreBaseChangeIso, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso,
    isoOfFst_hom_fst]
  -- The underlying map of the full-subcategory isoMk is its original morphism.
  rfl

@[simp] theorem detCoreBaseChangeIso_hom_app_snd (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    let B := baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app x).iso.hom.snd =
      (B.obj ((detCore f hf).obj x).of).comparison.inv ≫
        (extendScalarsFiniteProjective f' hf').map
          ((isFiniteProjective σ').isoMk (extendScalarsDetIso i hi x.of.fst.obj)).hom ≫
            ((detCore f' hf').obj (B.core.obj x)).of.comparison.hom := by
  simp only [detCoreBaseChangeIso, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso,
    isoOfFst_hom_snd, comparison_eq_iso]
  -- The inclusion forgets the proof in isoMk, and the composite mapIso uses the same map.
  rfl

end ScalarExtensionModel

end DeterminantBaseChange


end TauCeti.FrobeniusModuleCat
