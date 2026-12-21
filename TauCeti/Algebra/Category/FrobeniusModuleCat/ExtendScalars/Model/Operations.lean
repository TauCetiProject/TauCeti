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

/-- Base change of scalar extension models is additive. -/
instance additive_baseChange (hsq : f'.comp i = j.comp f) :
    (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).Additive :=
  haveI : (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq ⋙ π₁ _ _).Additive :=
    by rw [baseChange_comp_π₁]; infer_instance
  haveI : (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq ⋙ π₂ _ _).Additive :=
    by rw [baseChange_comp_π₂]; infer_instance
  Functor.additive_of_comp_categoricalPullback_π _

instance baseChangeComparison_isMonoidal (hsq : f'.comp i = j.comp f) :
    NatTrans.IsMonoidal
      (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun x y ↦ by
    have h := NatTrans.IsMonoidal.tensor (τ := (extendScalarsFiniteProjectiveSquareIso
      (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom) x.fst y.fst
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    simp only [Functor.LaxMonoidal.comp_μ, π₁_μ, π₂_μ, Functor.comp_obj,
      Category.comp_id, Functor.LaxMonoidal.id_μ, Functor.id_map,
      baseChangeComparison_hom_app, tensorObj_fst, tensorObj_iso, Iso.trans_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, tensorIso_hom]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.comp_id, Category.assoc, Category.id_comp]
    erw [reassoc_of% h, ← CategoryTheory.Functor.map_comp, Functor.Monoidal.μ_δ_assoc]
    simp only [Functor.id_obj]
    erw [← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc]
    rfl

/-- The strong monoidal structure on scalar extension models is the lift of both projections. -/
noncomputable instance baseChangeMonoidal (hsq : f'.comp i = j.comp f) :
    (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).Monoidal :=
  liftMonoidal _ _ (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)

/-- The source projection of the unit comparison for `baseChange`. -/
@[simp] theorem baseChange_ε_fst (hsq : f'.comp i = j.comp f) :
    (Functor.LaxMonoidal.ε (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).fst =
      Functor.LaxMonoidal.ε (extendScalarsFiniteProjective i hi) := by
  change Functor.LaxMonoidal.ε
      (π₁ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective i hi) = _
  simp only [Functor.LaxMonoidal.comp_ε, π₁_ε]
  erw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The target projection of the unit comparison for `baseChange`. -/
@[simp] theorem baseChange_ε_snd (hsq : f'.comp i = j.comp f) :
    (Functor.LaxMonoidal.ε (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).snd =
      Functor.LaxMonoidal.ε (extendScalarsFiniteProjective j hj) := by
  change Functor.LaxMonoidal.ε
      (π₂ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective j hj) = _
  simp only [Functor.LaxMonoidal.comp_ε, π₂_ε]
  erw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The source projection of the tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_μ_fst (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.LaxMonoidal.μ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).fst =
      Functor.LaxMonoidal.μ (extendScalarsFiniteProjective i hi) x.fst y.fst := by
  change Functor.LaxMonoidal.μ
      (π₁ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective i hi) x y = _
  simp only [Functor.LaxMonoidal.comp_μ, π₁_μ]
  erw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The target projection of the tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_μ_snd (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.LaxMonoidal.μ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).snd =
      Functor.LaxMonoidal.μ (extendScalarsFiniteProjective j hj) x.snd y.snd := by
  change Functor.LaxMonoidal.μ
      (π₂ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective j hj) x y = _
  simp only [Functor.LaxMonoidal.comp_μ, π₂_μ]
  erw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The source projection of the inverse unit comparison for `baseChange`. -/
@[simp] theorem baseChange_η_fst (hsq : f'.comp i = j.comp f) :
    (Functor.OplaxMonoidal.η (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).fst =
      Functor.OplaxMonoidal.η (extendScalarsFiniteProjective i hi) := by
  change Functor.OplaxMonoidal.η
      (π₁ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective i hi) = _
  simp only [Functor.OplaxMonoidal.comp_η, π₁_η]
  erw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The target projection of the inverse unit comparison for `baseChange`. -/
@[simp] theorem baseChange_η_snd (hsq : f'.comp i = j.comp f) :
    (Functor.OplaxMonoidal.η (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).snd =
      Functor.OplaxMonoidal.η (extendScalarsFiniteProjective j hj) := by
  change Functor.OplaxMonoidal.η
      (π₂ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective j hj) = _
  simp only [Functor.OplaxMonoidal.comp_η, π₂_η]
  erw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The source projection of the inverse tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_δ_fst (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.OplaxMonoidal.δ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).fst =
      Functor.OplaxMonoidal.δ (extendScalarsFiniteProjective i hi) x.fst y.fst := by
  change Functor.OplaxMonoidal.δ
      (π₁ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective i hi) x y = _
  simp only [Functor.OplaxMonoidal.comp_δ, π₁_δ]
  erw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The target projection of the inverse tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_δ_snd (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.OplaxMonoidal.δ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).snd =
      Functor.OplaxMonoidal.δ (extendScalarsFiniteProjective j hj) x.snd y.snd := by
  change Functor.OplaxMonoidal.δ
      (π₂ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective j hj) x y = _
  simp only [Functor.OplaxMonoidal.comp_δ, π₂_δ]
  erw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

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
along `f'` of
the source component, conjugated by the comparisons of the two models. -/
noncomputable def detCoreBaseChangeIso (hsq : f'.comp i = j.comp f) :
    detCore f hf ⋙ (baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).core ≅
      (baseChange (hf := hf) (hi := hi) (hj := hj) hsq).core ⋙ detCore f' hf' :=
  NatIso.ofComponents (fun x ↦ Core.isoMk (isoOfFst
    ((isFiniteProjective σ').isoMk (extendScalarsDetIso i hi x.of.fst.obj)))) fun {x y} a ↦ by
      apply CoreHom.ext
      apply Iso.ext
      apply hom_ext_of_faithful
      erw [coreCategory_comp_iso, coreCategory_comp_iso, Iso.trans_hom, Iso.trans_hom,
        comp_fst, comp_fst]
      erw [isoOfFst_hom_fst, isoOfFst_hom_fst]
      apply ObjectProperty.hom_ext
      exact extendScalarsDetIso_hom_naturality_iso (M := x.of.fst.obj) (N := y.of.fst.obj) i hi
        ((π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso)

@[simp] theorem detCoreBaseChangeIso_hom_app_fst (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app x).iso.hom.fst.hom =
      (extendScalarsDetIso i hi x.of.fst.obj).hom := by
  simp only [detCoreBaseChangeIso, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso,
    isoOfFst_hom_fst]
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
  rfl

end ScalarExtensionModel

end DeterminantBaseChange


end TauCeti.FrobeniusModuleCat
