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

/-!
# Direct sums, tensor products, duals, and determinants on scalar extension models

This file equips `TauCeti.FrobeniusModuleCat.ScalarExtensionModel f hf` with its preadditive,
zero-object, binary-biproduct, symmetric monoidal, and rigid structures induced componentwise
through the categorical pullback instances. It shows that `ScalarExtensionModel.baseChange hsq` is
additive (hence preserves binary biproducts) and strong monoidal (and braided), with explicit
projections onto its source and target components. On cores, it constructs the determinant
endofunctor `detCore f hf` using functoriality of `detIso` and naturality of `extendScalarsDetIso`
from `Determinant.lean`. It records the component formulas for this endofunctor.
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
    inferInstanceAs ((π₁ _ _ ⋙ extendScalarsFiniteProjective i hi).Additive)
  haveI : (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq ⋙ π₂ _ _).Additive :=
    inferInstanceAs ((π₂ _ _ ⋙ extendScalarsFiniteProjective j hj).Additive)
  Functor.additive_of_comp_categoricalPullback_π _

private lemma baseChange_εIso_w (hsq : f'.comp i = j.comp f) :
    (extendScalarsFiniteProjective f' hf').map
        (Functor.Monoidal.εIso (extendScalarsFiniteProjective i hi)).hom ≫
      ((baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).obj
        (𝟙_ (ScalarExtensionModel f hf))).iso.hom =
      (𝟙_ (ScalarExtensionModel f' hf')).iso.hom ≫
      (𝟭 (isFiniteProjective τ').FullSubcategory).map
        (Functor.Monoidal.εIso (extendScalarsFiniteProjective j hj)).hom := by
  have h := NatTrans.IsMonoidal.unit
    (τ := (extendScalarsFiniteProjectiveSquareIso
      (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom)
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at h
  have hw : (extendScalarsFiniteProjective f' hf').map
        (Functor.LaxMonoidal.ε (extendScalarsFiniteProjective i hi)) ≫
      ((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).app
        (𝟙_ (isFiniteProjective σ).FullSubcategory) ≪≫
        (extendScalarsFiniteProjective j hj).mapIso (𝟙_ (ScalarExtensionModel f hf)).iso).hom =
      (𝟙_ (ScalarExtensionModel f' hf')).iso.hom ≫
        Functor.LaxMonoidal.ε (extendScalarsFiniteProjective j hj) := by
    apply (cancel_epi (Functor.LaxMonoidal.ε (extendScalarsFiniteProjective f' hf'))).mp
    simp only [tensorUnit_iso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
      Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv, Functor.LaxMonoidal.id_ε,
      Category.comp_id]
    rw [reassoc_of% h, ← CategoryTheory.Functor.map_comp, Functor.Monoidal.ε_η,
      CategoryTheory.Functor.map_id, Category.comp_id, Functor.Monoidal.ε_η_assoc]
  rw [← comparison_eq_iso, baseChange_obj_comparison, comparison_eq_iso]
  exact hw

private lemma baseChange_μIso_w (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (extendScalarsFiniteProjective f' hf').map
        (Functor.Monoidal.μIso (extendScalarsFiniteProjective i hi) x.fst y.fst).hom ≫
      ((baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).obj (x ⊗ y)).iso.hom =
      ((baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).obj x ⊗
        (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).obj y).iso.hom ≫
      (𝟭 (isFiniteProjective τ').FullSubcategory).map
        (Functor.Monoidal.μIso (extendScalarsFiniteProjective j hj) x.snd y.snd).hom := by
  let I := extendScalarsFiniteProjective i hi
  let J := extendScalarsFiniteProjective j hj
  let F' := extendScalarsFiniteProjective f' hf'
  let e := extendScalarsFiniteProjectiveSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) x.fst y.fst
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h
  have hw : F'.map (Functor.LaxMonoidal.μ I x.fst y.fst) ≫
      (e.app (x.fst ⊗ y.fst) ≪≫ J.mapIso (x ⊗ y).iso).hom =
      ((Functor.Monoidal.μIso F' (I.obj x.fst) (I.obj y.fst)).symm ≪≫
        tensorIso (e.app x.fst ≪≫ J.mapIso x.iso) (e.app y.fst ≪≫ J.mapIso y.iso) ≪≫
        Functor.Monoidal.μIso (𝟭 _) (J.obj x.snd) (J.obj y.snd)).hom ≫
      Functor.LaxMonoidal.μ J x.snd y.snd := by
    apply (cancel_epi (Functor.LaxMonoidal.μ F' (I.obj x.fst) (I.obj y.fst))).mp
    simp only [tensorObj_iso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
      tensorIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
      Functor.LaxMonoidal.id_μ, Category.comp_id, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    dsimp only [I, J, F', e] at h ⊢
    rw [reassoc_of% h, ← CategoryTheory.Functor.map_comp, Functor.Monoidal.μ_δ_assoc]
    simp only [Functor.id_obj, Category.id_comp]
    rw [← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc]
  have hcomp (z : ScalarExtensionModel f hf) :
      ((baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).obj z).iso =
        e.app z.fst ≪≫ J.mapIso z.iso := by
    rw [← comparison_eq_iso, baseChange_obj_comparison, comparison_eq_iso]
  rw [tensorObj_iso, hcomp (x ⊗ y), hcomp x, hcomp y]
  exact hw

/-- The strong monoidal structure on `ScalarExtensionModel.baseChange`. -/
noncomputable instance baseChangeMonoidal (hsq : f'.comp i = j.comp f) :
    (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).Monoidal :=
  let I := extendScalarsFiniteProjective i hi
  let J := extendScalarsFiniteProjective j hj
  Functor.CoreMonoidal.toMonoidal
    { εIso := mkIso (Functor.Monoidal.εIso I) (Functor.Monoidal.εIso J)
        (by exact baseChange_εIso_w (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)
      μIso := fun x y ↦ mkIso (Functor.Monoidal.μIso I x.fst y.fst)
        (Functor.Monoidal.μIso J x.snd y.snd)
        (by exact baseChange_μIso_w (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq x y)
      μIso_hom_natural_left := fun a _ ↦
        CategoricalPullback.hom_ext (Functor.LaxMonoidal.μ_natural_left I a.fst _)
          (Functor.LaxMonoidal.μ_natural_left J a.snd _)
      μIso_hom_natural_right := fun _ a ↦
        CategoricalPullback.hom_ext (Functor.LaxMonoidal.μ_natural_right I _ a.fst)
          (Functor.LaxMonoidal.μ_natural_right J _ a.snd)
      associativity := fun x y z ↦
        CategoricalPullback.hom_ext (Functor.LaxMonoidal.associativity I x.fst y.fst z.fst)
          (Functor.LaxMonoidal.associativity J x.snd y.snd z.snd)
      left_unitality := fun x ↦
        CategoricalPullback.hom_ext (Functor.LaxMonoidal.left_unitality I x.fst)
          (Functor.LaxMonoidal.left_unitality J x.snd)
      right_unitality := fun x ↦
        CategoricalPullback.hom_ext (Functor.LaxMonoidal.right_unitality I x.fst)
          (Functor.LaxMonoidal.right_unitality J x.snd) }

/-- The source projection of the unit comparison for `baseChange`. -/
@[simp] theorem baseChange_ε_fst (hsq : f'.comp i = j.comp f) :
    (Functor.LaxMonoidal.ε (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).fst =
      Functor.LaxMonoidal.ε (extendScalarsFiniteProjective i hi) := by rfl

/-- The target projection of the unit comparison for `baseChange`. -/
@[simp] theorem baseChange_ε_snd (hsq : f'.comp i = j.comp f) :
    (Functor.LaxMonoidal.ε (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).snd =
      Functor.LaxMonoidal.ε (extendScalarsFiniteProjective j hj) := by rfl

/-- The source projection of the tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_μ_fst (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.LaxMonoidal.μ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).fst =
      Functor.LaxMonoidal.μ (extendScalarsFiniteProjective i hi) x.fst y.fst := by rfl

/-- The target projection of the tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_μ_snd (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.LaxMonoidal.μ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).snd =
      Functor.LaxMonoidal.μ (extendScalarsFiniteProjective j hj) x.snd y.snd := by rfl

/-- The source projection of the inverse unit comparison for `baseChange`. -/
@[simp] theorem baseChange_η_fst (hsq : f'.comp i = j.comp f) :
    (Functor.OplaxMonoidal.η (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).fst =
      Functor.OplaxMonoidal.η (extendScalarsFiniteProjective i hi) := by rfl

/-- The target projection of the inverse unit comparison for `baseChange`. -/
@[simp] theorem baseChange_η_snd (hsq : f'.comp i = j.comp f) :
    (Functor.OplaxMonoidal.η (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)).snd =
      Functor.OplaxMonoidal.η (extendScalarsFiniteProjective j hj) := by rfl

/-- The source projection of the inverse tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_δ_fst (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.OplaxMonoidal.δ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).fst =
      Functor.OplaxMonoidal.δ (extendScalarsFiniteProjective i hi) x.fst y.fst := by rfl

/-- The target projection of the inverse tensor comparison for `baseChange`. -/
@[simp] theorem baseChange_δ_snd (hsq : f'.comp i = j.comp f) (x y : ScalarExtensionModel f hf) :
    (Functor.OplaxMonoidal.δ
      (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y).snd =
      Functor.OplaxMonoidal.δ (extendScalarsFiniteProjective j hj) x.snd y.snd := by rfl

/-- Base change of scalar extension models is braided monoidal. -/
noncomputable instance baseChangeBraided (hsq : f'.comp i = j.comp f) :
    (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).Braided where
  braided x y := CategoricalPullback.hom_ext
    (by
      dsimp only [CategoricalPullback.comp_fst, baseChange_map_fst, baseChange_μ_fst]
      exact Functor.LaxBraided.braided (F := extendScalarsFiniteProjective i hi) x.fst y.fst)
    (by
      dsimp only [CategoricalPullback.comp_snd, baseChange_map_snd, baseChange_μ_snd]
      exact Functor.LaxBraided.braided (F := extendScalarsFiniteProjective j hj) x.snd y.snd)

end ScalarExtensionModel

end BaseChangeOperations

section Determinant

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-- The determinant endofunctor on the core of scalar extension models. -/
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

/-- A model morphism is determined by its source component. -/
theorem hom_ext_fst {x y : ScalarExtensionModel f hf} {a b : x ⟶ y} (h : a.fst = b.fst) :
    a = b := by
  refine CategoricalPullback.hom_ext h ?_
  apply (cancel_epi x.comparison.hom).mp
  rw [← map_fst_comp_comparison, ← map_fst_comp_comparison, h]

/-- Lift an isomorphism of sources to models by transport through their comparisons. -/
@[expose] noncomputable def isoOfFst {x y : ScalarExtensionModel f hf} (e : x.fst ≅ y.fst) :
    x ≅ y :=
  mkIso e (x.comparison.symm ≪≫ (extendScalarsFiniteProjective f hf).mapIso e ≪≫ y.comparison)
    (by simp [comparison_eq_iso])

/-- Determinant commutes with base change. The target component is the scalar extension of
the source comparison transported along the two model identifications. -/
@[expose] noncomputable def detCoreBaseChangeIso (hsq : f'.comp i = j.comp f) :
    detCore f hf ⋙ (baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).core ≅
      (baseChange (hf := hf) (hi := hi) (hj := hj) hsq).core ⋙ detCore f' hf' :=
  NatIso.ofComponents (fun x ↦ Core.isoMk (isoOfFst
    ((isFiniteProjective σ').isoMk (extendScalarsDetIso i hi x.of.fst.obj)))) fun {x y} a ↦ by
      apply CoreHom.ext
      apply Iso.ext
      apply hom_ext_fst
      apply ObjectProperty.hom_ext
      exact extendScalarsDetIso_hom_naturality_iso (M := x.of.fst.obj) (N := y.of.fst.obj) i hi
        ((π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso)

@[simp] theorem detCoreBaseChangeIso_hom_app_fst (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app x).iso.hom.fst.hom =
      (extendScalarsDetIso i hi x.of.fst.obj).hom := (rfl)

@[simp] theorem detCoreBaseChangeIso_hom_app_snd (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    let B := baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app x).iso.hom.snd =
      (B.obj ((detCore f hf).obj x).of).comparison.inv ≫
        (extendScalarsFiniteProjective f' hf').map
          ((isFiniteProjective σ').isoMk (extendScalarsDetIso i hi x.of.fst.obj)).hom ≫
            ((detCore f' hf').obj (B.core.obj x)).of.comparison.hom := (rfl)

end ScalarExtensionModel

end DeterminantBaseChange


end TauCeti.FrobeniusModuleCat
