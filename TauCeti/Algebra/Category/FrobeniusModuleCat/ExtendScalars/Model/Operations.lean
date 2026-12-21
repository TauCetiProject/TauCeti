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
determinant before and after base change. The first component is `extendScalarsDetIso i hi`
and the second is `extendScalarsDetIso j hj`.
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

/-- The direct sum model compares the two summands by their biproduct map. -/
@[simp] theorem biprod_comparison (x y : ScalarExtensionModel f hf) :
    (x ⊞ y).comparison =
      ((extendScalarsFiniteProjective f hf).mapIso ((π₁ _ _).mapBiprod x y) ≪≫
        (extendScalarsFiniteProjective f hf).mapBiprod x.fst y.fst) ≪≫
      biprod.mapIso x.comparison y.comparison ≪≫ ((π₂ _ _).mapBiprod x y).symm := by
  simp only [comparison_eq_iso, biprod_iso, Functor.mapBiprod_id]
  -- The identity functor fixes the second biproduct comparison.
  erw [Iso.trans_refl]
  rfl

/-- The tensor model compares the two factors by tensoring their comparisons. -/
@[simp] theorem tensorObj_comparison (x y : ScalarExtensionModel f hf) :
    (x ⊗ y).comparison =
      (Functor.Monoidal.μIso (extendScalarsFiniteProjective f hf) x.fst y.fst).symm ≪≫
        tensorIso x.comparison y.comparison := by
  rw [comparison_eq_iso, tensorObj_iso, comparison_eq_iso, comparison_eq_iso]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.id_μ, Category.comp_id]

/-- The unit model uses the monoidal unit comparison for scalar extension. -/
@[simp] theorem tensorUnit_comparison (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    (𝟙_ (ScalarExtensionModel f hf)).comparison =
      (Functor.Monoidal.εIso (extendScalarsFiniteProjective f hf)).symm := by
  rw [comparison_eq_iso, tensorUnit_iso]
  exact Iso.ext (Category.comp_id _)

/-- The dual model uses the right dual of the inverse comparison. -/
@[simp] theorem rightDual_comparison (x : ScalarExtensionModel f hf) :
    xᘁ.comparison = (extendScalarsFiniteProjective f hf).mapRightDualIso x.fst ≪≫
      x.comparison.rightAdjointMate.symm := by
  rw [comparison_eq_iso, rightDual_iso, dualIso_eq_mapRightDualIso,
    Functor.mapRightDualIso_id, Iso.refl_symm, comparison_eq_iso]
  -- The codomain of the dual comparison reduces through the identity functor.
  erw [Iso.trans_refl]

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
    -- Reduce both projections so the tensor comparison has source objects x.fst and y.fst.
    dsimp only [π₁, π₂, Functor.id_obj] at h ⊢
    rw [Category.assoc, reassoc_of% h, ← CategoryTheory.Functor.map_comp,
      Functor.Monoidal.μ_δ_assoc]
    -- Naturality uses the underlying target objects of the two comparison arrows.
    rw [← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc]
    exact congrArg (_ ≫ ·) (Functor.id_map
      (Functor.LaxMonoidal.μ (extendScalarsFiniteProjective j hj) x.snd y.snd)).symm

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

/-- The first projection of the right-dual comparison is scalar extension’s comparison. -/
theorem baseChange_mapRightDualIso_fst (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    (π₁ _ _).mapIso ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapRightDualIso x) =
      (extendScalarsFiniteProjective i hi).mapRightDualIso x.fst := by
  have he := liftMonoidal_mapRightDualIso_fst _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x
  rw [Functor.mapRightDualIso_comp] at he
  -- The projection of the base-changed dual reduces to the dual of the scalar-extended component.
  erw [π₁_mapRightDualIso, Functor.mapIso_refl, Iso.refl_trans] at he
  exact he

/-- The second projection of the right-dual comparison is scalar extension’s comparison. -/
theorem baseChange_mapRightDualIso_snd (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    (π₂ _ _).mapIso ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapRightDualIso x) =
      (extendScalarsFiniteProjective j hj).mapRightDualIso x.snd := by
  have he := liftMonoidal_mapRightDualIso_snd _ _
    (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x
  rw [Functor.mapRightDualIso_comp] at he
  -- The projection of the base-changed dual reduces to the dual of the scalar-extended component.
  erw [π₂_mapRightDualIso, Functor.mapIso_refl, Iso.refl_trans] at he
  exact he

/-- The first component of the forward dual comparison is scalar extension’s dual map. -/
@[simp] theorem baseChange_mapRightDualIso_hom_fst (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapRightDualIso x).hom.fst =
      ((extendScalarsFiniteProjective i hi).mapRightDualIso x.fst).hom :=
  congrArg Iso.hom (baseChange_mapRightDualIso_fst (hf' := hf') (hi := hi) (hj := hj) hsq x)

/-- The second component of the forward dual comparison is scalar extension’s dual map. -/
@[simp] theorem baseChange_mapRightDualIso_hom_snd (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapRightDualIso x).hom.snd =
      ((extendScalarsFiniteProjective j hj).mapRightDualIso x.snd).hom :=
  congrArg Iso.hom (baseChange_mapRightDualIso_snd (hf' := hf') (hi := hi) (hj := hj) hsq x)

/-- The first component of the inverse dual comparison is scalar extension’s dual map. -/
@[simp] theorem baseChange_mapRightDualIso_inv_fst (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapRightDualIso x).inv.fst =
      ((extendScalarsFiniteProjective i hi).mapRightDualIso x.fst).inv :=
  congrArg Iso.inv (baseChange_mapRightDualIso_fst (hf' := hf') (hi := hi) (hj := hj) hsq x)

/-- The second component of the inverse dual comparison is scalar extension’s dual map. -/
@[simp] theorem baseChange_mapRightDualIso_inv_snd (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapRightDualIso x).inv.snd =
      ((extendScalarsFiniteProjective j hj).mapRightDualIso x.snd).inv :=
  congrArg Iso.inv (baseChange_mapRightDualIso_snd (hf' := hf') (hi := hi) (hj := hj) hsq x)

-- The endpoints of the comparison depend on the functor, so transport both at once.
private theorem mapBiprod_congr {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (h : F = G)
    (x y : C) [HasBinaryBiproduct x y]
    [PreservesBinaryBiproduct x y F] [PreservesBinaryBiproduct x y G] :
    HEq (F.mapBiprod x y) (G.mapBiprod x y) := by
  subst G
  exact HEq.rfl

/-- The projection π₁ carries the biproduct comparison to scalar extension. -/
theorem baseChange_mapBiprod_π₁ (hsq : f'.comp i = j.comp f)
    (x y : ScalarExtensionModel f hf) :
    (π₁ _ _).mapIso ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapBiprod x y) ≪≫
      (π₁ _ _).mapBiprod
        ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).obj x)
        ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).obj y) =
      (extendScalarsFiniteProjective i hi).mapIso ((π₁ _ _).mapBiprod x y) ≪≫
        (extendScalarsFiniteProjective i hi).mapBiprod x.fst y.fst := by
  let B := baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
  refine (B.mapBiprod_comp (π₁ _ _) x y).symm.trans ?_
  refine Eq.trans ?_ ((π₁ _ _).mapBiprod_comp (extendScalarsFiniteProjective i hi) x y)
  exact eq_of_heq (mapBiprod_congr
    (baseChange_comp_π₁ (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y)

/-- The projection π₂ carries the biproduct comparison to scalar extension. -/
theorem baseChange_mapBiprod_π₂ (hsq : f'.comp i = j.comp f)
    (x y : ScalarExtensionModel f hf) :
    (π₂ _ _).mapIso ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).mapBiprod x y) ≪≫
      (π₂ _ _).mapBiprod
        ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).obj x)
        ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).obj y) =
      (extendScalarsFiniteProjective j hj).mapIso ((π₂ _ _).mapBiprod x y) ≪≫
        (extendScalarsFiniteProjective j hj).mapBiprod x.snd y.snd := by
  let B := baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
  refine (B.mapBiprod_comp (π₂ _ _) x y).symm.trans ?_
  refine Eq.trans ?_ ((π₂ _ _).mapBiprod_comp (extendScalarsFiniteProjective j hj) x y)
  exact eq_of_heq (mapBiprod_congr
    (baseChange_comp_π₂ (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq) x y)

/-- Base change of scalar extension models is braided monoidal. -/
noncomputable instance baseChangeBraided (hsq : f'.comp i = j.comp f) :
    (baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).Braided :=
  liftBraided _ _ _ _ (baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)

end ScalarExtensionModel

end BaseChangeOperations

section Determinant

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-- The comparison after forgetting the finite projectivity witnesses. The source of the
restricted scalar extension reduces to the ordinary scalar extension of the underlying object. -/
noncomputable def ScalarExtensionModel.underlyingComparison {f : R →+* S}
    {hf : f.comp σ = τ.comp f} (x : ScalarExtensionModel f hf) :
    (extendScalars f hf).obj x.fst.obj ≅ x.snd.obj :=
  (isFiniteProjective τ).ι.mapIso x.iso

private theorem detCore_map_w (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    let u : x.of.fst.obj ≅ y.of.fst.obj := (π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso
    let v : x.of.snd.obj ≅ y.of.snd.obj := (π₂ _ _ ⋙ (isFiniteProjective τ).ι).mapIso a.iso
    (extendScalars f hf).map (detIso u).hom ≫ (extendScalarsDetIso f hf y.of.fst.obj).hom ≫
        (detIso y.of.underlyingComparison).hom =
      ((extendScalarsDetIso f hf x.of.fst.obj).hom ≫
        (detIso x.of.underlyingComparison).hom) ≫ (detIso v).hom := by
  intro u v
  unfold ScalarExtensionModel.underlyingComparison
  have hw : (extendScalars f hf).mapIso u ≪≫
      (isFiniteProjective τ).ι.mapIso y.of.iso =
      (isFiniteProjective τ).ι.mapIso x.of.iso ≪≫ v := by
    apply Iso.ext
    change (extendScalars f hf).map u.hom ≫ y.of.iso.hom.hom =
      x.of.iso.hom.hom ≫ v.hom
    have h := congrArg (fun u ↦ u.hom) a.iso.hom.w
    simp only [u, v, Functor.mapIso_hom, Functor.comp_map, π₁_map, π₂_map]
    simp only [ObjectProperty.FullSubcategory.comp_hom, extendScalarsFiniteProjective_map_hom,
      Functor.id_map] at h
    -- The inclusion maps are the underlying morphisms of the full subcategory.
    exact h
  rw [← Category.assoc, extendScalarsDetIso_hom_naturality_iso, Category.assoc,
    ← Iso.trans_hom, ← detIso_trans, hw,
    detIso_trans (N := x.of.snd.obj), Iso.trans_hom, Category.assoc]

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
          simp only [ScalarExtensionModel.mk, ObjectProperty.FullSubcategory.comp_hom,
            extendScalarsFiniteProjective_map_hom, ObjectProperty.isoMk_hom,
            ObjectProperty.homMk_hom, Iso.trans_hom, Functor.id_map]
          exact detCore_map_w f hf a)⟩
    map_id _ := CoreHom.ext <| Iso.ext <| CategoricalPullback.hom_ext
      (ObjectProperty.hom_ext _ (congrArg Iso.hom (detIso_refl _)))
      (ObjectProperty.hom_ext _ (congrArg Iso.hom (detIso_refl _)))
    map_comp a b := CoreHom.ext <| Iso.ext <| CategoricalPullback.hom_ext
      (ObjectProperty.hom_ext _ (congrArg Iso.hom (detIso_trans (coreFstIso a) (coreFstIso b))))
      (ObjectProperty.hom_ext _ (congrArg Iso.hom (detIso_trans (coreSndIso a) (coreSndIso b)))) }

namespace ScalarExtensionModel

@[simp] theorem detCore_obj_fst (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCore f hf).obj x).of.fst.obj = x.of.fst.obj.det := (rfl)

@[simp] theorem detCore_obj_snd (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCore f hf).obj x).of.snd.obj = x.of.snd.obj.det := (rfl)

@[simp] theorem detCore_obj_comparison (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    (isFiniteProjective τ).ι.mapIso ((detCore f hf).obj x).of.comparison =
      extendScalarsDetIso f hf x.of.fst.obj ≪≫
        detIso x.of.underlyingComparison :=
  by
    rw [underlyingComparison, comparison_eq_iso]
    -- The inclusion forgets the projectivity witnesses added by isoMk, retaining its hom.
    exact Iso.ext rfl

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

/-- The determinant comparison applies the determinant to the model comparison. -/
@[simp] theorem detCore_obj_comparison_hom (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCore f hf).obj x).of.comparison.hom.hom =
      (extendScalarsDetIso f hf x.of.fst.obj).hom ≫
        (detIso x.of.underlyingComparison).hom := by
  exact congrArg Iso.hom (detCore_obj_comparison f hf x)

/-- The first component of the induced forward map is the determinant of that component. -/
@[simp] theorem detCore_map_hom_fst (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    ((detCore f hf).map a).iso.hom.fst.hom =
      (detIso (show x.of.fst.obj ≅ y.of.fst.obj from
        (π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso)).hom :=
  congrArg Iso.hom (detCore_map_fst f hf a)

/-- The second component of the induced forward map is the determinant of that component. -/
@[simp] theorem detCore_map_hom_snd (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    ((detCore f hf).map a).iso.hom.snd.hom =
      (detIso (show x.of.snd.obj ≅ y.of.snd.obj from
        (π₂ _ _ ⋙ (isFiniteProjective τ).ι).mapIso a.iso)).hom :=
  congrArg Iso.hom (detCore_map_snd f hf a)

@[simp] theorem detCore_obj_comparison_inv (f : R →+* S) (hf : f.comp σ = τ.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCore f hf).obj x).of.comparison.inv.hom =
      (detIso x.of.underlyingComparison).inv ≫
        (extendScalarsDetIso f hf x.of.fst.obj).inv := by
  exact congrArg Iso.inv (detCore_obj_comparison f hf x)

/-- The first component of the induced inverse map is the determinant of that component. -/
@[simp] theorem detCore_map_inv_fst (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    ((detCore f hf).map a).iso.inv.fst.hom =
      (detIso (show x.of.fst.obj ≅ y.of.fst.obj from
        (π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso)).inv :=
  congrArg Iso.inv (detCore_map_fst f hf a)

/-- The second component of the induced inverse map is the determinant of that component. -/
@[simp] theorem detCore_map_inv_snd (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) :
    ((detCore f hf).map a).iso.inv.snd.hom =
      (detIso (show x.of.snd.obj ≅ y.of.snd.obj from
        (π₂ _ _ ⋙ (isFiniteProjective τ).ι).mapIso a.iso)).inv :=
  congrArg Iso.inv (detCore_map_snd f hf a)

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

private theorem detCoreBaseChange_w (hsq : f'.comp i = j.comp f)
    {M : FrobeniusModuleCat σ} [Module.Finite R M.carrier] [Module.Projective R M.carrier]
    {N : FrobeniusModuleCat τ} [Module.Finite S N.carrier] [Module.Projective S N.carrier]
    (e : (extendScalars f hf).obj M ≅ N) :
    let E := extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
    (extendScalars f' hf').map (extendScalarsDetIso i hi M).hom ≫
        (extendScalarsDetIso f' hf' ((extendScalars i hi).obj M)).hom ≫
          (detIso (M := (extendScalars f' hf').obj ((extendScalars i hi).obj M))
            (N := (extendScalars j hj).obj N) (E.app M ≪≫ (extendScalars j hj).mapIso e)).hom =
      (E.hom.app M.det ≫ (extendScalars j hj).map
        ((extendScalarsDetIso f hf M).hom ≫ (detIso e).hom)) ≫
          (extendScalarsDetIso j hj N).hom := by
  intro E
  rw [detIso_trans (N := (extendScalars j hj).obj ((extendScalars f hf).obj M)),
    Iso.trans_hom, Functor.map_comp, Category.assoc, Category.assoc,
    extendScalarsDetIso_hom_naturality_iso j hj e]
  exact (extendScalarsDetIso_square_assoc f hf (hf' := hf') (hi := hi) (hj := hj)
    hsq M (detIso ((extendScalars j hj).mapIso e)).hom).symm

private theorem detCoreBaseChange_comparison (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    let B := baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
    (extendScalars f' hf').map (extendScalarsDetIso i hi x.of.fst.obj).hom ≫
        ((detCore f' hf').obj ⟨B.obj x.of⟩).of.comparison.hom.hom =
      (B.obj ((detCore f hf).obj x).of).comparison.hom.hom ≫
        (extendScalarsDetIso j hj x.of.snd.obj).hom := by
  intro B
  have hb := congrArg Iso.hom (baseChange_comparison_mapIso
    (hf' := hf') (hi := hi) (hj := hj) hsq ((detCore f hf).obj x).of)
  simp only [Functor.mapIso_hom, ObjectProperty.ι_map, Iso.trans_hom, Iso.app_hom] at hb
  rw [detCore_obj_comparison_hom, hb, detCore_obj_comparison_hom]
  dsimp only [B, underlyingComparison]
  rw [← comparison_eq_iso, baseChange_comparison_mapIso, ← comparison_eq_iso]
  exact detCoreBaseChange_w (hf := hf) (hf' := hf')
    (hi := hi) (hj := hj) hsq (M := x.of.fst.obj) (N := x.of.snd.obj)
    ((isFiniteProjective τ).ι.mapIso x.of.comparison)

/-- Determinant commutes with base change. Each component is the determinant comparison
for scalar extension along the corresponding vertical map. -/
noncomputable def detCoreBaseChangeIso (hsq : f'.comp i = j.comp f) :
    detCore f hf ⋙ (baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).core ≅
      (baseChange (hf := hf) (hi := hi) (hj := hj) hsq).core ⋙ detCore f' hf' :=
  NatIso.ofComponents (fun x ↦ Core.isoMk (CategoricalPullback.mkIso
    ((isFiniteProjective σ').isoMk (extendScalarsDetIso i hi x.of.fst.obj))
    ((isFiniteProjective τ').isoMk (extendScalarsDetIso j hj x.of.snd.obj))
    (ObjectProperty.hom_ext _ <| by
      have h := detCoreBaseChange_comparison (hf' := hf') (hi := hi) (hj := hj) hsq x
      simp only [comparison_eq_iso] at h
      simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.id_map, Functor.comp_obj,
        extendScalarsFiniteProjective_map_hom]
      exact h))) fun {x y} a ↦ by
      apply CoreHom.ext
      apply Iso.ext
      apply hom_ext_of_faithful
      simp only [coreCategory_comp_iso, Iso.trans_hom, comp_fst, Core.isoMk_hom_iso,
        mkIso_hom_fst]
      apply ObjectProperty.hom_ext
      simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.comp_map,
        Functor.core_map_iso_hom, baseChange_map_fst, detCore_map_hom_fst]
      -- The projected core map is the extended first isomorphism. The two isoMk components
      -- and the composite under the full-subcategory projection reduce to the underlying maps.
      exact extendScalarsDetIso_hom_naturality_iso (M := x.of.fst.obj) (N := y.of.fst.obj) i hi
        ((π₁ _ _ ⋙ (isFiniteProjective σ).ι).mapIso a.iso)

/-- The first component of the forward determinant comparison under base change. -/
@[simp] theorem detCoreBaseChangeIso_hom_app_fst (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app x).iso.hom.fst.hom =
      (extendScalarsDetIso i hi x.of.fst.obj).hom := (rfl)

/-- The second component of the forward determinant comparison under base change. -/
@[simp] theorem detCoreBaseChangeIso_hom_app_snd (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app x).iso.hom.snd.hom =
      (extendScalarsDetIso j hj x.of.snd.obj).hom := (rfl)

/-- The first component of the inverse determinant comparison under base change. -/
@[simp] theorem detCoreBaseChangeIso_inv_app_fst (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app x).iso.hom.fst.hom =
      (extendScalarsDetIso i hi x.of.fst.obj).inv := (rfl)

/-- The second component of the inverse determinant comparison under base change. -/
@[simp] theorem detCoreBaseChangeIso_inv_app_snd (hsq : f'.comp i = j.comp f)
    (x : Core (ScalarExtensionModel f hf)) :
    ((detCoreBaseChangeIso (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app x).iso.hom.snd.hom =
      (extendScalarsDetIso j hj x.of.snd.obj).inv := (rfl)

end ScalarExtensionModel

end DeterminantBaseChange


end TauCeti.FrobeniusModuleCat
