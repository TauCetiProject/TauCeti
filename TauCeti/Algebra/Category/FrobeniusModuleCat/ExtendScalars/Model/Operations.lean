/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Determinant
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Coherence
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
endofunctor `detCore f hf` and records the naturality and functoriality of `detIso` and
`extendScalarsDetIso`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoricalPullback MonoidalCategory TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section FiniteProjective

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-- The finite projective full subcategory has binary biproducts. -/
noncomputable instance hasBinaryBiproducts_isFiniteProjective :
    HasBinaryBiproducts (isFiniteProjective σ).FullSubcategory :=
  .of_hasBinaryProducts

/-- Restricted scalar extension on finite projective linearized modules is additive. -/
instance additive_extendScalarsFiniteProjective (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    (extendScalarsFiniteProjective f hf).Additive where
  map_add := fun {M N} a b ↦ ObjectProperty.hom_ext _ <| by
    simp only [extendScalarsFiniteProjective_map_hom]
    exact (extendScalars f hf).map_add (f := a.hom) (g := b.hom)

end FiniteProjective

section SquareMonoidal

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {σ : R →+* R} {τ : S →+* S} {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f : R →+* S} {hf : f.comp σ = τ.comp f}
  {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {hi : i.comp σ = σ'.comp i}
  {j : S →+* S'} {hj : j.comp τ = τ'.comp j}

/-- Equality of intertwining ring maps induces a monoidal natural transformation between the
corresponding scalar-extension functors. -/
theorem isMonoidal_eqToHom_extendScalars_congr {g₁ g₂ : R →+* S'}
    {hg₁ : g₁.comp σ = τ'.comp g₁} {hg₂ : g₂.comp σ = τ'.comp g₂} (h : g₁ = g₂) :
    NatTrans.IsMonoidal (eqToHom (extendScalars_congr (hf := hg₁) (hg := hg₂) h)) := by
  subst h
  exact { unit := by simp, tensor := fun _ _ ↦ by simp }

/-- The square comparison isomorphism for scalar extension is monoidal. -/
instance isMonoidal_extendScalarsSquareIso (hsq : f'.comp i = j.comp f) :
    NatTrans.IsMonoidal
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom := by
  have heq : (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom =
      (extendScalarsComp i hi f' hf' (RingHom.comp_intertwines hi hf')).inv ≫
        eqToHom (extendScalars_congr
          (hf := RingHom.comp_intertwines hi hf') (hg := RingHom.comp_intertwines hf hj) hsq) ≫
        (extendScalarsComp f hf j hj (RingHom.comp_intertwines hf hj)).hom := by
    ext M
    rw [extendScalarsSquareIso_hom_app (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq]
    simp only [NatTrans.comp_app, eqToHom_app]
  have := isMonoidal_eqToHom_extendScalars_congr
    (hg₁ := RingHom.comp_intertwines hi hf') (hg₂ := RingHom.comp_intertwines hf hj) hsq
  rw [heq]
  infer_instance

/-- Restricted scalar extension preserves the unit comparison. -/
@[simp] theorem extendScalarsFiniteProjective_ε_hom {A B : Type u} [CommRing A] [CommRing B]
    {α : A →+* A} {β : B →+* B} (g : A →+* B) (hg : g.comp α = β.comp g) :
    (Functor.LaxMonoidal.ε (extendScalarsFiniteProjective g hg)).hom =
      Functor.LaxMonoidal.ε (extendScalars g hg) := by
  have h := ObjectProperty.lift_ε_hom (isFiniteProjective β)
    ((isFiniteProjective α).ι ⋙ extendScalars g hg)
    (fun M ↦ isFiniteProjective_extendScalars g hg M.obj M.property)
  rw [Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, CategoryTheory.Functor.map_id,
    Category.comp_id] at h
  exact h

/-- Restricted scalar extension preserves the tensor comparison. -/
@[simp] theorem extendScalarsFiniteProjective_μ_hom {A B : Type u} [CommRing A] [CommRing B]
    {α : A →+* A} {β : B →+* B} (g : A →+* B) (hg : g.comp α = β.comp g)
    (X Y : (isFiniteProjective α).FullSubcategory) :
    (Functor.LaxMonoidal.μ (extendScalarsFiniteProjective g hg) X Y).hom =
      Functor.LaxMonoidal.μ (extendScalars g hg) X.obj Y.obj := by
  have h := ObjectProperty.lift_μ_hom (isFiniteProjective β)
    ((isFiniteProjective α).ι ⋙ extendScalars g hg)
    (fun M ↦ isFiniteProjective_extendScalars g hg M.obj M.property) X Y
  rw [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id,
    Category.comp_id] at h
  exact h

/-- The square comparison isomorphism restricted to finite projective modules is monoidal. -/
instance isMonoidal_extendScalarsFiniteProjectiveSquareIso (hsq : f'.comp i = j.comp f) :
    NatTrans.IsMonoidal
      (extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom where
  unit := ObjectProperty.hom_ext _ <| by
    have h := NatTrans.IsMonoidal.unit
      (τ := (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom)
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at h
    simp only [Functor.LaxMonoidal.comp_ε, ObjectProperty.FullSubcategory.comp_hom,
      extendScalarsFiniteProjective_map_hom, extendScalarsFiniteProjectiveSquareIso_hom_app_hom,
      extendScalarsFiniteProjective_ε_hom, Category.assoc]
    rw [← extendScalarsSquareIso_hom_app (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq]
    exact h
  tensor M N := ObjectProperty.hom_ext _ <| by
    have h := NatTrans.IsMonoidal.tensor
      (τ := (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom)
      M.obj N.obj
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.FullSubcategory.comp_hom,
      extendScalarsFiniteProjective_map_hom, extendScalarsFiniteProjectiveSquareIso_hom_app_hom,
      extendScalarsFiniteProjective_μ_hom, Category.assoc]
    have hsq_app := extendScalarsSquareIso_hom_app
      (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
    have ht : (((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M ⊗ₘ
      (extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app N).hom) =
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M.obj ⊗ₘ
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app N.obj := by
      exact congrArg₂ (· ⊗ₘ ·)
        ((extendScalarsFiniteProjectiveSquareIso_hom_app_hom hsq M).trans (hsq_app M.obj).symm)
        ((extendScalarsFiniteProjectiveSquareIso_hom_app_hom hsq N).trans (hsq_app N.obj).symm)
    rw [← hsq_app, ht]
    exact h

end SquareMonoidal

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
  functor_additive_of_comp_π _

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

/-- `detIso` sends the identity isomorphism to the identity on the determinant. -/
@[simp] theorem detIso_refl (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (detIso (Iso.refl M)).hom = 𝟙 M.det :=
  hom_ext <| by
    rw [detIso_hom_hom_f, id_hom_f]
    exact ModuleCat.hom_ext LinearMap.projectiveDeterminantMap_id

/-- `detIso` preserves composition of isomorphisms. -/
theorem detIso_comp {M N P : FrobeniusModuleCat σ}
    [Module.Finite R M.carrier] [Module.Projective R M.carrier]
    [Module.Finite R N.carrier] [Module.Projective R N.carrier]
    [Module.Finite R P.carrier] [Module.Projective R P.carrier]
    (e₁ : M ≅ N) (e₂ : N ≅ P) :
    (detIso (e₁ ≪≫ e₂)).hom = (detIso e₁).hom ≫ (detIso e₂).hom :=
  hom_ext <| by
    simp only [detIso_hom_hom_f, comp_hom_f, Iso.trans_hom]
    exact ModuleCat.hom_ext <|
      LinearMap.projectiveDeterminantMap_comp e₂.hom.hom.f.hom e₁.hom.hom.f.hom _ _

/-- `extendScalarsDetIso` is natural in isomorphisms. -/
theorem extendScalarsDetIso_hom_naturality_iso (f : R →+* S) (hf : f.comp σ = τ.comp f)
    {M N : FrobeniusModuleCat σ}
    [Module.Finite R M.carrier] [Module.Projective R M.carrier]
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] (e : M ≅ N) :
    (extendScalars f hf).map (detIso e).hom ≫ (extendScalarsDetIso f hf N).hom =
      (extendScalarsDetIso f hf M).hom ≫ (detIso ((extendScalars f hf).mapIso e)).hom := by
  apply hom_ext
  rw [comp_hom_f, comp_hom_f, extendScalars_map_hom_f, detIso_hom_hom_f,
    extendScalarsDetIso_hom_hom_f, extendScalarsDetIso_hom_hom_f, detIso_hom_hom_f]
  dsimp only [Functor.mapIso_hom]
  rw [extendScalars_map_hom_f]
  exact TauCeti.extendScalarsProjectiveDeterminantIso_hom_naturality f e.hom.hom.f
    (Module.rankAtStalk_eq_of_equiv ((forget σ).mapIso e).toLinearEquiv)

private noncomputable def coreFstIso {f : R →+* S} {hf : f.comp σ = τ.comp f}
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) : x.of.fst.obj ≅ y.of.fst.obj :=
  (isFiniteProjective σ).ι.mapIso (Iso.mk a.iso.hom.fst a.iso.inv.fst
    (congrArg Hom.fst a.iso.hom_inv_id) (congrArg Hom.fst a.iso.inv_hom_id))

private noncomputable def coreSndIso {f : R →+* S} {hf : f.comp σ = τ.comp f}
    {x y : Core (ScalarExtensionModel f hf)} (a : x ⟶ y) : x.of.snd.obj ≅ y.of.snd.obj :=
  (isFiniteProjective τ).ι.mapIso (Iso.mk a.iso.hom.snd a.iso.inv.snd
    (congrArg Hom.snd a.iso.hom_inv_id) (congrArg Hom.snd a.iso.inv_hom_id))

/-- The determinant endofunctor on the core of scalar extension models. -/
noncomputable def ScalarExtensionModel.detCore (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    Core (ScalarExtensionModel f hf) ⥤ Core (ScalarExtensionModel f hf) where
  obj x :=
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
          ← detIso_comp, Category.assoc, ← detIso_comp, hw])⟩
  map_id _ := CoreHom.ext <| Iso.ext <| CategoricalPullback.hom_ext
    (ObjectProperty.hom_ext _ (detIso_refl _)) (ObjectProperty.hom_ext _ (detIso_refl _))
  map_comp a b := CoreHom.ext <| Iso.ext <| CategoricalPullback.hom_ext
    (ObjectProperty.hom_ext _ <| by
      have h : coreFstIso (a ≫ b) = coreFstIso a ≪≫ coreFstIso b := Iso.ext rfl
      change (detIso (coreFstIso (a ≫ b))).hom = _
      rw [h, detIso_comp]; rfl)
    (ObjectProperty.hom_ext _ <| by
      have h : coreSndIso (a ≫ b) = coreSndIso a ≪≫ coreSndIso b := Iso.ext rfl
      change (detIso (coreSndIso (a ≫ b))).hom = _
      rw [h, detIso_comp]; rfl)

end Determinant

end TauCeti.FrobeniusModuleCat
