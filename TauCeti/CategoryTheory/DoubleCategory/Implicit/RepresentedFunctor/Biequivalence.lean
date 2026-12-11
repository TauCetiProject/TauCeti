/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Comparison
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Postcomposition
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Singleton
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Reduction
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
import TauCeti.CategoryTheory.Iso.HEq

/-!
# Naturality of the represented generator-path biequivalence

For a representation-preserving implicit double functor `F` between double categories equipped
with horizontal representations `R₁` and `R₂`, the generator-path biequivalence `pathBiequivalence`
commutes with `F`:
* the two composite endopseudofunctors on generator and path bicategories commute with the induced
  strict `2`-functors (`singletonPseudofunctor_comp_repPseudofunctor_naturality` and
  `repPseudofunctor_comp_singletonPseudofunctor_naturality`),
* the recursive comparison strong transformation `repComparisonStrongTrans` commutes with
  whiskering along the induced strict `2`-functor on path bicategories
  (`repComparisonStrongTrans_naturality`),
* both the counit equivalence `pathBiequivalence.counitEquiv` and the unit equivalence
  `pathBiequivalence.unitEquiv` commute heterogeneously with postcomposition and precomposition
  along the induced strict `2`-functors (`pathBiequivalence_counitEquiv_naturality` and
  `pathBiequivalence_unitEquiv_naturality`).

Neither generator bicategory is assumed strict, and only a horizontal representation is required;
`RepresentedImplicitDoubleFunctor` records both the horizontal statements and the transposed
vertical statements.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7, Definitions 3.1–3.3, and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂ w₁'

namespace TauCeti

open CategoryTheory CategoryTheory.Bicategory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory Pseudofunctor.StrongTrans

private theorem iso_trans_eqToIso_heq {C : Type*} [Category C]
    {S T₁ T₂ : C} (hT : T₁ = T₂) (σ : S ≅ T₁) :
    HEq (σ ≪≫ eqToIso hT) σ := by
  subst hT
  simp

private theorem iso_symm_congr_heq {C : Type*} [Category C]
    {S₁ S₂ T₁ T₂ : C} (hS : S₁ = S₂) (hT : T₁ = T₂)
    {σ₁ : S₁ ≅ T₁} {σ₂ : S₂ ≅ T₂} (hσ : HEq σ₁ σ₂) :
    HEq σ₁.symm σ₂.symm := by
  subst hS hT
  cases eq_of_heq hσ
  rfl

private theorem iso_hom_congr_heq {C : Type*} [Category C]
    {X₁ X₂ Y₁ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {e₁ : X₁ ≅ Y₁} {e₂ : X₂ ≅ Y₂} (he : HEq e₁ e₂) :
    HEq e₁.hom e₂.hom := by
  subst hX hY
  cases eq_of_heq he
  rfl

private theorem rightUnitor_trans_iso_trans_leftUnitor_symm_congr_right_heq
    {B : Type u₁} [Bicategory.{w₁', v₁} B] {a b : B} {S : a ⟶ b} {T₁ T₂ : a ⟶ b}
    (hT : T₁ = T₂) {σ₁ : S ≅ T₁} {σ₂ : S ≅ T₂} (hσ : HEq σ₁ σ₂) :
    HEq (ρ_ S ≪≫ σ₁ ≪≫ (λ_ T₁).symm) (ρ_ S ≪≫ σ₂ ≪≫ (λ_ T₂).symm) := by
  subst hT
  cases eq_of_heq hσ
  rfl

private theorem rightUnitor_trans_iso_trans_leftUnitor_symm_congr_left_heq
    {B : Type u₁} [Bicategory.{w₁', v₁} B] {a b : B} {S₁ S₂ : a ⟶ b} (hS : S₁ = S₂)
    {T : a ⟶ b} {σ₁ : S₁ ≅ T} {σ₂ : S₂ ≅ T} (hσ : HEq σ₁ σ₂) :
    HEq (ρ_ S₁ ≪≫ σ₁ ≪≫ (λ_ T).symm) (ρ_ S₂ ≪≫ σ₂ ≪≫ (λ_ T).symm) := by
  subst hS
  cases eq_of_heq hσ
  rfl

namespace ImplicitDoubleFunctor.PreservesHorizontalRepresentation

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
/-- Singleton inclusion followed by recursive reduction commutes with the induced strict
`2`-functor on generator bicategories, as an equality of pseudofunctors. -/
theorem singletonPseudofunctor_comp_repPseudofunctor_naturality :
    (R₁.singletonPseudofunctor.comp R₁.repPseudofunctor).comp
        hF.generatorPseudofunctor.toPseudofunctor =
      hF.generatorPseudofunctor.toPseudofunctor.comp
        (R₂.singletonPseudofunctor.comp R₂.repPseudofunctor) := by
  rw [R₁.singletonPseudofunctor_comp_repPseudofunctor,
    R₂.singletonPseudofunctor_comp_repPseudofunctor, Pseudofunctor.id_comp,
    Pseudofunctor.comp_id]

include hF in
/-- Recursive reduction followed by singleton inclusion commutes with the induced strict
`2`-functor on path bicategories, as an equality of pseudofunctors. -/
theorem repPseudofunctor_comp_singletonPseudofunctor_naturality :
    (R₁.repPseudofunctor.comp R₁.singletonPseudofunctor).comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        (R₂.repPseudofunctor.comp R₂.singletonPseudofunctor) := by
  rw [Pseudofunctor.comp_assoc, hF.singletonPseudofunctor_naturality,
    ← Pseudofunctor.comp_assoc, hF.repPseudofunctor_naturality, Pseudofunctor.comp_assoc]

include hF in
private theorem map_rep_toPath_eq {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        (⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge)⟩ : D₁.HorizontalGlobular a.obj b.obj) :
          F.toStrictDoubleFunctor.mapHorizontalBicategory.obj a ⟶
            F.toStrictDoubleFunctor.mapHorizontalBicategory.obj b) =
      (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.rep (F.hMap p.edge))⟩ :
        D₂.HorizontalGlobular (F.obj a.obj) (F.obj b.obj)) := by
  change (⟨F.hMap (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge))⟩ :
      D₂.HorizontalGlobular (F.obj a.obj) (F.obj b.obj)) = _
  exact congrArg HorizontalGlobular.mk
    ((F.hMap_toPath (R₁.rep p.edge)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge)))

include hF in
private theorem map₂Iso_repIso_heq {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso
          (R₁.repIso p.edge))
      (R₂.repIso (F.hMap p.edge)) := by
  have hmap :
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso (R₁.repIso p.edge) =
        (F.toStrictDoubleFunctor.horizontalGlobularFunctor a.obj b.obj).mapIso
          (R₁.repIso p.edge) := rfl
  rw [hmap, hF.map_repIso p.edge]
  exact iso_trans_eqToIso_heq _ (R₂.repIso (F.hMap p.edge))

include hF in
/-- Postcomposing the recursive comparison strong transformation `R₁.repComparisonStrongTrans`
with the induced strict `2`-functor on path bicategories agrees heterogeneously with
precomposing `R₂.repComparisonStrongTrans`. -/
theorem repComparisonStrongTrans_naturality :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          R₁.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.repComparisonStrongTrans) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have hsrc : (Pseudofunctor.id D₁.HorizontalBicategory).comp M.toPseudofunctor =
      M.toPseudofunctor.comp (Pseudofunctor.id D₂.HorizontalBicategory) :=
    (Pseudofunctor.id_comp _).trans (Pseudofunctor.comp_id _).symm
  refine Pseudofunctor.StrongTrans.hext hsrc
    hF.repPseudofunctor_comp_singletonPseudofunctor_naturality
    (fun a ↦ heq_of_eq (M.map_id a)) fun {a b} p ↦ ?_
  refine Iso.hext _ _ (congrArg (M.map p ≫ ·) (M.map_id b))
    ((congrArg (· ≫ _) (M.map_id a)).trans (congrArg (𝟙 (M.obj a) ≫ ·) (hF.map_rep_toPath_eq p))) ?_
  rw [Pseudofunctor.whiskerRight_naturality, Pseudofunctor.whiskerRightNaturality_hom,
    Pseudofunctor.whiskerLeft_naturality,
    StrictDoubleCategory.HorizontalRepresentation.repComparisonStrongTrans_naturality,
    StrictDoubleCategory.HorizontalRepresentation.repComparisonStrongTrans_naturality,
    StrictDoubleCategory.HorizontalRepresentation.repComparisonNaturality_hom,
    StrictDoubleCategory.HorizontalRepresentation.repComparisonNaturality_hom]
  -- Expose `R₁.repComparisonStrongTrans.app` and `repPseudofunctor.comp` endpoints cleanly.
  change HEq
      ((M.toPseudofunctor.mapComp p (𝟙 b)).inv ≫
        M.map₂ ((ρ_ p).hom ≫ (R₁.repIso p.edge).hom ≫
          (@leftUnitor D₁.HorizontalBicategory _ a b
            (⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge)⟩ :
              D₁.HorizontalGlobular a.obj b.obj)).inv) ≫
        (M.toPseudofunctor.mapComp (𝟙 a) _).hom)
      ((ρ_ (M.map p)).hom ≫ (R₂.repIso (F.hMap p.edge)).hom ≫
        (@leftUnitor D₂.HorizontalBicategory _ (M.obj a) (M.obj b)
          (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.rep (F.hMap p.edge))⟩ :
            D₂.HorizontalGlobular (F.obj a.obj) (F.obj b.obj))).inv)
  simp only [PrelaxFunctor.map₂_comp]
  have h₁ := iso_hom_congr_heq (congrArg (M.map p ≫ ·) (M.map_id b))
    (congrArg (· ≫ M.map _) (M.map_id a))
    (M.mapComp_inv_comp_map₂Iso_rightUnitor_trans_leftUnitor_symm_heq (R₁.repIso p.edge))
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp] at h₁
  have h₂ := iso_hom_congr_heq rfl (congrArg (𝟙 (M.obj a) ≫ ·) (hF.map_rep_toPath_eq p))
    (rightUnitor_trans_iso_trans_leftUnitor_symm_congr_right_heq
      (hF.map_rep_toPath_eq p) (hF.map₂Iso_repIso_heq p))
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom] at h₂
  exact h₁.trans h₂

include hF in
private theorem map₂Iso_repIso_symm_heq {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso
          (R₁.repIso p.edge).symm)
      (R₂.repIso (F.hMap p.edge)).symm := by
  have hmap :
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso
          (R₁.repIso p.edge).symm =
        (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso
          (R₁.repIso p.edge)).symm := Iso.ext rfl
  rw [hmap]
  exact iso_symm_congr_heq rfl (hF.map_rep_toPath_eq p) (hF.map₂Iso_repIso_heq p)

include hF in
/-- Postcomposing the counit strong transformation `R₁.pathBiequivalence.counitEquiv.hom`
with the induced strict `2`-functor on path bicategories agrees heterogeneously with
precomposing `R₂.pathBiequivalence.counitEquiv.hom`. -/
theorem pathBiequivalence_counitEquiv_hom_naturality :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          R₁.pathBiequivalence.counitEquiv.hom)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.pathBiequivalence.counitEquiv.hom) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have htg : (Pseudofunctor.id D₁.HorizontalBicategory).comp M.toPseudofunctor =
      M.toPseudofunctor.comp (Pseudofunctor.id D₂.HorizontalBicategory) :=
    (Pseudofunctor.id_comp _).trans (Pseudofunctor.comp_id _).symm
  refine Pseudofunctor.StrongTrans.hext hF.repPseudofunctor_comp_singletonPseudofunctor_naturality
    htg (fun a ↦ heq_of_eq (M.map_id a)) fun {a b} p ↦ ?_
  refine Iso.hext _ _
    ((congrArg (· ≫ M.map (𝟙 b)) (hF.map_rep_toPath_eq p)).trans
      (congrArg (_ ≫ ·) (M.map_id b)))
    (congrArg (· ≫ M.map p) (M.map_id a)) ?_
  rw [Pseudofunctor.whiskerRight_naturality, Pseudofunctor.whiskerRightNaturality_hom,
    Pseudofunctor.whiskerLeft_naturality,
    StrictDoubleCategory.HorizontalRepresentation.pathBiequivalence_counitEquiv_hom_naturality_eq,
    StrictDoubleCategory.HorizontalRepresentation.pathBiequivalence_counitEquiv_hom_naturality_eq]
  simp only [Iso.trans_hom, Iso.symm_hom]
  -- Expose `counitEquiv.hom.app` and `repPseudofunctor.comp` endpoints at explicit types.
  change HEq
      ((M.toPseudofunctor.mapComp _ (𝟙 b)).inv ≫
        M.map₂ ((ρ_ (⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge)⟩ :
            D₁.HorizontalGlobular a.obj b.obj)).hom ≫
          (R₁.repIso p.edge).inv ≫ (λ_ p).inv) ≫
        (M.toPseudofunctor.mapComp (𝟙 a) p).hom)
      ((ρ_ (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.rep (F.hMap p.edge))⟩ :
            D₂.HorizontalGlobular (F.obj a.obj) (F.obj b.obj))).hom ≫
        (R₂.repIso (F.hMap p.edge)).inv ≫ (λ_ (M.map p)).inv)
  simp only [PrelaxFunctor.map₂_comp]
  have h₁ := iso_hom_congr_heq (congrArg (M.map _ ≫ ·) (M.map_id b))
    (congrArg (· ≫ M.map p) (M.map_id a))
    (M.mapComp_inv_comp_map₂Iso_rightUnitor_trans_leftUnitor_symm_heq (R₁.repIso p.edge).symm)
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp] at h₁
  have h₂ := iso_hom_congr_heq (congrArg (· ≫ 𝟙 (M.obj b)) (hF.map_rep_toPath_eq p)) rfl
    (rightUnitor_trans_iso_trans_leftUnitor_symm_congr_left_heq
      (hF.map_rep_toPath_eq p) (hF.map₂Iso_repIso_symm_heq p))
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom] at h₂
  exact h₁.trans h₂

omit hF in
private theorem pathBiequivalence_counitEquiv_unit_as_app_heq (F : ImplicitDoubleFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation)
    (a : D₁.HorizontalBicategory) :
    HEq (((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.HorizontalBicategory).mapEquivalence
            R₁.pathBiequivalence.counitEquiv).unit.hom.as.app a)
      (((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.HorizontalBicategory).mapEquivalence
          R₂.pathBiequivalence.counitEquiv).unit.hom.as.app a) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  simp only [Pseudofunctor.mapEquivalence_unit, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  simp only [Pseudofunctor.postcomposition_mapId, Pseudofunctor.postcomposition_map₂,
    Pseudofunctor.postcomposition_mapComp, Pseudofunctor.whiskerRightId_inv_as_app,
    Pseudofunctor.whiskerRight₂_as_app, Pseudofunctor.whiskerRightComp_hom_as_app,
    Pseudofunctor.precomposition_mapId, Pseudofunctor.precomposition_map₂,
    Pseudofunctor.precomposition_mapComp, Pseudofunctor.whiskerLeftId_inv_as_app,
    Pseudofunctor.whiskerLeft₂_as_app, Pseudofunctor.whiskerLeftComp_hom_as_app,
    StrictDoubleCategory.HorizontalRepresentation.pathBiequivalence_counitEquiv_unit_hom_as_app]
  -- Expose identity-pseudofunctor endpoints as `𝟙 a` and `𝟙 (M.obj a)` before canceling `𝟙`.
  change HEq
      ((M.toPseudofunctor.mapId a).inv ≫ M.map₂ (ρ_ (𝟙 a)).inv ≫
        (M.toPseudofunctor.mapComp (𝟙 a) (𝟙 a)).hom)
      (𝟙 (𝟙 (M.obj a)) ≫ (ρ_ (𝟙 (M.obj a))).inv ≫ 𝟙 (𝟙 (M.obj a) ≫ 𝟙 (M.obj a)))
  exact (M.mapId_inv_comp_map₂_rightUnitor_inv_comp_mapComp_hom_heq a).trans
    (heq_of_eq (by simp))

omit hF in
private theorem pathBiequivalence_counitEquiv_counit_as_app_heq (F : ImplicitDoubleFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation)
    (a : D₁.HorizontalBicategory) :
    HEq (((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.HorizontalBicategory).mapEquivalence
            R₁.pathBiequivalence.counitEquiv).counit.hom.as.app a)
      (((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.HorizontalBicategory).mapEquivalence
          R₂.pathBiequivalence.counitEquiv).counit.hom.as.app a) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  simp only [Pseudofunctor.mapEquivalence_counit, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  simp only [Pseudofunctor.postcomposition_mapId, Pseudofunctor.postcomposition_map₂,
    Pseudofunctor.postcomposition_mapComp, Pseudofunctor.whiskerRightId_hom_as_app,
    Pseudofunctor.whiskerRight₂_as_app, Pseudofunctor.whiskerRightComp_inv_as_app,
    Pseudofunctor.precomposition_mapId, Pseudofunctor.precomposition_map₂,
    Pseudofunctor.precomposition_mapComp, Pseudofunctor.whiskerLeftId_hom_as_app,
    Pseudofunctor.whiskerLeft₂_as_app, Pseudofunctor.whiskerLeftComp_inv_as_app,
    StrictDoubleCategory.HorizontalRepresentation.pathBiequivalence_counitEquiv_counit_hom_as_app]
  -- Expose identity-pseudofunctor endpoints as `𝟙 a` and `𝟙 (M.obj a)` before canceling `𝟙`.
  change HEq
      ((M.toPseudofunctor.mapComp (𝟙 a) (𝟙 a)).inv ≫ M.map₂ (ρ_ (𝟙 a)).hom ≫
        (M.toPseudofunctor.mapId a).hom)
      (𝟙 (𝟙 (M.obj a) ≫ 𝟙 (M.obj a)) ≫ (ρ_ (𝟙 (M.obj a))).hom ≫ 𝟙 (𝟙 (M.obj a)))
  exact (M.mapComp_inv_comp_map₂_rightUnitor_hom_comp_mapId_hom_heq a).trans
    (heq_of_eq (by simp))

include hF in
/-- Postcomposing the counit adjoint equivalence `R₁.pathBiequivalence.counitEquiv` with
postcomposition along the induced strict `2`-functor on path bicategories agrees
heterogeneously with precomposing `R₂.pathBiequivalence.counitEquiv`. -/
theorem pathBiequivalence_counitEquiv_naturality :
    HEq ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.HorizontalBicategory).mapEquivalence R₁.pathBiequivalence.counitEquiv)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.HorizontalBicategory).mapEquivalence R₂.pathBiequivalence.counitEquiv) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have hsrc := hF.repPseudofunctor_comp_singletonPseudofunctor_naturality
  have htg : (Pseudofunctor.id D₁.HorizontalBicategory).comp M.toPseudofunctor =
      M.toPseudofunctor.comp (Pseudofunctor.id D₂.HorizontalBicategory) :=
    (Pseudofunctor.id_comp _).trans (Pseudofunctor.comp_id _).symm
  have hcomp : ∀ {A₁ A₂ B₁ B₂ : D₁.HorizontalBicategory ⥤ᵖ D₂.HorizontalBicategory}
      (_ : A₁ = A₂) (_ : B₁ = B₂)
      {a₁ : A₁ ⟶ B₁} {b₁ : B₁ ⟶ A₁} {a₂ : A₂ ⟶ B₂} {b₂ : B₂ ⟶ A₂},
      HEq a₁ a₂ → HEq b₁ b₂ → HEq (a₁ ≫ b₁) (a₂ ≫ b₂) := by
    rintro A₁ _ B₁ _ rfl rfl a₁ b₁ a₂ b₂ ha hb
    cases eq_of_heq ha
    cases eq_of_heq hb
    rfl
  refine Bicategory.Equivalence.hext hsrc htg hF.pathBiequivalence_counitEquiv_hom_naturality
    hF.repComparisonStrongTrans_naturality ?_ ?_
  · refine Pseudofunctor.StrongTrans.iso_hext hsrc hsrc (congr_arg_heq (fun K ↦ 𝟙 K) hsrc)
      (hcomp hsrc htg hF.pathBiequivalence_counitEquiv_hom_naturality
        hF.repComparisonStrongTrans_naturality)
      (pathBiequivalence_counitEquiv_unit_as_app_heq F R₁ R₂)
  · refine Pseudofunctor.StrongTrans.iso_hext htg htg
      (hcomp htg hsrc hF.repComparisonStrongTrans_naturality
        hF.pathBiequivalence_counitEquiv_hom_naturality)
      (congr_arg_heq (fun K ↦ 𝟙 K) htg)
      (pathBiequivalence_counitEquiv_counit_as_app_heq F R₁ R₂)

include hF in
/-- Postcomposing the unit adjoint equivalence `R₁.pathBiequivalence.unitEquiv` with the induced
strict `2`-functor on generator bicategories agrees heterogeneously with precomposing
`R₂.pathBiequivalence.unitEquiv`. -/
theorem pathBiequivalence_unitEquiv_naturality :
    HEq ((hF.generatorPseudofunctor.toPseudofunctor.postcomposition
          R₁.GeneratorBicategory).mapEquivalence R₁.pathBiequivalence.unitEquiv)
      ((hF.generatorPseudofunctor.toPseudofunctor.precomposition
        R₂.GeneratorBicategory).mapEquivalence R₂.pathBiequivalence.unitEquiv) :=
  ((hF.generatorPseudofunctor.toPseudofunctor.postcomposition
      R₁.GeneratorBicategory).mapEquivalence_congr_heq rfl
    R₁.singletonPseudofunctor_comp_repPseudofunctor
    R₁.pathBiequivalence_unitEquiv_heq_id).trans
    (hF.generatorPseudofunctor.postcomposition_mapEquivalence_id_heq.trans
      ((hF.generatorPseudofunctor.toPseudofunctor.precomposition
          R₂.GeneratorBicategory).mapEquivalence_congr_heq rfl
        R₂.singletonPseudofunctor_comp_repPseudofunctor
        R₂.pathBiequivalence_unitEquiv_heq_id).symm)

end ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace RepresentedImplicitDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- Horizontal recursive comparison `repComparisonStrongTrans` commutes with a represented
implicit double functor. -/
theorem horizontal_repComparisonStrongTrans_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          R₁.horizontal.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.horizontal.repComparisonStrongTrans) :=
  F.horizontal.repComparisonStrongTrans_naturality

/-- Horizontal unit adjoint equivalence `pathBiequivalence.unitEquiv` commutes with a
represented implicit double functor. -/
theorem horizontal_pathBiequivalence_unitEquiv_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq ((F.horizontalGeneratorPseudofunctor.toPseudofunctor.postcomposition
          R₁.horizontal.GeneratorBicategory).mapEquivalence
          R₁.horizontal.pathBiequivalence.unitEquiv)
      ((F.horizontalGeneratorPseudofunctor.toPseudofunctor.precomposition
        R₂.horizontal.GeneratorBicategory).mapEquivalence
        R₂.horizontal.pathBiequivalence.unitEquiv) :=
  F.horizontal.pathBiequivalence_unitEquiv_naturality

/-- Horizontal counit adjoint equivalence `pathBiequivalence.counitEquiv` commutes with a
represented implicit double functor. -/
theorem horizontal_pathBiequivalence_counitEquiv_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.HorizontalBicategory).mapEquivalence R₁.horizontal.pathBiequivalence.counitEquiv)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.HorizontalBicategory).mapEquivalence R₂.horizontal.pathBiequivalence.counitEquiv) :=
  F.horizontal.pathBiequivalence_counitEquiv_naturality

/-- Vertical recursive comparison `repComparisonStrongTrans` commutes with a represented
implicit double functor. -/
theorem vertical_repComparisonStrongTrans_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq (F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          R₁.vertical.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.vertical.repComparisonStrongTrans) := by
  simpa only [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor] using
    F.vertical.repComparisonStrongTrans_naturality

/-- Vertical unit adjoint equivalence `pathBiequivalence.unitEquiv` commutes with a
represented implicit double functor. -/
theorem vertical_pathBiequivalence_unitEquiv_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq ((F.verticalGeneratorPseudofunctor.toPseudofunctor.postcomposition
          R₁.vertical.GeneratorBicategory).mapEquivalence
          R₁.vertical.pathBiequivalence.unitEquiv)
      ((F.verticalGeneratorPseudofunctor.toPseudofunctor.precomposition
        R₂.vertical.GeneratorBicategory).mapEquivalence
        R₂.vertical.pathBiequivalence.unitEquiv) :=
  F.vertical.pathBiequivalence_unitEquiv_naturality

/-- Vertical counit adjoint equivalence `pathBiequivalence.counitEquiv` commutes with a
represented implicit double functor. -/
theorem vertical_pathBiequivalence_counitEquiv_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq ((F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.transpose.HorizontalBicategory).mapEquivalence
          R₁.vertical.pathBiequivalence.counitEquiv)
      ((F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.transpose.HorizontalBicategory).mapEquivalence
        R₂.vertical.pathBiequivalence.counitEquiv) := by
  simpa only [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor] using
    F.vertical.pathBiequivalence_counitEquiv_naturality

end RepresentedImplicitDoubleFunctor

end TauCeti
