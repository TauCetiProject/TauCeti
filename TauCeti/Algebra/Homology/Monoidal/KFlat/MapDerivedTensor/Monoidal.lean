/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Map

/-!
# The canonical derived tensor comparison for an exact monoidal functor

An exact additive monoidal functor `F` that preserves the coproducts in the tensor product of
cochain complexes has the cochain comparison `Functor.mapCochainTensorCurriedIso`. Its canonical
derived comparison `F(X) ⊗ᴸ F(Y) ⟶ F(X ⊗ᴸ Y)` is compatible with the unitors of the two derived
tensor products, through the identification `Functor.mapDerivedUnitIso` of the unit in degree `0`
with the image of the unit in degree `0`. These are the unit laws of a lax monoidal functor.

## Main results

* `CategoryTheory.Functor.mapDerivedUnitIso`: the comparison `𝟙[0] ≅ F(𝟙[0])`.
* `CategoryTheory.Functor.mapDerivedTensorComparison_left_unitality` and
  `CategoryTheory.Functor.mapDerivedTensorComparison_right_unitality`: the unit laws.

## References

* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w₁ w₂

namespace CategoryTheory.Functor

section Unit

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The tensor unit in degree `0` is the image of the tensor unit in degree `0` under the derived
functor of an exact monoidal functor. -/
def mapDerivedUnitIso :
    (DerivedCategory.singleFunctor D 0).obj (𝟙_ D) ≅
      F.mapDerivedCategory.obj ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) :=
  (DerivedCategory.singleFunctor D 0).mapIso (Monoidal.εIso F) ≪≫
    (F.mapDerivedCategorySingleFunctor 0).symm.app (𝟙_ C)

/-- The comparison of derived units is the unit comparison of `F` in degree `0`, followed by the
comparison of single complexes. -/
lemma mapDerivedUnitIso_hom :
    F.mapDerivedUnitIso.hom = (DerivedCategory.singleFunctor D 0).map (LaxMonoidal.ε F) ≫
      (F.mapDerivedCategorySingleFunctor 0).inv.app (𝟙_ C) :=
  (rfl)

/-- The inverse comparison of derived units is the comparison of single complexes, followed by the
inverse unit comparison of `F` in degree `0`. -/
lemma mapDerivedUnitIso_inv :
    F.mapDerivedUnitIso.inv = (F.mapDerivedCategorySingleFunctor 0).hom.app (𝟙_ C) ≫
      (DerivedCategory.singleFunctor D 0).map (OplaxMonoidal.η F) :=
  (rfl)

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [MonoidalPreadditive C] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- On complexes, the comparison of derived units is the comparison of unit complexes. -/
@[reassoc]
lemma mapDerivedUnitIso_hom_comp_mapDerivedCategoryFactors_hom_app :
    F.mapDerivedUnitIso.hom ≫ F.mapDerivedCategoryFactors.hom.app (𝟙_ (CochainComplex C ℤ)) =
      DerivedCategory.Q.map F.mapCochainUnitIso.hom := by
  rw [mapDerivedUnitIso_hom, mapCochainUnitIso_hom, Functor.map_comp, Category.assoc]
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  exact congr(_ ≫ $(F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app
    (𝟙_ C)))

end Unit

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasDerivedCategory.{w₁} C]
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

/-- The left unit law after the source tensor counit, on a pair whose first factor is the unit
complex. -/
private lemma derivedUnit_comp_toCochain_left (K : CochainComplex C ℤ) :
    ((TauCeti.derivedTensor D).map F.mapDerivedUnitIso.hom).app
          (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        ((F.derivedTensorOfMapToCochain F.mapCochainTensorCurriedIso.hom).app
          (𝟙_ (CochainComplex C ℤ))).app K ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map (λ_ K).hom) =
      (TauCeti.derivedTensorLeftUnitor D).hom.app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) := by
  have hu : ((TauCeti.derivedTensor D).map F.mapDerivedUnitIso.hom).app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
      ((TauCeti.derivedTensor D).map (F.mapDerivedCategoryFactors.hom.app (𝟙_ _))).app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      ((TauCeti.derivedTensor D).map (DerivedCategory.Q.map F.mapCochainUnitIso.hom)).app _ := by
    rw [← mapDerivedUnitIso_hom_comp_mapDerivedCategoryFactors_hom_app, Functor.map_comp]
    -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
    rfl
  have hε := TauCeti.derivedTensorCounit_naturality F.mapCochainUnitIso.hom
    (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K))
  have hφ := F.mapDerivedCategoryFactors.inv.naturality (λ_ K).hom
  have hid := F.mapDerivedCategoryFactors.inv_hom_id_app K
  have hl := (TauCeti.derivedTensorLeftUnitor D).hom.naturality
    (F.mapDerivedCategoryFactors.hom.app K)
  rw [← cancel_mono (F.mapDerivedCategoryFactors.hom.app K)]
  refine Eq.trans ?_ hl
  simp only [Functor.map_id, Category.id_comp, MonoidalCategory.tensorHom_id, Functor.comp_obj,
    Functor.comp_map] at hε hφ hid ⊢
  simp only [derivedTensorOfMapToCochain_app_app, Category.assoc,
    mapCochainTensorCurriedIso_hom_app_app, Functor.comp_obj]
  rw [reassoc_of% hu, ← reassoc_of% hφ, hid, Category.comp_id,
    ← NatTrans.naturality_assoc, reassoc_of% hε, ← Functor.map_comp, ← Functor.map_comp,
    mapCochainTensorIso_left_unitality]
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  exact congr(_ ≫ $((TauCeti.derivedTensorLeftUnitor_hom_app_Q D _).symm))

/-- The right unit law after the source tensor counit, on a pair whose second factor is the unit
complex. -/
private lemma derivedUnit_comp_toCochain_right (K : CochainComplex C ℤ) :
    ((TauCeti.derivedTensor D).obj
          (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K))).map F.mapDerivedUnitIso.hom ≫
        ((F.derivedTensorOfMapToCochain F.mapCochainTensorCurriedIso.hom).app K).app
          (𝟙_ (CochainComplex C ℤ)) ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map (ρ_ K).hom) =
      (TauCeti.derivedTensorRightUnitor D).hom.app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) := by
  have hu : ((TauCeti.derivedTensor D).obj
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K))).map F.mapDerivedUnitIso.hom ≫
      ((TauCeti.derivedTensor D).map (F.mapDerivedCategoryFactors.hom.app K)).app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj (𝟙_ _))) ≫
      ((TauCeti.derivedTensor D).obj _).map (F.mapDerivedCategoryFactors.hom.app (𝟙_ _)) =
      ((TauCeti.derivedTensor D).map (F.mapDerivedCategoryFactors.hom.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (DerivedCategory.Q.map F.mapCochainUnitIso.hom) := by
    rw [← mapDerivedUnitIso_hom_comp_mapDerivedCategoryFactors_hom_app, Functor.map_comp]
    -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
    exact NatTrans.naturality_assoc _ _ _
  have hε := TauCeti.derivedTensorCounit_naturality
    (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K)) F.mapCochainUnitIso.hom
  have hφ := F.mapDerivedCategoryFactors.inv.naturality (ρ_ K).hom
  have hid := F.mapDerivedCategoryFactors.inv_hom_id_app K
  have hl := (TauCeti.derivedTensorRightUnitor D).hom.naturality
    (F.mapDerivedCategoryFactors.hom.app K)
  rw [← cancel_mono (F.mapDerivedCategoryFactors.hom.app K)]
  refine Eq.trans ?_ hl
  simp only [Functor.map_id, NatTrans.id_app, Category.id_comp, MonoidalCategory.id_tensorHom,
    Functor.comp_obj, Functor.comp_map] at hε hφ hid ⊢
  simp only [derivedTensorOfMapToCochain_app_app, Category.assoc,
    mapCochainTensorCurriedIso_hom_app_app, Functor.comp_obj]
  rw [reassoc_of% hu, ← reassoc_of% hφ, hid, Category.comp_id,
    reassoc_of% hε, ← Functor.map_comp, ← Functor.map_comp,
    mapCochainTensorIso_right_unitality]
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  exact congr(_ ≫ $((TauCeti.derivedTensorRightUnitor_hom_app_Q D _).symm))

variable [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

/-- The canonical derived tensor comparison of an exact monoidal functor is compatible with the
left unitors of the derived tensor products. -/
@[reassoc]
theorem mapDerivedTensorComparison_left_unitality (X : DerivedCategory C) :
    ((TauCeti.derivedTensor D).map F.mapDerivedUnitIso.hom).app (F.mapDerivedCategory.obj X) ≫
        ((F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom).app _).app X ≫
        F.mapDerivedCategory.map ((TauCeti.derivedTensorLeftUnitor C).hom.app X) =
      (TauCeti.derivedTensorLeftUnitor D).hom.app (F.mapDerivedCategory.obj X) := by
  let τ : F.mapDerivedCategory ⋙ (TauCeti.derivedTensor D).obj
      ((DerivedCategory.singleFunctor D 0).obj (𝟙_ D)) ⟶ F.mapDerivedCategory :=
    whiskerLeft F.mapDerivedCategory ((TauCeti.derivedTensor D).map F.mapDerivedUnitIso.hom) ≫
      (F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom).app _ ≫
      whiskerRight (TauCeti.derivedTensorLeftUnitor C).hom F.mapDerivedCategory
  suffices h : τ = whiskerLeft F.mapDerivedCategory (TauCeti.derivedTensorLeftUnitor D).hom from
    congr($(h).app X)
  refine Localization.natTrans_ext DerivedCategory.Q (quasiIso C (.up ℤ)) fun K ↦ ?_
  simp only [τ, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    TauCeti.derivedTensorLeftUnitor_hom_app_Q, Functor.map_comp]
  rw [← F.derivedUnit_comp_toCochain_left K]
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  exact congr(_ ≫ $(F.mapDerivedTensorComparison_fac_app_app_assoc
    F.mapCochainTensorCurriedIso.hom (𝟙_ _) K _))

/-- The canonical derived tensor comparison of an exact monoidal functor is compatible with the
right unitors of the derived tensor products. -/
@[reassoc]
theorem mapDerivedTensorComparison_right_unitality (X : DerivedCategory C) :
    ((TauCeti.derivedTensor D).obj (F.mapDerivedCategory.obj X)).map F.mapDerivedUnitIso.hom ≫
        ((F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom).app X).app _ ≫
        F.mapDerivedCategory.map ((TauCeti.derivedTensorRightUnitor C).hom.app X) =
      (TauCeti.derivedTensorRightUnitor D).hom.app (F.mapDerivedCategory.obj X) := by
  let γ := F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom
  let τ : F.mapDerivedCategory ⋙ (TauCeti.derivedTensor D).flip.obj
      ((DerivedCategory.singleFunctor D 0).obj (𝟙_ D)) ⟶ F.mapDerivedCategory :=
    whiskerLeft F.mapDerivedCategory
        ((TauCeti.derivedTensor D).flip.map F.mapDerivedUnitIso.hom) ≫
      ((flipFunctor _ _ _).map γ).app _ ≫
      whiskerRight (TauCeti.derivedTensorRightUnitor C).hom F.mapDerivedCategory
  suffices h : τ = whiskerLeft F.mapDerivedCategory (TauCeti.derivedTensorRightUnitor D).hom from
    congr($(h).app X)
  refine Localization.natTrans_ext DerivedCategory.Q (quasiIso C (.up ℤ)) fun K ↦ ?_
  simp only [τ, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    TauCeti.derivedTensorRightUnitor_hom_app_Q, Functor.map_comp]
  rw [← F.derivedUnit_comp_toCochain_right K]
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  exact congr(_ ≫ $(F.mapDerivedTensorComparison_fac_app_app_assoc
    F.mapCochainTensorCurriedIso.hom K (𝟙_ _) _))

end CategoryTheory.Functor
