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

/-- The comparison of units for a left derived functor of `F`, applied to the derived functor of an
exact functor `F`, is `mapDerivedUnitIso`. -/
lemma leftDerivedUnitIso_mapDerivedCategoryFactors
    [∀ X₂, PreservesColimit (Functor.empty.{0} C)
      ((MonoidalCategory.curriedTensor C).flip.obj X₂)] :
    F.mapDerivedCategory.leftDerivedUnitIso F.mapDerivedCategoryFactors.hom
        (fun _ _ ↦ inferInstance) =
      F.mapDerivedUnitIso := by
  ext
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  rw [← cancel_mono (F.mapDerivedCategoryFactors.hom.app (𝟙_ (CochainComplex C ℤ)))]
  exact (F.mapDerivedCategory.leftDerivedUnitIso_hom_comp_app _ _).trans
    F.mapDerivedUnitIso_hom_comp_mapDerivedCategoryFactors_hom_app.symm

end Unit

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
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

/-- The canonical derived tensor comparison of an exact monoidal functor is compatible with the
left unitors of the derived tensor products. -/
@[reassoc]
theorem mapDerivedTensorComparison_left_unitality (X : DerivedCategory C) :
    ((TauCeti.derivedTensor D).map F.mapDerivedUnitIso.hom).app (F.mapDerivedCategory.obj X) ≫
        ((F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom).app _).app X ≫
        F.mapDerivedCategory.map ((TauCeti.derivedTensorLeftUnitor C).hom.app X) =
      (TauCeti.derivedTensorLeftUnitor D).hom.app (F.mapDerivedCategory.obj X) := by
  rw [← F.leftDerivedUnitIso_mapDerivedCategoryFactors,
    mapDerivedTensorComparison_eq_leftDerivedTensorComparison]
  exact F.mapDerivedCategory.leftDerivedTensorComparison_left_unitality
    F.mapDerivedCategoryFactors.hom (fun _ _ ↦ inferInstance) X

/-- The canonical derived tensor comparison of an exact monoidal functor is compatible with the
right unitors of the derived tensor products. -/
@[reassoc]
theorem mapDerivedTensorComparison_right_unitality (X : DerivedCategory C) :
    ((TauCeti.derivedTensor D).obj (F.mapDerivedCategory.obj X)).map F.mapDerivedUnitIso.hom ≫
        ((F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom).app X).app _ ≫
        F.mapDerivedCategory.map ((TauCeti.derivedTensorRightUnitor C).hom.app X) =
      (TauCeti.derivedTensorRightUnitor D).hom.app (F.mapDerivedCategory.obj X) := by
  rw [← F.leftDerivedUnitIso_mapDerivedCategoryFactors,
    mapDerivedTensorComparison_eq_leftDerivedTensorComparison]
  exact F.mapDerivedCategory.leftDerivedTensorComparison_right_unitality
    F.mapDerivedCategoryFactors.hom (fun _ _ ↦ inferInstance) X

end CategoryTheory.Functor
