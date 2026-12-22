/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.CupProduct
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Shift

/-!
# Exact monoidal functors preserve cup products

Let `F : C ⥤ D` be an exact monoidal functor between abelian monoidal categories with derived
tensor products, which also preserves the coproducts that form total tensor complexes (for example
a left adjoint), such as the inverse image of sheaves of `Λ`-modules, for a fixed ring `Λ`, along a
morphism of sites. A class `x ∈ Hⁱ(M) = Hom(𝟙, M⟦i⟧)` has an image `F^* x ∈ Hⁱ(F M)`, using the
identification of `F 𝟙` with `𝟙`; this needs only that `F` is exact and monoidal. This file proves
that `F^*` commutes with cup products: the canonical comparison `F M ⊗ᴸ F N ⟶ F (M ⊗ᴸ N)` sends
`F^* x ∪ F^* y` to `F^* (x ∪ y)`. The comparison need not be an isomorphism.

The proof uses that the comparison commutes with shifts in the first variable
(`CategoryTheory.Functor.mapDerivedTensorComparison_shiftLeft`).

## Main declarations

* `CategoryTheory.Functor.mapCohomology`: the map `Hⁱ(M) → Hⁱ(F M)`.
* `CategoryTheory.Functor.mapCohomology_derivedCup`: compatibility with cup products.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w₁ w₂

namespace CategoryTheory.Functor

section Cohomology

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {M M' : DerivedCategory C} {i : ℤ}

/-- The derived functor of `F`. -/
local notation "Fᴰ" => F.mapDerivedCategory

/-- The map `Hⁱ(M) → Hⁱ(F M)` induced by an exact monoidal functor `F`: apply `F` to a morphism
`𝟙 ⟶ M⟦i⟧`, and identify `F 𝟙` with `𝟙`. -/
def mapCohomology (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    ShiftedHom ((singleFunctor D 0).obj (𝟙_ D)) (Fᴰ.obj M) i :=
  F.mapDerivedUnitIso.hom ≫ x.map Fᴰ

/-- The formula for the map `Hⁱ(M) → Hⁱ(F M)`. -/
lemma mapCohomology_eq (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapCohomology x = F.mapDerivedUnitIso.hom ≫ x.map Fᴰ :=
  (rfl)

/-- The map `Hⁱ(M) → Hⁱ(F M)` is additive. -/
@[simp]
lemma mapCohomology_add (x y : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapCohomology (x + y) = F.mapCohomology x + F.mapCohomology y := by
  simp only [mapCohomology_eq, ShiftedHom.map_add, Preadditive.comp_add]

/-- The map `Hⁱ(M) → Hⁱ(F M)` sends `0` to `0`. -/
@[simp]
lemma mapCohomology_zero :
    F.mapCohomology (0 : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) = 0 := by
  simp only [mapCohomology_eq, ShiftedHom.map_zero, Limits.comp_zero]

/-- The map `Hⁱ(M) → Hⁱ(F M)` commutes with negation. -/
@[simp]
lemma mapCohomology_neg (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapCohomology (-x) = -F.mapCohomology x := by
  simp only [mapCohomology_eq, ShiftedHom.map, Functor.map_neg, Preadditive.neg_comp,
    Preadditive.comp_neg]

/-- The map `Hⁱ(M) → Hⁱ(F M)` is `R`-linear when `F` is. -/
@[simp]
lemma mapCohomology_smul {R : Type*} [Ring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] [F.Linear R] (r : R)
    (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapCohomology (r • x) = r • F.mapCohomology x := by
  simp only [mapCohomology_eq, ShiftedHom.map_smul, Linear.comp_smul]

/-- The map `Hⁱ(M) → Hⁱ(F M)` is natural in `M`. -/
lemma mapCohomology_comp (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) (f : M ⟶ M') :
    F.mapCohomology (x ≫ f⟦i⟧' : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M' i) =
      F.mapCohomology x ≫ (Fᴰ.map f)⟦i⟧' := by
  simp only [mapCohomology_eq, ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality]

end Cohomology

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]
  [BraidedCategory D] [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The canonical comparison `F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)`. -/
local notation "γ" => F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom

/-- The derived functor of `F`. -/
local notation "Fᴰ" => F.mapDerivedCategory

variable {M N : DerivedCategory C} {i j n : ℤ}

/-- Tensoring with a class commutes with an exact monoidal functor. -/
lemma derivedCupLeft_mapCohomology (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i)
    (N : DerivedCategory C) :
    (F.mapCohomology x).derivedCupLeft (Fᴰ.obj N) ≫ (((γ).app M).app N)⟦i⟧' =
      (x.derivedCupLeft N).map Fᴰ := by
  have h₁ := F.mapDerivedTensorComparison_shiftLeft M N i
  have h₂ := NatTrans.congr_app ((γ).naturality x) N
  have h₃ := F.mapDerivedTensorComparison_left_unitality N
  dsimp at h₂
  rw [← cancel_epi ((TauCeti.derivedTensorLeftUnitor D).hom.app _)]
  simp only [ShiftedHom.derivedCupLeft_eq, mapCohomology_eq, ShiftedHom.map, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [h₁, reassoc_of% h₂, ← h₃]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]

/-- **Exact monoidal functors preserve cup products.** Let `F` be an exact monoidal functor which
also preserves the coproducts that form total tensor complexes. For `x ∈ Hⁱ(M)` and `y ∈ Hʲ(N)`,
the canonical comparison `F M ⊗ᴸ F N ⟶ F (M ⊗ᴸ N)` sends `F^* x ∪ F^* y` to `F^* (x ∪ y)`. -/
theorem mapCohomology_derivedCup (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) N j) (h : i + j = n) :
    (F.mapCohomology x).derivedCup (F.mapCohomology y) h ≫ (((γ).app M).app N)⟦n⟧' =
      F.mapCohomology (x.derivedCup y h) := by
  have hn := (shiftFunctorAdd' (DerivedCategory D) i j n h).inv.naturality (((γ).app M).app N)
  dsimp at hn
  rw [ShiftedHom.derivedCup_eq_comp_derivedCupLeft, ShiftedHom.derivedCup_eq_comp_derivedCupLeft,
    mapCohomology_eq _ (y.comp _ _), ShiftedHom.map_comp, ← F.derivedCupLeft_mapCohomology,
    mapCohomology_eq _ y]
  simp only [ShiftedHom.comp, Category.assoc, Functor.map_comp]
  rw [hn]

end CategoryTheory.Functor
