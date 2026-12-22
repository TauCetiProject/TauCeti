/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.CupProduct
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Shift
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.ShiftedHom

/-!
# Exact monoidal functors preserve cup products

Let `F : C ⥤ D` be an exact monoidal functor between abelian monoidal categories with derived
tensor products, which also preserves the coproducts that form total tensor complexes (for example
a left adjoint), such as the inverse image of sheaves of `Λ`-modules, for a fixed ring `Λ`, along a
morphism of sites. A class `x ∈ Hⁱ(M) = Hom(𝟙, M⟦i⟧)` has an image `F^* x ∈ Hⁱ(F M)`, given by
`CategoryTheory.Functor.mapShiftedHomUnit`. This file proves that `F^*` commutes with cup products:
the canonical comparison `F M ⊗ᴸ F N ⟶ F (M ⊗ᴸ N)` sends `F^* x ∪ F^* y` to `F^* (x ∪ y)`. The
comparison need not be an isomorphism.

The proof uses that the comparison commutes with shifts in the first variable
(`CategoryTheory.Functor.mapDerivedTensorComparison_shiftLeft`).

## Main declarations

* `CategoryTheory.Functor.mapShiftedHomUnit_derivedCup`: compatibility with cup products.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w₁ w₂

namespace CategoryTheory.Functor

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
lemma derivedCupLeft_mapShiftedHomUnit (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i)
    (N : DerivedCategory C) :
    (F.mapShiftedHomUnit x).derivedCupLeft (Fᴰ.obj N) ≫ (((γ).app M).app N)⟦i⟧' =
      (x.derivedCupLeft N).map Fᴰ := by
  have h₁ := F.mapDerivedTensorComparison_shiftLeft M N i
  have h₂ := NatTrans.congr_app ((γ).naturality x) N
  have h₃ := F.mapDerivedTensorComparison_left_unitality N
  dsimp at h₂
  rw [← cancel_epi ((TauCeti.derivedTensorLeftUnitor D).hom.app _)]
  simp only [ShiftedHom.derivedCupLeft_eq, mapShiftedHomUnit_eq, ShiftedHom.map, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [h₁, reassoc_of% h₂, ← h₃]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]

/-- **Exact monoidal functors preserve cup products.** Let `F` be an exact monoidal functor which
also preserves the coproducts that form total tensor complexes. For `x ∈ Hⁱ(M)` and `y ∈ Hʲ(N)`,
the canonical comparison `F M ⊗ᴸ F N ⟶ F (M ⊗ᴸ N)` sends `F^* x ∪ F^* y` to `F^* (x ∪ y)`. -/
theorem mapShiftedHomUnit_derivedCup (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) N j) (h : i + j = n) :
    (F.mapShiftedHomUnit x).derivedCup (F.mapShiftedHomUnit y) h ≫ (((γ).app M).app N)⟦n⟧' =
      F.mapShiftedHomUnit (x.derivedCup y h) := by
  have hn := (shiftFunctorAdd' (DerivedCategory D) i j n h).inv.naturality (((γ).app M).app N)
  dsimp at hn
  rw [ShiftedHom.derivedCup_eq_comp_derivedCupLeft, ShiftedHom.derivedCup_eq_comp_derivedCupLeft,
    mapShiftedHomUnit_eq _ (y.comp _ _), ShiftedHom.map_comp, ← F.derivedCupLeft_mapShiftedHomUnit,
    mapShiftedHomUnit_eq _ y]
  simp only [ShiftedHom.comp, Category.assoc, Functor.map_comp]
  rw [hn]

end CategoryTheory.Functor
