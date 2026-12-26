/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal
public import TauCeti.Algebra.Homology.Monoidal.Tensor.LocalizedSingle
import TauCeti.Algebra.Homology.Monoidal.Tensor.Single

/-!
# From the derived to the underived tensor product of two objects

Let `C` be an abelian monoidal category with a derived tensor product `⊗ᴸ`, and let `A` and `B` be
objects of `C`, placed in degree `0` of the derived category. The universal comparison of the
derived tensor product with the tensor product of complexes gives a morphism
`A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`. It is natural in `A` and `B`, compatible with the unitors, an
isomorphism when one of `A` and `B` is flat, and compatible with exact monoidal functors.

This is the morphism which turns a cup product with values in a derived tensor product into one
with values in the tensor product.

## Main declarations

* `TauCeti.derivedTensorSingle A B`: the morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`.
* `TauCeti.derivedTensorSingle_naturality`: naturality in both objects.
* `TauCeti.isIso_derivedTensorSingle_of_flat_left`,
  `TauCeti.isIso_derivedTensorSingle_of_flat_right`: invertibility for flat objects.
* `TauCeti.derivedTensorSingle_leftUnitor`, `TauCeti.derivedTensorSingle_rightUnitor`: the unit
  laws.
* `CategoryTheory.Functor.mapDerivedTensorComparison_derivedTensorSingle`: compatibility with an
  exact monoidal functor.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w₁ w₂

section Derived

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

namespace TauCeti

/-- The canonical morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]` from the derived tensor product of two
objects in degree `0` to their tensor product: the comparison with the tensor product of
complexes, followed by `A[0] ⊗ B[0] ≅ (A ⊗ B)[0]` (`TauCeti.tensorSingleIso`). -/
def derivedTensorSingle (A B : C) :
    ((derivedTensor C).obj ((singleFunctor C 0).obj A)).obj ((singleFunctor C 0).obj B) ⟶
      (singleFunctor C 0).obj (A ⊗ B) :=
  ((derivedTensorCounit C).app ((single C (.up ℤ) 0).obj A)).app ((single C (.up ℤ) 0).obj B) ≫
    (tensorSingleIso A B 0 0).hom

/-- The formula for the morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`. -/
lemma derivedTensorSingle_eq (A B : C) :
    derivedTensorSingle A B =
      ((derivedTensorCounit C).app ((single C (.up ℤ) 0).obj A)).app
          ((single C (.up ℤ) 0).obj B) ≫
        (tensorSingleIso A B 0 0).hom :=
  (rfl)

/-- The morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]` is natural in both objects. -/
@[reassoc]
theorem derivedTensorSingle_naturality {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    ((derivedTensor C).map ((singleFunctor C 0).map f)).app ((singleFunctor C 0).obj B) ≫
        ((derivedTensor C).obj ((singleFunctor C 0).obj A')).map ((singleFunctor C 0).map g) ≫
        derivedTensorSingle A' B' =
      derivedTensorSingle A B ≫ (singleFunctor C 0).map (f ⊗ₘ g) := by
  have h := derivedTensorCounit_naturality ((single C (.up ℤ) 0).map f)
    ((single C (.up ℤ) 0).map g)
  simp only [Q_map_single_map, Q_obj_single_obj] at h
  simp only [derivedTensorSingle_eq, Category.assoc]
  rw [reassoc_of% h]
  exact congrArg _ (tensorSingleIso_hom_naturality 0 0 f g)

/-- If `A` is flat, then `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]` is an isomorphism. -/
theorem isIso_derivedTensorSingle_of_flat_left (A B : C)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft A)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft A)] :
    IsIso (derivedTensorSingle A B) := by
  have := CochainComplex.isKFlat_single_of_flat A 0
  rw [derivedTensorSingle_eq]
  infer_instance

/-- If `B` is flat, then `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]` is an isomorphism. -/
theorem isIso_derivedTensorSingle_of_flat_right (A B : C)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft B)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft B)] :
    IsIso (derivedTensorSingle A B) := by
  have := CochainComplex.isKFlat_single_of_flat B 0
  rw [derivedTensorSingle_eq]
  infer_instance

/-- Under the identification `𝟙 ⊗ B ≅ B`, the morphism `𝟙[0] ⊗ᴸ B[0] ⟶ (𝟙 ⊗ B)[0]` is the left
unitor of the derived tensor product. -/
@[reassoc]
theorem derivedTensorSingle_leftUnitor (B : C) :
    derivedTensorSingle (𝟙_ C) B ≫ (singleFunctor C 0).map (λ_ B).hom =
      (derivedTensorLeftUnitor C).hom.app ((singleFunctor C 0).obj B) := by
  have h := congrArg (fun u ↦ Q.map u) (mapBifunctorSingleIso_hom_comp_leftUnitor B)
  rw [Functor.map_comp, Q_map_single_map] at h
  rw [derivedTensorSingle_eq, tensorSingleIso_hom, Category.assoc]
  exact (congrArg _ h).trans (derivedTensorLeftUnitor_hom_app_Q C _).symm

/-- Under the identification `A ⊗ 𝟙 ≅ A`, the morphism `A[0] ⊗ᴸ 𝟙[0] ⟶ (A ⊗ 𝟙)[0]` is the right
unitor of the derived tensor product. -/
@[reassoc]
theorem derivedTensorSingle_rightUnitor (A : C) :
    derivedTensorSingle A (𝟙_ C) ≫ (singleFunctor C 0).map (ρ_ A).hom =
      (derivedTensorRightUnitor C).hom.app ((singleFunctor C 0).obj A) := by
  have h := congrArg (fun u ↦ Q.map u) (mapBifunctorSingleIso_hom_comp_rightUnitor A)
  rw [Functor.map_comp, Q_map_single_map] at h
  rw [derivedTensorSingle_eq, tensorSingleIso_hom, Category.assoc]
  exact (congrArg _ h).trans (derivedTensorRightUnitor_hom_app_Q C _).symm

end TauCeti

end Derived

section Functor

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
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [∀ X Y, IsIso (LaxMonoidal.μ F X Y)]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact monoidal functors and the underived tensor product.** The derived tensor comparison
`F M ⊗ᴸ F N ⟶ F (M ⊗ᴸ N)` of an exact functor `F` with invertible tensorators, on objects `A` and
`B` in degree `0`, induces the tensorator `F A ⊗ F B ⟶ F (A ⊗ B)` through the morphisms
`TauCeti.derivedTensorSingle`. -/
@[reassoc]
theorem CategoryTheory.Functor.mapDerivedTensorComparison_derivedTensorSingle (A B : C) :
    ((TauCeti.derivedTensor D).map ((F.mapDerivedCategorySingleFunctor 0).inv.app A)).app
          ((singleFunctor D 0).obj (F.obj B)) ≫
        ((TauCeti.derivedTensor D).obj _).map ((F.mapDerivedCategorySingleFunctor 0).inv.app B) ≫
        ((F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom).app
          ((singleFunctor C 0).obj A)).app ((singleFunctor C 0).obj B) ≫
        F.mapDerivedCategory.map (TauCeti.derivedTensorSingle A B) =
      TauCeti.derivedTensorSingle (F.obj A) (F.obj B) ≫
        (singleFunctor D 0).map (LaxMonoidal.μ F A B) ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app (A ⊗ B) := by
  let L := (single C (.up ℤ) 0).obj A
  let M := (single C (.up ℤ) 0).obj B
  have hA := F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app A
  have hB := F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app B
  have hAB := F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app (A ⊗ B)
  have hγ := F.mapDerivedTensorComparison_fac_app_app F.mapCochainTensorCurriedIso.hom L M
  rw [derivedTensorOfMapToCochain_app_app, mapCochainTensorCurriedIso_hom_app_app] at hγ
  have hσ := F.mapDerivedCategoryFactors.inv.naturality
    ((MonoidalCategory.curriedTensor C).mapBifunctorSingleIso A B 0 0).hom
  have hc := TauCeti.derivedTensorCounit_naturality
    ((singleMapHomologicalComplex F (.up ℤ) 0).inv.app A)
    ((singleMapHomologicalComplex F (.up ℤ) 0).inv.app B)
  have hτ := congrArg (fun u ↦ Q.map u)
    (F.tensorHom_comp_mapCochainTensorIso_hom_comp_mapBifunctorSingleIso A B 0 0)
  dsimp only [Functor.comp_map] at hσ
  simp only [Functor.map_comp] at hτ
  have hT {X Y Z X' Y' Z' : DerivedCategory D} (a : X ⟶ Y) (f : Y ⟶ Z) (b : X' ⟶ Y')
      (g : Y' ⟶ Z') : ((TauCeti.derivedTensor D).map a).app X' ≫
        ((TauCeti.derivedTensor D).obj Y).map b ≫ ((TauCeti.derivedTensor D).map f).app Y' ≫
          ((TauCeti.derivedTensor D).obj Z).map g =
      ((TauCeti.derivedTensor D).map (a ≫ f)).app X' ≫
        ((TauCeti.derivedTensor D).obj Z).map (b ≫ g) := by
    simp
  have hAB' : (F.mapDerivedCategorySingleFunctor 0).inv.app (A ⊗ B) =
      Q.map ((singleMapHomologicalComplex F (.up ℤ) 0).inv.app (A ⊗ B)) ≫
        F.mapDerivedCategoryFactors.inv.app ((single C (.up ℤ) 0).obj (A ⊗ B)) :=
    (F.mapDerivedCategoryFactors.app _).eq_comp_inv.2 hAB
  have hT' := hT ((F.mapDerivedCategorySingleFunctor 0).inv.app A)
    (F.mapDerivedCategoryFactors.hom.app L) ((F.mapDerivedCategorySingleFunctor 0).inv.app B)
    (F.mapDerivedCategoryFactors.hom.app M)
  rw [TauCeti.derivedTensorSingle_eq, TauCeti.tensorSingleIso_hom, Functor.map_comp]
  -- The objects `Q.obj ((single C _ 0).obj X)` and `(singleFunctor C 0).obj X` agree by
  -- `DerivedCategory.Q_obj_single_obj`, so the equations are composed up to this identification.
  refine (congrArg (fun u ↦ _ ≫ _ ≫ u) ((reassoc_of% hγ) _)).trans ?_
  refine ((reassoc_of% hT') _).trans ?_
  refine (congrArg₂ (fun u v ↦ ((TauCeti.derivedTensor D).map u).app _ ≫
    ((TauCeti.derivedTensor D).obj _).map v ≫ _) hA hB).trans ?_
  refine ((reassoc_of% hc) _).trans ?_
  rw [hAB', TauCeti.derivedTensorSingle_eq, TauCeti.tensorSingleIso_hom, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (fun u ↦ _ ≫ _ ≫ u) hσ.symm).trans ?_
  exact (reassoc_of% hτ) _

end Functor
