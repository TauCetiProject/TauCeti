/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Single
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal
import TauCeti.Algebra.Homology.Monoidal.Tensor.Single

/-!
# The derived tensor comparison on objects in degree `0`

Let `F : C ⥤ D` be an exact functor of abelian monoidal categories with invertible tensorators
that preserves the coproducts forming total tensor complexes, for example a left adjoint. It has a
derived comparison `F(X) ⊗ᴸ F(Y) ⟶ F(X ⊗ᴸ Y)`. On objects `A` and `B` in degree `0` it induces the
tensorator `F A ⊗ F B ⟶ F (A ⊗ B)`, through the morphisms `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`
(`TauCeti.derivedTensorSingle`) of `C` and `D`. Hence such functors, when they are monoidal,
preserve cup products with values in the underived tensor product.

## Main results

* `CategoryTheory.Functor.mapDerivedTensorComparison_derivedTensorSingle`: compatibility of
  `TauCeti.derivedTensorSingle` with such a functor.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w₁ w₂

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
`F M ⊗ᴸ F N ⟶ F (M ⊗ᴸ N)` of an exact functor `F` with invertible tensorators that preserves the
coproducts forming total tensor complexes, on objects `A` and `B` in degree `0`, induces the
tensorator `F A ⊗ F B ⟶ F (A ⊗ B)` through the morphisms `TauCeti.derivedTensorSingle`. -/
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
  rw [mapCochainTensorCurriedIso_hom_app_app] at hγ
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
