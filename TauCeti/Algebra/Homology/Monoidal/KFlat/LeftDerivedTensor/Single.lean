/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.Algebra.Homology.Monoidal.Tensor.LocalizedSingle
import TauCeti.Algebra.Homology.Monoidal.Tensor.Single

/-!
# From the derived to the underived tensor product of two objects

Let `C` be an abelian monoidal category with a derived tensor product `⊗ᴸ`, and let `A` and `B` be
objects of `C`, placed in degree `0` of the derived category. The universal comparison of the
derived tensor product with the tensor product of complexes gives a morphism
`A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`. It is natural in `A` and `B`, compatible with the unitors and the
braidings, and an isomorphism when one of `A` and `B` is flat.

This is the morphism which turns a cup product with values in a derived tensor product into one
with values in the tensor product. In homology of degree `0` it is the morphism
`Tor₀(A, B) ⟶ A ⊗ B`.

## Main declarations

* `TauCeti.derivedTensorSingle A B`: the morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`.
* `TauCeti.derivedTensorSingle_naturality`: naturality in both objects.
* `TauCeti.isIso_derivedTensorSingle_of_flat_left`,
  `TauCeti.isIso_derivedTensorSingle_of_flat_right`: invertibility for flat objects.
* `TauCeti.derivedTensorSingle_leftUnitor`, `TauCeti.derivedTensorSingle_rightUnitor`: the unit
  laws.
* `TauCeti.derivedTensorBraiding_hom_comp_derivedTensorSingle`: compatibility with the braidings.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

namespace TauCeti

/-! Two definitional equalities are used throughout this file. The object
`(singleFunctor C 0).obj X` is `Q.obj ((single C (.up ℤ) 0).obj X)`
(`DerivedCategory.Q_obj_single_obj`), so the counit of the derived tensor product on complexes
applies to it. The degree `0 + 0` of the target of `TauCeti.tensorSingleIso A B 0 0` reduces to `0`.
The last steps of the proofs use these equalities, so they are given as terms. -/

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
  -- The target of `tensorSingleIso` is in degree `0 + 0`, which reduces to `0`.
  exact congrArg _ (tensorSingleIso_hom_naturality 0 0 f g)

/-- If `A` is flat, then `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]` is an isomorphism. -/
instance isIso_derivedTensorSingle_of_flat_left (A B : C)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft A)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft A)] :
    IsIso (derivedTensorSingle A B) := by
  have := CochainComplex.isKFlat_single_of_flat A 0
  rw [derivedTensorSingle_eq]
  infer_instance

/-- If `B` is flat, then `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]` is an isomorphism. -/
instance isIso_derivedTensorSingle_of_flat_right (A B : C)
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
  -- The lemma on the unitor is about `Q.obj (B[0])`, which is `(singleFunctor C 0).obj B`.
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
  -- The lemma on the unitor is about `Q.obj (A[0])`, which is `(singleFunctor C 0).obj A`.
  exact (congrArg _ h).trans (derivedTensorRightUnitor_hom_app_Q C _).symm

/-- The morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]` carries the braiding of the derived tensor product to
the braiding of the tensor product. -/
@[reassoc]
theorem derivedTensorBraiding_hom_comp_derivedTensorSingle (A B : C) :
    ((derivedTensorBraiding C).hom.app ((singleFunctor C 0).obj A)).app
        ((singleFunctor C 0).obj B) ≫ derivedTensorSingle B A =
      derivedTensorSingle A B ≫ (singleFunctor C 0).map (β_ A B).hom := by
  rw [derivedTensorSingle_eq, derivedTensorSingle_eq]
  -- The lemma on the braiding is about `Q.obj (A[0])` and `Q.obj (B[0])`, which are
  -- `(singleFunctor C 0).obj A` and `(singleFunctor C 0).obj B`; the degree `0 + 0` reduces to `0`.
  exact (CochainComplex.derivedTensorBraiding_hom_app_app_comp_counit_assoc _ _ _).trans
    ((_ ≫= Q_map_braiding_hom_comp_tensorSingleIso_hom A B).trans (Category.assoc _ _ _).symm)

end TauCeti
