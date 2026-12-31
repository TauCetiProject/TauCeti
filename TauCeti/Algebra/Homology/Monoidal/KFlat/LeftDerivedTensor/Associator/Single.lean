/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Single
import TauCeti.Algebra.Homology.Monoidal.Tensor.Single

/-!
# Associators and the morphism from the derived to the underived tensor product

For objects `A` and `B` of an abelian monoidal category, `TauCeti.derivedTensorSingle A B` is the
morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`. For three objects this gives two morphisms from
`(A[0] ⊗ᴸ B[0]) ⊗ᴸ D[0]` to `(A ⊗ (B ⊗ D))[0]`, and this file proves that they agree up to the
associators. Associativity of cup products with values in underived tensor products follows.

## Main results

* `TauCeti.derivedTensorSingle_associator`: compatibility with the associators.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory C] [HasDerivedCategory.{w} C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

/-- The morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]` is compatible with the associator of the derived
tensor product and the associator of `C`. -/
@[reassoc]
theorem derivedTensorSingle_associator (A B D : C) :
    ((derivedTensor C).map (derivedTensorSingle A B)).app ((singleFunctor C 0).obj D) ≫
        derivedTensorSingle (A ⊗ B) D ≫ (singleFunctor C 0).map (α_ A B D).hom =
      (((derivedTensorAssociator C).hom.app ((singleFunctor C 0).obj A)).app
          ((singleFunctor C 0).obj B)).app ((singleFunctor C 0).obj D) ≫
        ((derivedTensor C).obj ((singleFunctor C 0).obj A)).map (derivedTensorSingle B D) ≫
        derivedTensorSingle A (B ⊗ D) := by
  let K (M : C) : CochainComplex C ℤ := (single C (.up ℤ) 0).obj M
  -- The comparison `M[0] ⊗ N[0] ⟶ (M ⊗ N)[0]` of complexes.
  let s (M N : C) : K M ⊗ K N ⟶ K (M ⊗ N) :=
    ((MonoidalCategory.curriedTensor C).mapBifunctorSingleIso M N 0 0).hom
  have hs (M N : C) : derivedTensorSingle M N =
      ((derivedTensorCounit C).app (K M)).app (K N) ≫ Q.map (s M N) := by
    rw [derivedTensorSingle_eq, tensorSingleIso_hom]
  have h₁ := derivedTensorCounit_naturality (s A B) (𝟙 (K D))
  have h₂ := derivedTensorCounit_naturality (𝟙 (K A)) (s B D)
  have h₃ : Q.map (s A B ▷ K D) ≫ Q.map (s (A ⊗ B) D) ≫ (singleFunctor C 0).map (α_ A B D).hom =
      Q.map (α_ (K A) (K B) (K D)).hom ≫ Q.map (K A ◁ s B D) ≫ Q.map (s A (B ⊗ D)) := by
    simp only [← Q_map_single_map, ← Functor.map_comp]
    exact congrArg (fun u ↦ Q.map u) (mapBifunctorSingleIso_hom_comp_associator A B D)
  have h₄ := CochainComplex.derivedTensorAssociator_hom_app_app_app_comp_counit (K A) (K B) (K D)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, NatTrans.id_app,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at h₁ h₂
  -- `(singleFunctor C 0).obj M` is by definition `Q.obj (K M)`.
  change ((derivedTensor C).map (derivedTensorSingle A B)).app (Q.obj (K D)) ≫ _ =
    (((derivedTensorAssociator C).hom.app (Q.obj (K A))).app (Q.obj (K B))).app (Q.obj (K D)) ≫
      ((derivedTensor C).obj (Q.obj (K A))).map (derivedTensorSingle B D) ≫ _
  rw [hs, hs, hs, hs, Functor.map_comp, Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, reassoc_of% h₄]

end TauCeti
