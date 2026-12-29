/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.Shift
public import TauCeti.CategoryTheory.Triangulated.TensorTriangulated
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Triangulated

/-!
# The derived category is tensor triangulated

Let `C` be a symmetric monoidal abelian category with a derived tensor product, in the sense that
K-flat complexes form a left derivability structure. Then the unbounded derived category of `C`,
with the derived tensor product, is a tensor triangulated category
(`DerivedCategory.isTensorTriangulated`). This applies to modules over a commutative ring.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
-/

public section

open CategoryTheory TauCeti

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [SymmetricCategory C] [HasDerivedCategory.{w} C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

/-- The derived category of a symmetric monoidal abelian category, with the derived tensor product,
is tensor triangulated. -/
instance DerivedCategory.isTensorTriangulated : IsTensorTriangulated (DerivedCategory C) where
  isTriangulated_tensorLeft X :=
    have : NatTrans.CommShift ((derivedTensorIsoCurriedTensor C).app X).hom ℤ :=
      NatTrans.CommShift₂.commShift_app (τ := (derivedTensorIsoCurriedTensor C).hom) (h := .int) X
    Functor.isTriangulated_of_iso ((derivedTensorIsoCurriedTensor C).app X)
