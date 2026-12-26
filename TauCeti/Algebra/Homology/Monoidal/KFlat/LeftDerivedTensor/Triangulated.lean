/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Shift
import TauCeti.Algebra.Homology.Monoidal.KFlat.Triangulated

/-!
# Exactness of the unbounded derived tensor product

Under the braided and graded tensor hypotheses of `TauCeti.derivedTensor` and a K-flat left
derivability structure, the derived tensor product is triangulated in each variable with
the shift comparisons of `TauCeti.derivedTensorShift₁Iso` and `TauCeti.derivedTensorShift₂Iso`.
The comparison with a K-flat model gives exactness in the second variable. The derived
braiding transports it to the first variable.
-/

open CategoryTheory CategoryTheory.Functor CochainComplex DerivedCategory TauCeti

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory C] [HasDerivedCategory C]
  [(KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

/-- The derived tensor product is triangulated in the second variable. -/
public instance DerivedCategory.derivedTensor_obj_isTriangulated (X : DerivedCategory C) :
    ((derivedTensor C).obj X).IsTriangulated := by
  obtain ⟨P, _, ⟨i⟩⟩ := exists_isKFlat_Q_obj_iso X
  have := (isTriangulated_iff_of_iso
    (leftDerivedTensorObjIsoKFlatTensor (derivedTensor C) (derivedTensorCounit C) P)).mpr
      inferInstance
  have : NatTrans.CommShift ((derivedTensor C).mapIso i).hom ℤ := by
    rw [Functor.mapIso_hom]
    infer_instance
  exact isTriangulated_of_iso ((derivedTensor C).mapIso i)

/-- The derived tensor product is triangulated in the first variable. -/
public instance DerivedCategory.derivedTensor_flip_obj_isTriangulated (X : DerivedCategory C) :
    ((derivedTensor C).flip.obj X).IsTriangulated :=
  isTriangulated_of_iso ((derivedTensorBraiding C).app X)
