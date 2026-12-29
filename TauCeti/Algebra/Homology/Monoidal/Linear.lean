/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.Algebra.Homology.Monoidal.Preadditive

/-!
# Homological complexes form a monoidal linear category

If the tensor product of a monoidal preadditive category `C` is `R`-linear in each variable, then
so is the tensor product of homological complexes in `C`: the monoidal category of homological
complexes is `CategoryTheory.MonoidalLinear R`. As for additivity
(`HomologicalComplex.monoidalPreadditive`), the linearity laws are checked on the homogeneous
summands `X.X p ⊗ Y.X q` of the tensor product.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable (R : Type*) [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [Linear R C] [MonoidalLinear R C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

-- As in `HomologicalComplex.monoidalPreadditive`, tensoring preserves the empty colimit because it
-- is additive.
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- **Homological complexes form a monoidal linear category**: whiskering on either side is
`R`-linear, because on each homogeneous summand `X.X p ⊗ Y.X q` of the tensor product it is
whiskering in `C`. -/
instance monoidalLinear : MonoidalLinear R (HomologicalComplex C c) where
  whiskerLeft_smul X Y Z r f := by
    ext j
    refine mapBifunctor.hom_ext fun p q h ↦ ?_
    -- `mapBifunctor.hom_ext` states the summand inclusions as `ιMapBifunctor`, of which
    -- `ιTensorObj` is the abbreviation for the tensor product of complexes.
    change ιTensorObj X Y p q j h ≫ _ = ιTensorObj X Y p q j h ≫ _
    simp only [ι_whiskerLeft, smul_f_apply, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
  smul_whiskerRight r Y Z f X := by
    ext j
    refine mapBifunctor.hom_ext fun p q h ↦ ?_
    change ιTensorObj Y X p q j h ≫ _ = ιTensorObj Y X p q j h ≫ _
    simp only [ι_whiskerRight, smul_f_apply, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]

end HomologicalComplex
