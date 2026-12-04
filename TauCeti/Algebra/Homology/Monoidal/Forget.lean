/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal

/-!
# The degree-zero unit comparison for forgetting the differential

The lemma `tensorUnit₀_inv_forget_ε` computes the unit comparison of the monoidal functor
`HomologicalComplex.forget` on the canonical copy of the ground tensor unit in degree zero.
Mathlib's `HomologicalComplex.Monoidal.inducingFunctorData` supplies this comparison. The formula
lets us identify a transported enriched identity with the original enriched identity in complexes
at degree zero.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {I : Type*} [AddMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
  [∀ X Y : GradedObject I C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ W X Y Z : GradedObject I C, GradedObject.HasTensor₄ObjExt W X Y Z]

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

/-- In degree zero the unit comparison sends the distinguished copy of the ground tensor unit
in graded objects to the distinguished copy in complexes. -/
@[reassoc (attr := simp)]
theorem tensorUnit₀_inv_forget_ε :
    (GradedObject.Monoidal.tensorUnit₀ (I := I) (C := C)).inv ≫
      Functor.LaxMonoidal.ε (forget C c) 0 = (singleObjXSelf c 0 (𝟙_ C)).inv := by
  -- `Monoidal.inducingFunctorData` takes `tensorUnitIso` as its unit comparison.
  have hε : Functor.LaxMonoidal.ε (forget C c) = (tensorUnitIso C c).hom := rfl
  rw [hε]
  simp [tensorUnitIso, GradedObject.Monoidal.tensorUnit₀, GradedObject.singleObjApplyIso,
    singleObjXSelf]

end HomologicalComplex
