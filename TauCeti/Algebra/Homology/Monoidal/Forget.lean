/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal

/-!
# Forgetting the differential as a monoidal functor

The graded object underlying a tensor product of complexes is the tensor product of the
underlying graded objects. The comparison at the unit identifies the two objects concentrated
in degree zero. Mathlib's `HomologicalComplex.Monoidal.inducingFunctorData` packages both
comparisons and their coherence laws.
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

/-- Forgetting the differential is strong monoidal for the total tensor product of complexes. -/
noncomputable instance forgetMonoidal : (forget C c).Monoidal :=
  Monoidal.fromInducedMonoidal _ (Monoidal.inducingFunctorData C c)

/-- The unit map of `forget` compares the two objects concentrated in degree zero. -/
theorem forget_ε : Functor.LaxMonoidal.ε (forget C c) = (tensorUnitIso C c).hom :=
  (rfl)

/-- In degree zero the unit comparison sends the distinguished copy of the ground tensor unit
in graded objects to the distinguished copy in complexes. -/
@[reassoc (attr := simp)]
theorem tensorUnit₀_inv_forget_ε :
    (GradedObject.Monoidal.tensorUnit₀ (I := I) (C := C)).inv ≫
      Functor.LaxMonoidal.ε (forget C c) 0 = (singleObjXSelf c 0 (𝟙_ C)).inv := by
  rw [forget_ε]
  simp [tensorUnitIso, GradedObject.Monoidal.tensorUnit₀, GradedObject.singleObjApplyIso,
    singleObjXSelf]

/-- The tensorator of `forget` takes the inclusion of a graded summand to the corresponding
summand in the tensor product of complexes. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_forget_μ (X Y : HomologicalComplex C c) (p q n : I) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj X.X Y.X p q n h ≫
      Functor.LaxMonoidal.μ (forget C c) X Y n = ιTensorObj X Y p q n h := by
  exact Category.comp_id _

end HomologicalComplex
