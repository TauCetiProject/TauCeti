/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor

/-!
# Tensor zero-divisors in homological complexes

Each pair of degrees contributes a separate summand to the total tensor product.
Consequently a nonzero tensor of components detects a nonzero tensor of chain maps.
This gives the complex-level step of the vector space example, without boundedness
or finite-dimensionality assumptions. The argument concerns actual chain maps,
before passing to homotopy classes.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

/-- A tensor of chain maps vanishes exactly when every pair of components tensors to zero.
Only the diagonal coproducts defining the source and target tensors are required. -/
theorem tensorHom_eq_zero_iff {K L M N : HomologicalComplex C c}
    (f : K ⟶ L) (g : M ⟶ N) [HasTensor K M] [HasTensor L N] :
    tensorHom f g = 0 ↔ ∀ i j, f.f i ⊗ₘ g.f j = 0 := by
  constructor
  · intro h i j
    apply (cancel_mono (ιTensorObj L N i j (i + j) rfl)).mp
    rw [← ι_tensorHom, h, zero_f, comp_zero, zero_comp]
  · intro h
    apply hom_ext
    intro n
    apply mapBifunctor.hom_ext
    intro i j hij
    rw [ι_tensorHom, h, zero_comp, zero_f, comp_zero]

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ X Y : GradedObject I C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ W X Y Z : GradedObject I C, GradedObject.HasTensor₄ObjExt W X Y Z]

/-- Absence of tensor zero-divisors on morphisms passes to complexes. Applying
`NoTensorZeroDivisorsHom.toObj` gives the corresponding assertion for objects. -/
theorem noTensorZeroDivisorsHom (h : NoTensorZeroDivisorsHom C) :
    NoTensorZeroDivisorsHom (HomologicalComplex C c) := by
  rw [noTensorZeroDivisorsHom_iff]
  intro K L M N f g hfg
  have hc := (tensorHom_eq_zero_iff f g).mp hfg
  by_cases hf : ∀ i, f.f i = 0
  · exact Or.inl (hom_ext _ _ hf)
  obtain ⟨i, hi⟩ := not_forall.mp hf
  exact Or.inr (hom_ext _ _ fun j =>
    (noTensorZeroDivisorsHom_iff.mp h _ _ (hc i j)).resolve_left hi)

end HomologicalComplex
