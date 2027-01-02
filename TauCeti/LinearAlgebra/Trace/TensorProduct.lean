/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Trace.Projective
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.RingTheory.TensorProduct.Finite

/-!
# The trace of a tensor product of endomorphisms

`LinearMap.trace_tensorProduct_map` extends `LinearMap.trace_tensorProduct'` to free modules
of arbitrary rank over a commutative semiring. For nonzero factors, finiteness of the tensor
product implies finiteness of both factors, so in infinite rank both sides vanish.
`LinearMap.projectiveTrace_tensorProduct_map` is the same formula for the trace
`LinearMap.projectiveTrace` of endomorphisms of finite projective modules, which need not be free.
-/

public section

open scoped TensorProduct

namespace LinearMap

/-- The trace of `f ⊗ g` on a tensor product of free modules is the product of the traces. -/
theorem trace_tensorProduct_map {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module.Free R M]
    [AddCommMonoid N] [Module R N] [Module.Free R N] (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    trace R (M ⊗[R] N) (TensorProduct.map f g) = trace R M f * trace R N g := by
  classical
  nontriviality M using Subsingleton.elim f 0
  nontriviality N using Subsingleton.elim g 0
  by_cases h : Module.Finite R (M ⊗[R] N)
  · have := Module.Finite.of_tensorProduct_left h
    have := Module.Finite.of_tensorProduct_left (Module.Finite.equiv (TensorProduct.comm R M N))
    let b := Module.Free.chooseBasis R M
    let c := Module.Free.chooseBasis R N
    rw [trace_eq_matrix_trace R (b.tensorProduct c), trace_eq_matrix_trace R b,
      trace_eq_matrix_trace R c]
    simp only [Matrix.trace, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp [toMatrix_apply, mul_comm]
  rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite h, LinearMap.zero_apply]
  by_cases hM : Module.Finite R M
  · have hN : ¬Module.Finite R N := fun _ ↦ h inferInstance
    simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hN]
  · simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hM]

/-- The trace of `f ⊗ g` on a tensor product of finite projective modules is the product of the
traces. -/
theorem projectiveTrace_tensorProduct_map {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommMonoid N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    projectiveTrace R (M ⊗[R] N) (TensorProduct.map f g) =
      projectiveTrace R M f * projectiveTrace R N g := by
  induction f using induction_on_smulRight with
  | add f₁ f₂ h₁ h₂ => rw [TensorProduct.map_add_left, map_add, h₁, h₂, map_add, add_mul]
  | smulRight φ m =>
    induction g using induction_on_smulRight with
    | add g₁ g₂ h₁ h₂ => rw [TensorProduct.map_add_right, map_add, h₁, h₂, map_add, mul_add]
    | smulRight ψ n =>
      have h : TensorProduct.map (φ.smulRight m) (ψ.smulRight n) =
          (TensorProduct.dualDistrib R M N (φ ⊗ₜ ψ)).smulRight (m ⊗ₜ n) := by
        ext x y
        simp [TensorProduct.smul_tmul', smul_smul, mul_comm]
      rw [h, projectiveTrace_smulRight, projectiveTrace_smulRight, projectiveTrace_smulRight,
        TensorProduct.dualDistrib_apply]

end LinearMap
