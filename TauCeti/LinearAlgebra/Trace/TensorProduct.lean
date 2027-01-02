/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.RingTheory.TensorProduct.Finite

/-!
# The trace of a tensor product of endomorphisms

`LinearMap.trace_tensorProduct_map` extends `LinearMap.trace_tensorProduct'` to free modules
of arbitrary rank over a commutative semiring. For nonzero factors, finiteness of the tensor
product implies finiteness of both factors, so in infinite rank both sides vanish.

`LinearMap.trace_tensorProduct_map_comp_comm` computes the trace of an endomorphism of `M ⊗ N` that
exchanges the two factors, `m ⊗ n ↦ f n ⊗ g m`, as the trace of `f ∘ g` on `M`. Both modules are
free, `M` may have arbitrary rank, and `N` has to be finite if `M` is.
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

/-- The trace of the endomorphism `m ⊗ n ↦ f n ⊗ g m` of a tensor product, which exchanges the
factors along `f : N → M` and `g : M → N`, is the trace of `f ∘ g`. Here `M` and `N` are free, and
`N` is finite if `M` is. If `M` has infinite rank, both sides vanish. -/
theorem trace_tensorProduct_map_comp_comm {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module.Free R M]
    [AddCommMonoid N] [Module R N] [Module.Free R N]
    (hN : Module.Finite R M → Module.Finite R N) (f : N →ₗ[R] M) (g : M →ₗ[R] N) :
    trace R (M ⊗[R] N) (TensorProduct.map f g ∘ₗ (TensorProduct.comm R M N).toLinearMap) =
      trace R M (f ∘ₗ g) := by
  classical
  nontriviality N using Subsingleton.elim g 0
  by_cases hM : Module.Finite R M
  swap
  · have h : ¬Module.Finite R (M ⊗[R] N) := fun _ ↦ hM (.of_tensorProduct_left (N := N) ‹_›)
    simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hM,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite h]
  have := hN hM
  let b := Module.Free.chooseBasis R M
  let c := Module.Free.chooseBasis R N
  rw [trace_eq_matrix_trace R (b.tensorProduct c), trace_eq_matrix_trace R b,
    toMatrix_comp b c b]
  simp [Matrix.trace, Fintype.sum_prod_type, Matrix.mul_apply, toMatrix_apply, mul_comm]

end LinearMap
