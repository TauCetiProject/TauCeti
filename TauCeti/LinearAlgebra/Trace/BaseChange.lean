/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The trace of a scalar extension

Mathlib's `LinearMap.trace_baseChange` computes the trace of the scalar extension of an endomorphism
of a finite free module over a commutative ring. This file extends it to commutative semirings and
to free modules of arbitrary rank. In infinite rank both traces are zero.

## Main results

* `LinearMap.trace_tensorProduct_eq_zero_of_not_finite`: the trace vanishes on a scalar extension of
  a free module of infinite rank.
* `LinearMap.trace_baseChange_of_free`: the trace of `f.baseChange A` is the image of the trace of
  `f`.
-/

public section

open TensorProduct

namespace LinearMap

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Free R M]
  (A : Type*) [CommSemiring A] [Algebra R A]

/-- The trace vanishes on a scalar extension of a free module of infinite rank. -/
theorem trace_tensorProduct_eq_zero_of_not_finite (h : ¬ Module.Finite R M) :
    trace A (A ⊗[R] M) = 0 := by
  nontriviality A
  refine TauCeti.LinearMap.trace_eq_zero_of_not_finite fun _ ↦ h ?_
  have := Module.Finite.finite_basis ((Module.Free.chooseBasis R M).baseChange A)
  exact .of_basis (Module.Free.chooseBasis R M)

/-- The trace of the scalar extension of an endomorphism of a free module is the image of its trace.
This extends Mathlib's `LinearMap.trace_baseChange` to commutative semirings and arbitrary rank. -/
theorem trace_baseChange_of_free (f : M →ₗ[R] M) :
    trace A (A ⊗[R] M) (f.baseChange A) = algebraMap R A (trace R M f) := by
  classical
  by_cases hfin : Module.Finite R M
  · let b := Module.Free.chooseBasis R M
    rw [trace_eq_matrix_trace R b, trace_eq_matrix_trace A (b.baseChange A), AddMonoidHom.map_trace]
    congr 1
    ext i j
    simp [toMatrix_apply, Algebra.algebraMap_eq_smul_one]
  · simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin,
      trace_tensorProduct_eq_zero_of_not_finite A hfin]

end LinearMap
