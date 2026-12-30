/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Projective
import TauCeti.RingTheory.TensorProduct.Finite

/-!
# The trace of a scalar extension

Mathlib's `LinearMap.trace_baseChange` computes the trace of the scalar extension of an endomorphism
of a finite free module over a commutative ring. This file extends it to commutative semirings and
to free modules of arbitrary rank. In infinite rank both traces are zero.

## Main results

* `TauCeti.LinearMap.trace_tensorProduct_eq_zero_of_not_finite`: the trace vanishes on a scalar
  extension of a free module of infinite rank.
* `LinearMap.trace_baseChange_of_free`: the trace of `f.baseChange A` is the image of the trace of
  `f`.
-/

public section

open TensorProduct

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Free R M]
  (A : Type*) [CommSemiring A] [Algebra R A]

namespace TauCeti.LinearMap

/-- The trace vanishes on a scalar extension of a free module of infinite rank. -/
theorem trace_tensorProduct_eq_zero_of_not_finite (h : ¬ Module.Finite R M) :
    _root_.LinearMap.trace A (A ⊗[R] M) = 0 := by
  nontriviality A
  exact trace_eq_zero_of_not_finite fun hfin ↦ h (.of_baseChange hfin)

end TauCeti.LinearMap

namespace LinearMap

/-- The trace of the scalar extension of an endomorphism of a free module is the image of its trace.
This extends Mathlib's `LinearMap.trace_baseChange` to commutative semirings and arbitrary rank. -/
@[simp]
theorem trace_baseChange_of_free (f : M →ₗ[R] M) :
    trace A (A ⊗[R] M) (f.baseChange A) = algebraMap R A (trace R M f) := by
  by_cases hfin : Module.Finite R M
  · simpa only [projectiveTrace_eq_trace] using projectiveTrace_baseChange A f
  · simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin,
      TauCeti.LinearMap.trace_tensorProduct_eq_zero_of_not_finite A hfin]

end LinearMap
