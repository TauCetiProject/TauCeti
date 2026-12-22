/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# Traces with values in an ideal

An endomorphism with image in the product of an ideal and its module has trace in that
ideal. In particular, this test can be applied on an invariant submodule, using its own
ideal multiple rather than the intersection with the ambient ideal multiple.

This is the trace test used by `New.Average.largeWeightTrace_mem` in
`New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace LinearMap

open Module

/-- If the image of an endomorphism is in `I • ⊤`, then its trace is in `I`.
On a module without a finite basis the trace is zero. -/
theorem trace_mem_of_range_le_smul_top {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (f : Module.End R M) (I : Ideal R)
    (hf : LinearMap.range f ≤ I • (⊤ : Submodule R M)) : trace R M f ∈ I := by
  classical
  by_cases h : ∃ s : Finset M, Nonempty (Basis s R M)
  · obtain ⟨s, ⟨b⟩⟩ := h
    rw [trace_eq_matrix_trace R b, Matrix.trace]
    refine I.sum_mem fun i _ ↦ ?_
    simpa only [Matrix.diag_apply, toMatrix_apply] using
      (b.mem_smul_top_iff.mp (hf (mem_range_self f (b i)))) i
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis h, LinearMap.zero_apply]
    exact I.zero_mem

end LinearMap
