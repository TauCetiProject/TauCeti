/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Traces of endomorphisms of Euclidean space

The trace of a linear endomorphism `A` of `EuclideanSpace 𝕜 ι` is the sum of the coefficients
`A (EuclideanSpace.single i 1) i`. For the coordinate space `ι → 𝕜` the corresponding statement
is `LinearMap.trace_eq_sum_apply_single`, in `TauCeti.LinearAlgebra.Matrix.Trace.LinearMap`. The
divergence of a vector field on `ℝⁿ` is this sum for its derivative, so this identifies the
divergence with a trace, and makes its invariance under conjugation a consequence of
`LinearMap.trace_conj'`.

## Main results

* `LinearMap.trace_eq_sum_apply_euclideanSpace_single`: the trace of an endomorphism of Euclidean
  space in terms of the coordinate vectors.
-/

public section

namespace LinearMap

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The trace of an endomorphism `A` of `EuclideanSpace 𝕜 ι` is the sum over all coordinate
vectors `EuclideanSpace.single i 1` of the coordinate `i` of their image. -/
theorem trace_eq_sum_apply_euclideanSpace_single (A : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) :
    trace 𝕜 (EuclideanSpace 𝕜 ι) A = ∑ i, A (EuclideanSpace.single i 1) i := by
  simp [A.trace_eq_sum_inner (EuclideanSpace.basisFun ι 𝕜), EuclideanSpace.inner_single_left]

end LinearMap
