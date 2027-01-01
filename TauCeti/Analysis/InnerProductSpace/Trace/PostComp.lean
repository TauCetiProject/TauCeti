/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The metric trace of a composition

The metric trace `TauCeti.traceL` of a continuous bilinear map on a finite-dimensional real inner
product space `E` commutes with a continuous linear map of the values. For the bilinear map
`(v, w) ↦ ⟪G v, w⟫` of an operator `G : E →L[ℝ] E` it is the trace of `G`.

## Main declarations

* `ContinuousLinearMap.traceL_compL_comp`: the trace of `(v, w) ↦ L (H v w)` is `L (traceL H)`.
* `ContinuousLinearMap.traceL_innerSL_comp`: the trace of `(v, w) ↦ ⟪G v, w⟫` is
  `LinearMap.trace ℝ E G`.
-/

public section

open TauCeti

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The metric trace commutes with a continuous linear map `L` applied to the values of the
bilinear map. -/
@[simp]
theorem traceL_compL_comp {F G : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (H : E →L[ℝ] E →L[ℝ] F) :
    traceL ((compL ℝ E F G L).comp H) = L (traceL H) := by
  simp [traceL_apply]

/-- The metric trace of the bilinear map `(v, w) ↦ ⟪G v, w⟫` is the trace of the operator `G`. -/
@[simp]
theorem traceL_innerSL_comp (G : E →L[ℝ] E) :
    traceL ((innerSL ℝ).comp G) = LinearMap.trace ℝ E G := by
  simp [traceL_apply, real_inner_comm, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]

end ContinuousLinearMap
