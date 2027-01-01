/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace

/-!
# Trace pairings with nuclear series

This is the series form of `ContinuousLinearMap.trace_comp_sum_rankOne`.
The first expansion in `ContinuousLinearMap.trace_comp_comm` gives this calculation.
Here we retain the summation statement and require completeness only on the space
carrying the trace.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : F →L[𝕜] E}

/-- A nuclear expansion of `T` gives a series for its trace pairing with `A`. -/
theorem hasSum_inner_apply_trace_comp_of_hasSum_rankOne {ι : Type*} {u : ι → F} {v : ι → E}
    (hs : Summable fun i ↦ ‖u i‖ * ‖v i‖) (ht : HasSum (fun i ↦ rankOne 𝕜 (v i) (u i)) T)
    (A : E →L[𝕜] F) : HasSum (fun i ↦ ⟪u i, A (v i)⟫_𝕜) (A ∘L T).trace := by
  have hs' : Summable (fun i ↦ ‖u i‖ * ‖A (v i)‖) :=
    (hs.mul_right ‖A‖).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
      rw [mul_assoc, mul_comm ‖v i‖]
      exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
  have hAT : HasSum (fun i ↦ rankOne 𝕜 (A (v i)) (u i)) (A ∘L T) := by
    simpa [comp_rankOne] using ht.mapL (compL 𝕜 F E F A)
  rw [trace_eq_tsum_of_hasSum_rankOne hs' hAT]
  exact (hs'.of_norm_bounded fun i ↦ norm_inner_le_norm _ _).hasSum

end ContinuousLinearMap
