/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The normalized matrix trace

The trace divided by the matrix dimension defines a continuous linear functional on square
matrices with the Euclidean operator norm.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The trace divided by the dimension, as a continuous linear map. In dimension zero
this map is zero. -/
noncomputable def normalizedTraceCLM : Matrix n n 𝕜 →L[𝕜] 𝕜 :=
  (Fintype.card n : 𝕜)⁻¹ • (traceLinearMap n 𝕜 𝕜).toContinuousLinearMap

/-- Applying the normalized trace map divides the trace by the dimension. -/
@[simp low]
theorem normalizedTraceCLM_apply (M : Matrix n n 𝕜) :
    normalizedTraceCLM M = (Fintype.card n : 𝕜)⁻¹ * M.trace := (rfl)

/-- The absolute normalized trace is bounded by the Euclidean operator norm. -/
theorem norm_normalizedTraceCLM_apply_le [DecidableEq n] (M : Matrix n n 𝕜) :
    ‖normalizedTraceCLM M‖ ≤ ‖M‖ := by
  rw [normalizedTraceCLM_apply]
  exact norm_normalized_trace_le_l2_opNorm M

/-- The normalized trace functional has operator norm at most one, including in dimension zero. -/
theorem norm_normalizedTraceCLM_le [DecidableEq n] :
    ‖(normalizedTraceCLM : Matrix n n 𝕜 →L[𝕜] 𝕜)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
    simpa only [one_mul] using norm_normalizedTraceCLM_apply_le M

/-- The normalized trace of the identity in positive dimension is one. -/
@[simp]
theorem normalizedTraceCLM_one [DecidableEq n] [Nonempty n] :
    normalizedTraceCLM (1 : Matrix n n 𝕜) = 1 := by
  have h : (Fintype.card n : 𝕜) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [normalizedTraceCLM_apply, trace_one, inv_mul_cancel₀ h]

end Matrix
