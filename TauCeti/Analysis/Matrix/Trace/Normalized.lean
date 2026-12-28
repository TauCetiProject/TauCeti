/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The normalized matrix trace

The trace divided by the matrix dimension defines a continuous linear functional on square
matrices with the Euclidean operator norm. Subtracting the normalized trace, times the identity,
from a matrix makes its trace zero and at most doubles its norm. The trace of the product of two
matrices centred in this way is the trace of their product minus `tr M tr N / n`.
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

/-- Subtracting its normalized trace, times the identity, from a matrix makes its trace zero. -/
theorem trace_sub_normalizedTraceCLM_smul_one [DecidableEq n] (M : Matrix n n 𝕜) :
    (M - normalizedTraceCLM M • 1).trace = 0 := by
  cases isEmpty_or_nonempty n
  · exact trace_eq_zero_of_isEmpty _
  · simp only [trace_sub, trace_smul, trace_one, normalizedTraceCLM_apply, smul_eq_mul, sub_eq_zero]
    field_simp

/-- If two `n × n` matrices `M` and `N` are centred by subtracting their normalized traces, times
the identity, then the trace of the product is `tr (M N) - tr M tr N / n`. -/
theorem trace_sub_normalizedTraceCLM_smul_one_mul_sub [DecidableEq n] (M N : Matrix n n 𝕜) :
    ((M - normalizedTraceCLM M • 1) * (N - normalizedTraceCLM N • 1)).trace =
      (M * N).trace - M.trace * N.trace / Fintype.card n := by
  rw [Matrix.sub_mul, trace_sub, smul_one_mul, trace_smul, trace_sub_normalizedTraceCLM_smul_one,
    smul_zero, sub_zero, Matrix.mul_sub, trace_sub, mul_smul_one, trace_smul,
    normalizedTraceCLM_apply, smul_eq_mul]
  ring

/-- Subtracting its normalized trace, times the identity, from a matrix at most doubles its
Euclidean operator norm. -/
theorem norm_sub_normalizedTraceCLM_smul_one_le [DecidableEq n] (M : Matrix n n 𝕜) :
    ‖M - normalizedTraceCLM M • 1‖ ≤ 2 * ‖M‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, two_mul]
  gcongr
  exact (mul_le_of_le_one_right (norm_nonneg _) CStarRing.norm_one_le).trans
    (norm_normalizedTraceCLM_apply_le M)

end Matrix
