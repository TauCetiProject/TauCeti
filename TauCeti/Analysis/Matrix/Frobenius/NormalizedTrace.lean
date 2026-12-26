/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Trace.Normalized
import TauCeti.Analysis.Matrix.Frobenius

/-!
# The Frobenius norm of the trace-zero part of a matrix

Subtracting its normalized trace, times the identity, from a square matrix is the orthogonal
projection onto the matrices with trace zero for the Frobenius inner product. This file computes the
Frobenius norm of the result.

## Main results

* `Matrix.frobenius_norm_sq_sub_normalizedTraceCLM_smul_one`: the squared norm decreases by
  `‖tr M‖² / n`.
* `Matrix.frobenius_norm_sub_normalizedTraceCLM_smul_one_le`: the norm does not increase.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Subtracting its normalized trace, times the identity, from an `n × n` matrix `M` decreases the
squared Frobenius norm by `‖tr M‖² / n`. -/
theorem frobenius_norm_sq_sub_normalizedTraceCLM_smul_one (M : Matrix n n 𝕜) :
    ‖M - normalizedTraceCLM M • 1‖ ^ 2 = ‖M‖ ^ 2 - ‖M.trace‖ ^ 2 / Fintype.card n := by
  have h1 : ‖(1 : Matrix n n 𝕜)‖ ^ 2 = Fintype.card n :=
    frobenius_norm_sq_of_mem_unitaryGroup _ (one_mem _)
  have h2 : inner 𝕜 M (normalizedTraceCLM M • (1 : Matrix n n 𝕜)) =
      ((‖M.trace‖ ^ 2 / Fintype.card n : ℝ) : 𝕜) := by
    rw [inner_smul_right, frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_one,
      trace_conjTranspose, ← starRingEnd_apply, normalizedTraceCLM_apply, mul_assoc,
      RCLike.mul_conj, inv_mul_eq_div, RCLike.ofReal_div, RCLike.ofReal_pow, RCLike.ofReal_natCast]
  rw [norm_sub_sq (𝕜 := 𝕜), h2, RCLike.ofReal_re, norm_smul, mul_pow, h1, normalizedTraceCLM_apply,
    norm_mul, norm_inv, RCLike.norm_natCast]
  rcases eq_or_ne (Fintype.card n : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

/-- Subtracting its normalized trace, times the identity, from a matrix does not increase the
Frobenius norm. -/
theorem frobenius_norm_sub_normalizedTraceCLM_smul_one_le (M : Matrix n n 𝕜) :
    ‖M - normalizedTraceCLM M • 1‖ ≤ ‖M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg M)
  rw [frobenius_norm_sq_sub_normalizedTraceCLM_smul_one]
  exact sub_le_self _ (by positivity)

end Matrix
