/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.RCLike.Basic

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The logarithm series of matrices near the identity

For a square matrix `M` over an `RCLike` field with small Frobenius norm, this file relates the
logarithm series `NormedSpace.log (1 + M)` to the trace and the determinant.

The Frobenius norm is submultiplicative, so under `open scoped Matrix.Norms.Frobenius` the matrices
form a normed ring, and its topology is definitionally the entrywise topology
(`Matrix.frobeniusTopologicalSpace_eq`). Hence `NormedSpace.log` and `NormedSpace.exp` computed
with the Frobenius structure are definitionally those of the entrywise topology, and the general
Banach-algebra estimates for the logarithm series apply directly.

## Main results

* `TauCeti.norm_trace_log_one_add_sub_le`: `‖tr (log (1 + M)) - (tr M - tr (M^2) / 2)‖ ≤ 2 ‖M‖ ^ 3`
  for `‖M‖ ≤ 1 / 2`.
* `Matrix.norm_trace_mul_log_one_add_sub_self_le`: `‖tr (D * (log (1 + M) - M))‖ ≤ ‖D‖ * ‖M‖²`
  for `‖M‖ ≤ 1 / 2`.
* `TauCeti.det_one_add_eq_exp_trace_log`: `det (1 + M) = exp (tr (log (1 + M)))` for `‖M‖ < 1`.

## Provenance

Adapted from `New.DiscreteSeries.norm_trace_logOneAdd_sub_le` and the determinant step of
`IsExpansion.exists_det_one_add_mul_eq_exp` in
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(commit `72fead1`, `src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean`, Apache 2.0, Copyright
2026 Anthropic, PBC), generalized from complex to `RCLike` scalars.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For a matrix `M` of Frobenius norm at most `1 / 2`, the trace of `NormedSpace.log (1 + M)`
is `tr M - tr (M ^ 2) / 2` up to an error of at most `2 * ‖M‖ ^ 3`. -/
theorem norm_trace_log_one_add_sub_le {M : Matrix n n 𝕜} (hM : ‖M‖ ≤ 2⁻¹) :
    ‖(NormedSpace.log (1 + M)).trace - (M.trace - (M * M).trace / 2)‖ ≤ 2 * ‖M‖ ^ 3 := by
  obtain ⟨R, h_log, hR⟩ := NormedSpace.exists_log_one_add_eq_add_mul (𝕂 := 𝕜) hM
  -- `h_log` uses the Frobenius topology, which is definitionally the entrywise one.
  replace h_log : NormedSpace.log (1 + M) = M - (2⁻¹ : 𝕜) • (M * M) + M * R := h_log
  calc ‖(NormedSpace.log (1 + M)).trace - (M.trace - (M * M).trace / 2)‖
      = ‖(M * R).trace‖ := by
        rw [h_log, trace_add, trace_sub, trace_smul, smul_eq_mul]
        congr 1; ring
    _ ≤ ‖M‖ * (2 * ‖M‖ ^ 2) := (norm_trace_mul_le_frobenius_norm_mul M R).trans
        (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    _ = 2 * ‖M‖ ^ 3 := by ring

/-- If `‖M‖ ≤ 1 / 2`, the scalar norm of `tr (D * (log (1 + M) - M))` is at most `‖D‖ * ‖M‖²`,
where the norms of `D` and `M` are Frobenius norms. -/
theorem _root_.Matrix.norm_trace_mul_log_one_add_sub_self_le (D : Matrix n n 𝕜)
    {M : Matrix n n 𝕜} (hM : ‖M‖ ≤ 2⁻¹) :
    ‖(D * (NormedSpace.log (1 + M) - M)).trace‖ ≤ ‖D‖ * ‖M‖ ^ 2 := by
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := .restrictScalars ℚ 𝕜 _
  -- The Frobenius topology used in the normed algebra estimate is definitionally entrywise.
  have hlog : ‖NormedSpace.log (1 + M) - M‖ ≤ ‖M‖ ^ 2 * (1 - ‖M‖)⁻¹ / 2 :=
    NormedSpace.norm_log_one_add_sub_self_le (by linarith)
  have hinv : (1 - ‖M‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  have hnorm : ‖NormedSpace.log (1 + M) - M‖ ≤ ‖M‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖M‖)]
  exact (norm_trace_mul_le_frobenius_norm _ _).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg D))

/-- For a square matrix `M` with Frobenius norm `‖M‖ < 1`,
`det (1 + M) = exp (tr (log (1 + M)))`. -/
theorem det_one_add_eq_exp_trace_log {M : Matrix n n 𝕜} (hM : ‖M‖ < 1) :
    (1 + M).det = NormedSpace.exp (NormedSpace.log (1 + M)).trace := by
  have hsub : ‖(1 + M) - 1‖ < 1 := by simpa only [add_sub_cancel_left] using hM
  rw [← det_exp]
  -- `exp_log_of_norm_sub_one_lt_one` uses the Frobenius topology, which is definitionally the
  -- entrywise one.
  exact congrArg det (NormedSpace.exp_log_of_norm_sub_one_lt_one hsub).symm

end TauCeti
