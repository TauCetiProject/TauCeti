/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulEqZero

/-!
# Logarithms of `ℓ²` operator norms of matrix products

For the `ℓ²` operator norm on matrices over `𝕜 = ℝ` or `ℂ` (scoped `Matrix.Norms.L2Operator`):

* `Matrix.log_l2_opNorm_mul_le`: `log ‖P Q‖ ≤ log ‖P‖ + log ‖Q‖` when `P Q ≠ 0`.
* `Matrix.GeneralLinearGroup.abs_log_l2_opNorm_mul_sub_le`: an invertible `u` changes
  `log ‖Q‖` by at most `max (log ‖u⁻¹‖) (log ‖u‖)`, for `Q ≠ 0`.

These bound how a height `log ‖x Q‖` moves under the left action of `GL_n(𝕜)`.

## Provenance

Adapted from the height estimate `New.abs_log_norm_inv_mul_sub_le` in
[`Lib/Adelic/AutomorphicForms/UnipotentRadical.lean`][ur] of grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC), stated there for complex matrices.

[ur]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
-/

public section

namespace Matrix

variable {n m 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

open scoped Matrix.Norms.L2Operator

/-- `log ‖P Q‖ ≤ log ‖P‖ + log ‖Q‖` for the `ℓ²` operator norm, when `P Q ≠ 0`. -/
theorem log_l2_opNorm_mul_le {l : Type*} [Fintype l] {P : Matrix l n 𝕜} {Q : Matrix n m 𝕜}
    (h : P * Q ≠ 0) :
    Real.log ‖P * Q‖ ≤ Real.log ‖P‖ + Real.log ‖Q‖ := by
  rw [← Real.log_mul (norm_ne_zero_iff.2 (by rintro rfl; simp at h))
    (norm_ne_zero_iff.2 (by rintro rfl; simp at h))]
  exact Real.log_le_log (norm_pos_iff.2 h) (l2_opNorm_mul P Q)

/-- `|log ‖u Q‖ - log ‖Q‖| ≤ max (log ‖u⁻¹‖) (log ‖u‖)` for the `ℓ²` operator norm, for
invertible `u` and `Q ≠ 0`. -/
theorem GeneralLinearGroup.abs_log_l2_opNorm_mul_sub_le (u : GL n 𝕜) {Q : Matrix n m 𝕜}
    (hQ : Q ≠ 0) :
    |Real.log ‖(u : Matrix n n 𝕜) * Q‖ - Real.log ‖Q‖| ≤
      max (Real.log ‖((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)‖) (Real.log ‖(u : Matrix n n 𝕜)‖) := by
  have h₂ := log_l2_opNorm_mul_le (val_mul_ne_zero u⁻¹ (val_mul_ne_zero u hQ))
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at h₂
  exact abs_sub_le_iff.2 ⟨(sub_le_iff_le_add.2 (log_l2_opNorm_mul_le (val_mul_ne_zero u hQ))).trans
    (le_max_right _ _), (sub_le_iff_le_add.2 h₂).trans (le_max_left _ _)⟩

end Matrix
