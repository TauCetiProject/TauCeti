/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# The Frobenius gap for signed transposes

The squared norm of `Fᵀ - ε F`, for a real sign `ε`, measures the gap between the squared
Frobenius norm and the real trace pairing with the entrywise conjugate.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- For a real sign `ε`, the entries of `Fᵀ - ε F` measure the gap between the squared
Hilbert–Schmidt norm of `F` and `ε` times the real part of `tr (F * F.map star)`. -/
theorem sum_norm_sub_mul_sq (F : Matrix n n 𝕜) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∑ i, ∑ j, ‖F j i - (ε : 𝕜) * F i j‖ ^ 2 =
      2 * (∑ i, ∑ j, ‖F i j‖ ^ 2 - ε * RCLike.re (F * F.map star).trace) := by
  have h := norm_sub_sq (𝕜 := 𝕜) Fᵀ ((ε : 𝕜) • F)
  -- `‖Fᵀ - ε F‖² = ‖Fᵀ‖² - 2 ε re ⟪Fᵀ, F⟫ + ε² ‖F‖²`, with `⟪Fᵀ, F⟫ = tr (F * F.map star)`.
  rw [inner_smul_right, frobenius_inner_eq_trace_conjTranspose_mul,
    transpose_conjTranspose, trace_mul_comm, frobenius_norm_transpose, norm_smul,
    mul_pow, RCLike.norm_ofReal, sq_abs, hε, one_mul, RCLike.re_ofReal_mul,
    frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq] at h
  simpa only [Matrix.sub_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul] using h.trans
    (by ring)

end Matrix
