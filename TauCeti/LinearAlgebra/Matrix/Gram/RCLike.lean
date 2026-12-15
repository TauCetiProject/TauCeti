/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gram determinants over `ℝ` or `ℂ`

Over `𝕜 = ℝ` or `ℂ`, the Gram determinant `det (Mᴴ * M)` of a square matrix `M` is the real number
`‖det M‖ ^ 2`.
-/

public section

namespace Matrix

/-- Over `ℝ` or `ℂ`, the Gram determinant `det (Mᴴ * M)` of a square matrix is the squared norm of
its determinant. -/
theorem det_conjTranspose_mul_self {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) : (Mᴴ * M).det = ((‖M.det‖ ^ 2 : ℝ) : 𝕜) := by
  rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

end Matrix
