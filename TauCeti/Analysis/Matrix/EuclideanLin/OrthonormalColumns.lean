/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Orthonormal columns of a matrix

Every column of a matrix with orthonormal columns has norm one.
-/

public section

namespace Matrix

/-- Every column of a matrix with orthonormal columns has Euclidean norm one. -/
theorem norm_toLp_col_eq_one_of_conjTranspose_mul_self
    {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {S : Matrix κ ι 𝕜} (hS : Sᴴ * S = 1) (j : ι) :
    ‖WithLp.toLp 2 (S.col j)‖ = 1 := by
  have h := congrFun (congrFun hS j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    RCLike.star_def, RCLike.conj_mul] at h
  have hr := congrArg (RCLike.re : 𝕜 → ℝ) h
  have hnorm : ‖WithLp.toLp 2 (S.col j)‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, Matrix.col_apply] using hr
  nlinarith [norm_nonneg (WithLp.toLp 2 (S.col j))]

end Matrix
