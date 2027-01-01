/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.Order.SupNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The size of a matrix whose congruence transform is known

Let `V` be a square matrix over `ℝ` or `ℂ` that is bounded below by `s` in the Loewner order, that
is, `V - s • 1` is positive semidefinite. A matrix `A` that transforms `V` into `A * V * Aᴴ` then
has an `ℓ²` operator norm controlled by that of the transform:
`s ‖A‖² ≤ ‖A * V * Aᴴ‖` (`Matrix.mul_l2_opNorm_sq_le_l2_opNorm_mul_mul_conjTranspose`). In
particular a matrix that normalises `V` to the identity has operator norm at most `s ^ (-1/2)`
when `s > 0`.
-/

public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- If `V - s • 1` is positive semidefinite, then `s ‖A‖² ≤ ‖A * V * Aᴴ‖` for the `ℓ²` operator
norms, for every matrix `A` with as many columns as `V`. -/
theorem mul_l2_opNorm_sq_le_l2_opNorm_mul_mul_conjTranspose {V : Matrix n n 𝕜} {s : ℝ}
    (hV : (V - s • (1 : Matrix n n 𝕜)).PosSemidef) (A : Matrix m n 𝕜) :
    s * ‖A‖ ^ 2 ≤ ‖A * V * Aᴴ‖ := by
  rcases le_or_gt s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _)).trans (norm_nonneg _)
  rw [← le_div_iff₀' hs, ← l2_opNorm_conjTranspose, l2_opNorm_sq_le_iff (by positivity)]
  intro a
  rw [div_mul_eq_mul_div, le_div_iff₀' hs]
  have hle : (s : 𝕜) • (1 : Matrix n n 𝕜) ≤ V := by
    rwa [Matrix.le_iff, ← RCLike.real_smul_eq_coe_smul]
  have h := mul_sum_norm_sq_le_re_star_dotProduct_mulVec hle (Aᴴ *ᵥ a)
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, conjTranspose_conjTranspose] at h
  refine h.trans ((RCLike.re_le_norm _).trans
    ((norm_star_dotProduct_mulVec_le_l2_opNorm _ a a).trans_eq ?_))
  rw [mul_right_comm, ← sq]
  -- The coordinates of `WithLp.toLp 2 a` reduce to `a i` by `PiLp.toLp_apply`.
  rw [mul_comm, EuclideanSpace.norm_sq_eq]

end Matrix
