/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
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

open scoped Matrix.Norms.L2Operator ComplexOrder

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
  set b : n → 𝕜 := Aᴴ *ᵥ a
  have hb : star b ⬝ᵥ (V *ᵥ b) = star a ⬝ᵥ ((A * V * Aᴴ) *ᵥ a) := by
    simp only [b, star_mulVec, conjTranspose_conjTranspose, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_vecMul]
  have h := (RCLike.le_iff_re_im.1 (hV.dotProduct_mulVec_nonneg b)).1
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, map_sub, map_zero,
    RCLike.smul_re, hb, sub_nonneg,
    EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 b),
    RCLike.ofReal_re] at h
  rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 a), ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 b)]
  refine h.trans ((RCLike.re_le_norm _).trans
    ((norm_star_dotProduct_mulVec_le_l2_opNorm _ a a).trans_eq ?_))
  ring

end Matrix
