/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Hadamard's inequality for a cross Gram matrix

The squared determinant of the pairings between two families is bounded by the products of the
squared lengths of their columns. This combines the Gram determinant Cauchy–Schwarz inequality
with Hadamard's bound on the two self-pairing determinants.
-/

public section

open WithLp
open scoped ComplexOrder InnerProductSpace

namespace Matrix

/-- For rectangular matrices `A` and `B` of the same size, the squared norm of `det (Aᴴ * B)`
is at most the product of the squared Euclidean norms of all columns of the two matrices. -/
theorem norm_det_conjTranspose_mul_sq_le_prod {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).det‖ ^ 2 ≤ (∏ i, ‖toLp 2 (A.col i)‖ ^ 2) * (∏ i, ‖toLp 2 (B.col i)‖ ^ 2) := by
  have hself (M : Matrix m n 𝕜) : ‖(Mᴴ * M).det‖ ≤ ∏ i, ‖toLp 2 (M.col i)‖ ^ 2 := by
    let v := fun i ↦ toLp 2 (M.col i)
    have hG : Mᴴ * M = gram 𝕜 v := by
      ext i j
      simp [v, Matrix.mul_apply, gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
    rw [hG, ← ofReal_re_det_gram v, RCLike.norm_of_nonneg (re_det_gram_nonneg v)]
    exact re_det_gram_le_prod_norm_sq v
  classical
  have h := (PosSemidef.one (n := m) (R := 𝕜)).norm_det_conjTranspose_mul_mul_sq_le A B
  simp only [Matrix.mul_one] at h
  exact h.trans (mul_le_mul (hself A) (hself B) (norm_nonneg _) (by positivity))

end Matrix
