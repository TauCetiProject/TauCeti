/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.SingularValues.Least

/-!
# The determinant and the `ℓ²` operator norm

The determinant of a square matrix over `𝕜` has norm at most the `|n|`-th power of its `ℓ²`
operator norm: by Hadamard's inequality it is at most the product of the Euclidean norms of the
rows, and each row has Euclidean norm at most the operator norm. In positive dimension, one
operator-norm factor can be replaced by the least singular value.

## Main results

* `Matrix.norm_det_le_l2_opNorm_pow`: `‖det A‖ ≤ ‖A‖ ^ |n|` for the scoped `ℓ²` operator norm.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- The determinant of a square matrix has norm at most the `|n|`-th power of its `ℓ²` operator
norm. -/
theorem norm_det_le_l2_opNorm_pow (A : Matrix n n 𝕜) : ‖A.det‖ ≤ ‖A‖ ^ Fintype.card n := by
  refine (norm_det_le_prod_norm_toLp A).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (norm_nonneg _)]
  exact sum_norm_sq_le_l2_opNorm_sq A i

/-- In positive dimension, the norm of the determinant is at most the least singular value
times the `(n - 1)`-st power of the Euclidean operator norm. This is the matrix form of
`LinearMap.normDet_le_norm_pow_mul_minimalStretch`. -/
theorem norm_det_le_l2_opNorm_pow_mul_singularValues
    (A : Matrix n n 𝕜) (hn : 0 < Fintype.card n) :
    ‖A.det‖ ≤ ‖A‖ ^ (Fintype.card n - 1) *
      (A.toEuclideanLin).singularValues (Fintype.card n - 1) := by
  have h := A.toEuclideanLin.normDet_le_norm_pow_mul_minimalStretch
    (by simpa only [finrank_euclideanSpace] using hn)
  have hCLM : (A.toEuclideanLin).toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := 𝕜) A :=
    ContinuousLinearMap.coe_injective (by
      rw [LinearMap.coe_toContinuousLinearMap, coe_toEuclideanCLM_eq_toEuclideanLin])
  rw [← LinearMap.det_toLpLin 2 A, ← LinearMap.normDet_eq_norm_det]
  simpa only [hCLM, l2_opNorm_toEuclideanCLM, LinearMap.minimalStretch_def,
    finrank_euclideanSpace] using h

/-- A lower bound on the determinant norm divided by an upper bound on the
`(n - 1)`-st power of the Euclidean operator norm bounds the least singular value from below.
When the upper bound is zero, the quotient is zero. -/
theorem div_le_singularValues_card_sub_one_of_le_norm_det (A : Matrix n n 𝕜)
    (hn : 0 < Fintype.card n) {d R : ℝ} (hdet : d ≤ ‖A.det‖)
    (hnorm : ‖A‖ ^ (Fintype.card n - 1) ≤ R) :
    d / R ≤ (A.toEuclideanLin).singularValues (Fintype.card n - 1) := by
  have hs := LinearMap.singularValues_nonneg A.toEuclideanLin (Fintype.card n - 1)
  rcases ((pow_nonneg (norm_nonneg A) _).trans hnorm).eq_or_lt with hR | hR
  · rwa [← hR, div_zero]
  · rw [div_le_iff₀ hR, mul_comm]
    exact hdet.trans ((A.norm_det_le_l2_opNorm_pow_mul_singularValues hn).trans
      (mul_le_mul_of_nonneg_right hnorm hs))

end Matrix
