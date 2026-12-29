/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Increment comparison for products of Gram matrices

The entrywise product of two real Gram matrices has increments bounded by those of the sum of
the Gram matrices of the two vector families, each weighted by the norms of the other family.
This is the deterministic covariance comparison in Chevet's inequality (Halko, Martinsson and
Tropp, SIAM Review 53 (2011), Proposition 10.1).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Matrix

/-- Write `K = gram ℝ u ⊙ gram ℝ v`. The increment `K i i + K j j - 2 * K i j` is bounded by
the corresponding increment of the sum of the Gram matrices of `‖v i‖ • u i` and `‖u i‖ • v i`. -/
theorem gram_hadamard_gram_increment_le_weighted {ι E F : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : ι → E) (v : ι → F) (i j : ι) :
    let K := gram ℝ u ⊙ gram ℝ v
    let L := gram ℝ (fun p ↦ ‖v p‖ • u p) + gram ℝ (fun p ↦ ‖u p‖ • v p)
    K i i + K j j - 2 * K i j ≤ L i i + L j j - 2 * L i j := by
  dsimp only
  simp only [hadamard_apply, Matrix.add_apply, gram_apply, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (norm_nonneg _)]
  have hu := sub_nonneg.mpr (real_inner_le_norm (u i) (u j))
  have hv := sub_nonneg.mpr (real_inner_le_norm (v i) (v j))
  -- The difference is a squared difference of norm products plus twice the product of the gaps.
  nlinarith only [sq_nonneg (‖u i‖ * ‖v i‖ - ‖u j‖ * ‖v j‖), mul_nonneg hu hv]

end Matrix
