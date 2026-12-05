/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.Analysis.Matrix.EuclideanLin.Projection
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# The deterministic range-finder bound

The randomized range finder approximates a matrix `A` by `P A`, where `P = Matrix.rangeProj Y`
is the orthogonal projector onto the range of the sample matrix `Y = A Ω` for a test matrix `Ω`.
Its error is controlled by the truncated singular value expansion `A_k = Matrix.truncSVD A k`:
for any `R` with `A_k Ω R = A_k`, and singular values indexed from zero,

* `‖A - P A‖² ≤ ‖A - A_k‖² + ‖(A - A_k) Ω R‖²` in the spectral norm
  (`Matrix.rangeFinder_error_le`), and so `‖A - P A‖ ≤ σ_k + ‖(A - A_k) Ω R‖`
  (`Matrix.rangeFinder_error_le_add`);
* `‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) Ω R‖_F²` in the Frobenius norm
  (`Matrix.rangeFinder_error_le_frobenius`).

When the first `k` right singular coordinates `Ω₁ = V₁ᴴ Ω` of `Ω` have full row rank,
`R = Ω₁† V₁ᴴ` is admissible and `(A - A_k) Ω R` has the norm of `Σ₂ Ω₂ Ω₁†`, which gives the
bound of Halko, Martinsson and Tropp.

The proof compares `P A` with `A Ω R Q`, where `Q` is the orthogonal projection onto the span of
the first `k` right singular vectors. Since `P` projects onto the range of `A Ω`, applying
`A - P A` to any vector gives a result no longer than applying `A - A Ω R Q` to that vector.
By the hypothesis on `R`,
`A - A Ω R Q = (A - A_k)(1 - Q) - (A - A_k) Ω R Q`, a sum of two matrices whose row spaces are
orthogonal; this gives the Pythagorean bounds in both norms, and `‖X Q‖ ≤ ‖X‖`.

## References

* N. Halko, P.-G. Martinsson, J. A. Tropp, *Finding structure with randomness*, SIAM Review 53
  (2011), Theorem 9.1, p. 260.
* P.-G. Martinsson, J. A. Tropp, *Randomized numerical linear algebra: foundations and
  algorithms*, Acta Numerica 29 (2020), Theorem 11.4, p. 472.

The statement in this form follows B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), `NASC/LowRankApproximation/Matrices.lean`
(`rangeFinder_error_le`), where it is proved for square real matrices in block coordinates; the
proofs here use `Matrix.truncSVD`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq l]

/-- Under `A_k Ω R = A_k`, the range-finder residual applied to any vector `x` is no longer than
`(A - A_k)(x - Q x) - (A - A_k) Ω R Q x`, for `Q` the orthogonal projection onto the span of the
first `k` right singular vectors. -/
private theorem norm_toEuclideanLin_sub_rangeProj_mul_apply_le_of_truncSVD (A : Matrix m n 𝕜)
    (k : ℕ) (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k)
    (x : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin (A - rangeProj (A * Ω) * A) x‖ ≤
      ‖toEuclideanLin (A - truncSVD A k)
          (x - ((toEuclideanLin A).rightSingularBasis.spanIndices
            {i | (i : ℕ) < k}).starProjection x) -
        toEuclideanLin ((A - truncSVD A k) * Ω * R)
          (((toEuclideanLin A).rightSingularBasis.spanIndices
            {i | (i : ℕ) < k}).starProjection x)‖ := by
  set Q := ((toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < k}).starProjection
  have hbest : ‖toEuclideanLin (A - rangeProj (A * Ω) * A) x‖ ≤
      ‖toEuclideanLin A x - toEuclideanLin (A * Ω) (toEuclideanLin R (Q x))‖ := by
    simp only [map_sub, toLpLin_mul_same, toEuclideanLin_rangeProj, LinearMap.sub_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (LinearMap.mem_range_self _ _)
  refine hbest.trans (le_of_eq (congrArg norm ?_))
  have hQ : Q (Q x) = Q x :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
  have hk (y : EuclideanSpace 𝕜 n) : toEuclideanLin (truncSVD A k) y = toEuclideanLin A (Q y) := by
    simp only [toEuclideanLin_truncSVD, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Q]
  have hsplit : A * Ω * R = truncSVD A k * Ω * R + (A - truncSVD A k) * Ω * R := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, add_sub_cancel]
  have hmul : toEuclideanLin (A * Ω) (toEuclideanLin R (Q x)) =
      toEuclideanLin (A * Ω * R) (Q x) := by
    simp only [toLpLin_mul_same, LinearMap.comp_apply]
  rw [hmul, hsplit, hR]
  simp [hk, hQ, sub_sub]

section L2

open scoped Matrix.Norms.L2Operator

/-- **The deterministic range-finder bound** in the spectral norm: if `A_k Ω R = A_k` for
`A_k = truncSVD A k`, then `‖A - P A‖² ≤ ‖A - A_k‖² + ‖(A - A_k) Ω R‖²`, where `P` is the
orthogonal projector onto the range of `A Ω`. -/
theorem rangeFinder_error_le (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜)
    (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤
      ‖A - truncSVD A k‖ ^ 2 + ‖(A - truncSVD A k) * Ω * R‖ ^ 2 := by
  set K := (toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < k}
  set E := A - truncSVD A k
  set F := (A - truncSVD A k) * Ω * R
  have hc : 0 ≤ ‖E‖ ^ 2 + ‖F‖ ^ 2 := by positivity
  suffices h : ‖A - rangeProj (A * Ω) * A‖ ≤ √(‖E‖ ^ 2 + ‖F‖ ^ 2) by
    simpa [Real.sq_sqrt hc] using pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [l2_opNorm_def, LinearEquiv.trans_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hx : ‖x‖ ^ 2 = ‖x - K.starProjection x‖ ^ 2 + ‖K.starProjection x‖ ^ 2 := by
    simpa only [Submodule.starProjection_orthogonal_val, add_comm] using
      K.norm_sq_eq_add_norm_sq_starProjection x
  simp only [LinearMap.coe_toContinuousLinearMap']
  have h₁ := l2_opNorm_mulVec E (x - K.starProjection x)
  have h₂ := l2_opNorm_mulVec F (K.starProjection x)
  have h₃ := norm_sub_le (toEuclideanLin E (x - K.starProjection x))
    (toEuclideanLin F (K.starProjection x))
  have h₄ := norm_toEuclideanLin_sub_rangeProj_mul_apply_le_of_truncSVD A k Ω R hR x
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    ![‖E‖, ‖F‖] ![‖x - K.starProjection x‖, ‖K.starProjection x‖]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hCS
  rw [← hx, Real.sqrt_sq (norm_nonneg _)] at hCS
  exact h₄.trans (h₃.trans ((add_le_add h₁ h₂).trans hCS))

/-- The unsquared deterministic range-finder bound: if `A_k Ω R = A_k`, then
`‖A - P A‖ ≤ σ_k + ‖(A - A_k) Ω R‖`, where `A_k = truncSVD A k`,
`P = rangeProj (A * Ω)`, and `σ_k` is the singular value indexed from zero. -/
theorem rangeFinder_error_le_add (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ≤
      (toEuclideanLin A).singularValues k + ‖(A - truncSVD A k) * Ω * R‖ := by
  rw [← l2_opNorm_sub_truncSVD]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    (Real.le_sqrt_of_sq_le (rangeFinder_error_le A k Ω R hR)).trans
      (Real.sqrt_add_le_add_sqrt _ _)

end L2

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **The deterministic range-finder bound** in the Frobenius norm: if `A_k Ω R = A_k` for
`A_k = truncSVD A k`, then `‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) Ω R‖_F²`, where `P` is the
orthogonal projector onto the range of `A Ω` and the singular values are indexed from zero. -/
theorem rangeFinder_error_le_frobenius (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤ tailSq A k + ‖(A - truncSVD A k) * Ω * R‖ ^ 2 := by
  set v := (toEuclideanLin A).rightSingularBasis
  have hF (M : Matrix m n 𝕜) : ‖M‖ ^ 2 = ∑ j, ‖toEuclideanLin M (v j)‖ ^ 2 := by
    rw [← frobenius_toEuclideanLin, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
  rw [← frobenius_norm_sub_truncSVD_sq, hF, hF, hF, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := norm_toEuclideanLin_sub_rangeProj_mul_apply_le_of_truncSVD A k Ω R hR (v j)
  rw [v.starProjection_spanIndices_apply_self] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  by_cases hj : (j : ℕ) < k
  · simp only [Set.mem_ofPred_eq, hj, ite_true, sub_self, map_zero, zero_sub, norm_neg]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · simp only [Set.mem_ofPred_eq, hj, ite_false, sub_zero, map_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Frobenius

end Matrix
