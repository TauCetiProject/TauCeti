/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic

/-!
# The deterministic range-finder bound

The randomized range finder approximates a matrix `A` by `P A`, where `P = Matrix.rangeProj Y`
is the orthogonal projector onto the range of the sample matrix `Y = A Ω` for a test matrix `Ω`.
Its error is controlled by the truncated singular value expansion `A_k = Matrix.truncSVD A k`:
for any `R` with `A_k Ω R = A_k`,

* `‖A - P A‖² ≤ ‖A - A_k‖² + ‖(A - A_k) Ω R‖²` in the spectral norm
  (`Matrix.rangeFinder_error_le`), and so `‖A - P A‖ ≤ σ_k + ‖(A - A_k) Ω R‖`
  (`Matrix.rangeFinder_error_le_add`);
* `‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) Ω R‖_F²` in the Frobenius norm
  (`Matrix.rangeFinder_error_le_frobenius`).

When the first `k` right singular coordinates `Ω₁ = V₁ᴴ Ω` of `Ω` have full row rank,
`R = Ω₁† V₁ᴴ` is admissible and `(A - A_k) Ω R` has the norm of `Σ₂ Ω₂ Ω₁†`, which gives the
bound of Halko, Martinsson and Tropp.

The proof compares `P A` with `A Ω R Q`, where `Q` is the orthogonal projection onto the span of
the first `k` right singular vectors. Since `P` projects onto the range of `A Ω`, the columns of
`A - P A` are no longer than those of `A - A Ω R Q`
(`Matrix.norm_toEuclideanLin_sub_rangeProj_mul_apply_le`). By the hypothesis on `R`,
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
proofs here are written for main's truncated singular value expansion.
-/

public section

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq l]

/-- The orthogonal projector onto the range of `Y`, as a matrix. -/
noncomputable def rangeProj (Y : Matrix m l 𝕜) : Matrix m m 𝕜 :=
  toEuclideanLin.symm ((LinearMap.range (toEuclideanLin Y)).starProjection : _ →ₗ[𝕜] _)

/-- The operator of `rangeProj Y` is the orthogonal projection onto the range of `Y`. -/
theorem toEuclideanLin_rangeProj (Y : Matrix m l 𝕜) :
    toEuclideanLin (rangeProj Y) =
      ((LinearMap.range (toEuclideanLin Y)).starProjection : _ →ₗ[𝕜] _) :=
  LinearEquiv.apply_symm_apply _ _

/-- **Best approximation by the range projector.** The column `(A - P A) x` of the residual is no
longer than `A x - Y z` for any `z`, where `P = rangeProj Y`. -/
theorem norm_toEuclideanLin_sub_rangeProj_mul_apply_le (A : Matrix m n 𝕜) (Y : Matrix m l 𝕜)
    (x : EuclideanSpace 𝕜 n) (z : EuclideanSpace 𝕜 l) :
    ‖toEuclideanLin (A - rangeProj Y * A) x‖ ≤ ‖toEuclideanLin A x - toEuclideanLin Y z‖ := by
  rw [map_sub, toLpLin_mul_same, toEuclideanLin_rangeProj, LinearMap.sub_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.starProjection_minimal]
  exact ciInf_le (f := fun w : LinearMap.range (toEuclideanLin Y) ↦
      ‖toEuclideanLin A x - (w : EuclideanSpace 𝕜 m)‖)
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    ⟨toEuclideanLin Y z, LinearMap.mem_range_self _ z⟩

/-- Under `A_k Ω R = A_k`, the column `(A - P A) x` of the range-finder residual is no longer than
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
  refine (norm_toEuclideanLin_sub_rangeProj_mul_apply_le A (A * Ω) x
    (toEuclideanLin R (Q x))).trans (le_of_eq (congrArg norm ?_))
  have hQ : Q (Q x) = Q x := congrFun (congrArg DFunLike.coe
    (Submodule.isIdempotentElem_starProjection _).eq) x
  have hk (y : EuclideanSpace 𝕜 n) : toEuclideanLin (truncSVD A k) y = toEuclideanLin A (Q y) := by
    rw [toEuclideanLin_truncSVD]
    rfl
  have hsplit : A * Ω * R = truncSVD A k * Ω * R + (A - truncSVD A k) * Ω * R := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, add_sub_cancel]
  have hmul : toEuclideanLin (A * Ω) (toEuclideanLin R (Q x)) =
      toEuclideanLin (A * Ω * R) (Q x) := by
    rw [toLpLin_mul_same (A := A * Ω) (B := R)]
    rfl
  have h₁ : toEuclideanLin (A - truncSVD A k) (x - Q x) =
      toEuclideanLin A x - toEuclideanLin A (Q x) := by
    rw [map_sub toEuclideanLin A, LinearMap.sub_apply, hk, map_sub Q, hQ, sub_self, map_zero,
      sub_zero, map_sub]
  rw [hmul, hsplit, hR, map_add, LinearMap.add_apply, hk, hQ, h₁, sub_sub]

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
  have hop (M : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 n) : ‖toEuclideanLin M y‖ ≤ ‖M‖ * ‖y‖ :=
    ((toEuclideanLin.trans LinearMap.toContinuousLinearMap) M).le_opNorm y
  have hc : 0 ≤ ‖E‖ ^ 2 + ‖F‖ ^ 2 := by positivity
  suffices h : ‖A - rangeProj (A * Ω) * A‖ ≤ √(‖E‖ ^ 2 + ‖F‖ ^ 2) by
    simpa [Real.sq_sqrt hc] using pow_le_pow_left₀ (norm_nonneg _) h 2
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hx : ‖x‖ ^ 2 = ‖x - K.starProjection x‖ ^ 2 + ‖K.starProjection x‖ ^ 2 := by
    rw [K.norm_sq_eq_add_norm_sq_starProjection x, Submodule.starProjection_orthogonal',
      sub_apply, one_apply_eq_self, add_comm]
  have h₁ := hop E (x - K.starProjection x)
  have h₂ := hop F (K.starProjection x)
  have h₃ := norm_sub_le (toEuclideanLin E (x - K.starProjection x))
    (toEuclideanLin F (K.starProjection x))
  have h₄ := norm_toEuclideanLin_sub_rangeProj_mul_apply_le_of_truncSVD A k Ω R hR x
  -- Cauchy–Schwarz in `ℝ²` for `(‖E‖, ‖F‖)` and `(‖x - K x‖, ‖K x‖)`.
  have h₅ : (‖E‖ * ‖x - K.starProjection x‖ + ‖F‖ * ‖K.starProjection x‖) ^ 2 ≤
      (‖E‖ ^ 2 + ‖F‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [hx]
    nlinarith [sq_nonneg (‖E‖ * ‖K.starProjection x‖ - ‖F‖ * ‖x - K.starProjection x‖)]
  have h₆ := Real.abs_le_sqrt h₅
  rw [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)] at h₆
  exact h₄.trans (h₃.trans ((add_le_add h₁ h₂).trans ((le_abs_self _).trans h₆)))

/-- The unsquared deterministic range-finder bound: if `A_k Ω R = A_k`, then
`‖A - P A‖ ≤ σ_k + ‖(A - A_k) Ω R‖`. -/
theorem rangeFinder_error_le_add (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ≤
      (toEuclideanLin A).singularValues k + ‖(A - truncSVD A k) * Ω * R‖ := by
  rw [← l2_opNorm_sub_truncSVD]
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
  nlinarith [rangeFinder_error_le A k Ω R hR, norm_nonneg (A - truncSVD A k),
    norm_nonneg ((A - truncSVD A k) * Ω * R)]

end L2

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **The deterministic range-finder bound** in the Frobenius norm: if `A_k Ω R = A_k` for
`A_k = truncSVD A k`, then `‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) Ω R‖_F²`, where `P` is the
orthogonal projector onto the range of `A Ω`. -/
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
