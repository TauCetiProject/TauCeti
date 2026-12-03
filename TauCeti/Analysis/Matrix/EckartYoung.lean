/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment

/-!
# The truncated singular value expansion and the Eckart–Young theorems

For a matrix `A` with singular values `σ₀ ≥ σ₁ ≥ ⋯` (zero-based, those of `Matrix.toEuclideanLin A`,
zero beyond the number of columns), right singular basis `vᵢ` and left singular vectors `uᵢ`, the
truncated singular value expansion `Matrix.truncSVD A k = ∑_{i < k} σᵢ uᵢ vᵢᴴ` has rank at most `k`.
Its error `A - truncSVD A k` has spectral norm `σ_k` and squared Frobenius norm the tail
`Matrix.tailSq A k = ∑_{i ≥ k} σᵢ²`, and both errors are optimal among the matrices of rank at
most `k` (Eckart–Young in the spectral norm, Eckart–Young–Mirsky in the Frobenius norm). The
minimizer is not unique: for `A = diag(3, 1)` and `k = 1`, both `diag(3, 0)` and `diag(2, 0)` are
at spectral distance `1` from `A`.

The operator of `truncSVD A k` is `A` composed with the orthogonal projection onto the span of the
first `k` right singular vectors, so the spectral statements are the operator results
`ContinuousLinearMap.nnnorm_sub_comp_rightSingularBasis_starProjection` and
`ContinuousLinearMap.singularValue_eq_linearMap_singularValues` read through
`Matrix.toEuclideanLin`. The Frobenius lower bound is the singular-value Hoffman–Wielandt
inequality, since a matrix of rank at most `k` has zero singular values from index `k` on.

The spectral norm is Mathlib's scoped `Matrix.Norms.L2Operator` instance and the Frobenius norm is
Mathlib's scoped `Matrix.Norms.Frobenius` instance; each statement opens only the one it uses.

## Main results

* `Matrix.truncSVD A k`: the truncated singular value expansion `∑_{i < k} σᵢ uᵢ vᵢᴴ`.
* `Matrix.tailSq A k`: the squared tail `∑_{i ≥ k} σᵢ²` of the singular values.
* `Matrix.toEuclideanLin_truncSVD`: the operator of `truncSVD A k` is `A ∘ P`, for `P` the
  orthogonal projection onto the span of the first `k` right singular vectors.
* `Matrix.rank_truncSVD_le`: `truncSVD A k` has rank at most `k`.
* `Matrix.l2_opNorm_sub_truncSVD`: `‖A - truncSVD A k‖ = σ_k` in the spectral norm.
* `Matrix.frobenius_norm_sub_truncSVD_sq`: `‖A - truncSVD A k‖_F² = ∑_{i ≥ k} σᵢ²`.
* `Matrix.isLeast_rankApproximation_l2`: **Eckart–Young**, `σ_k` is the least spectral distance
  from `A` to a matrix of rank at most `k`.
* `Matrix.isLeast_rankApproximation_frobenius_sq`: **Eckart–Young–Mirsky**, `∑_{i ≥ k} σᵢ²` is
  the least squared Frobenius distance from `A` to a matrix of rank at most `k`.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997: Theorems 5.8 and 5.9,
  pp. 35–36.
* N. Halko, P.-G. Martinsson, J. A. Tropp, *Finding structure with randomness*, SIAM Review 53
  (2011): Theorem 2.11 and (2.3c), p. 30.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The squared tail `∑_{i ≥ k} σᵢ²` of the zero-based singular values of `A`. The singular values
vanish from the number of columns on, so the sum over `k ≤ i < card n` is the full tail. -/
noncomputable def tailSq (A : Matrix m n 𝕜) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico k (Fintype.card n), (toEuclideanLin A).singularValues i ^ 2

theorem tailSq_def (A : Matrix m n 𝕜) (k : ℕ) :
    tailSq A k = ∑ i ∈ Finset.Ico k (Fintype.card n), (toEuclideanLin A).singularValues i ^ 2 := by
  rw [tailSq]

/-- The **truncated singular value expansion** `∑_{i < k} σᵢ uᵢ vᵢᴴ` of `A`, built from the
right singular basis `vᵢ` and the left singular vectors `uᵢ` of `toEuclideanLin A`. For `k` at
least the number of columns it is `A` itself. -/
noncomputable def truncSVD (A : Matrix m n 𝕜) (k : ℕ) : Matrix m n 𝕜 :=
  Matrix.of fun a b ↦
    ∑ i ∈ Finset.univ.filter fun i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)) ↦ (i : ℕ) < k,
      (((toEuclideanLin A).singularValues (i : ℕ) : ℝ) : 𝕜) *
        (toEuclideanLin A).leftSingularVector i a *
          star ((toEuclideanLin A).rightSingularBasis i b)

theorem truncSVD_apply (A : Matrix m n 𝕜) (k : ℕ) (a : m) (b : n) :
    truncSVD A k a b =
      ∑ i ∈ Finset.univ.filter fun i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)) ↦ (i : ℕ) < k,
        (((toEuclideanLin A).singularValues (i : ℕ) : ℝ) : 𝕜) *
          (toEuclideanLin A).leftSingularVector i a *
            star ((toEuclideanLin A).rightSingularBasis i b) := by
  rw [truncSVD, of_apply]

/-- The truncation at `k = 0` is the zero matrix. -/
@[simp]
theorem truncSVD_zero (A : Matrix m n 𝕜) : truncSVD A 0 = 0 := by
  ext a b
  simp [truncSVD_apply]

/-- The squared tail vanishes from the number of columns on. -/
theorem tailSq_eq_zero_of_card_le (A : Matrix m n 𝕜) {k : ℕ} (hk : Fintype.card n ≤ k) :
    tailSq A k = 0 := by
  rw [tailSq_def, Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]

/-- The operator of the truncated expansion is the sum of the rank-one maps
`x ↦ σᵢ ⟪vᵢ, x⟫ uᵢ` over `i < k`. -/
theorem toEuclideanLin_truncSVD_apply (A : Matrix m n 𝕜) (k : ℕ) (x : EuclideanSpace 𝕜 n) :
    toEuclideanLin (truncSVD A k) x =
      ∑ i ∈ Finset.univ.filter fun i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)) ↦ (i : ℕ) < k,
        (((toEuclideanLin A).singularValues (i : ℕ) : ℝ) : 𝕜) •
          ⟪(toEuclideanLin A).rightSingularBasis i, x⟫_𝕜 •
            (toEuclideanLin A).leftSingularVector i := by
  have h : truncSVD A k = toEuclideanLin.symm
      (∑ i ∈ Finset.univ.filter fun i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)) ↦ (i : ℕ) < k,
        (((toEuclideanLin A).singularValues (i : ℕ) : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 ((toEuclideanLin A).leftSingularVector i)
            ((toEuclideanLin A).rightSingularBasis i)).toLinearMap) := by
    ext a b
    simp only [map_sum, map_smul, InnerProductSpace.symm_toEuclideanLin_rankOne,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      truncSVD_apply, mul_assoc]
  rw [h, LinearEquiv.apply_symm_apply]
  simp [smul_comm _ (⟪_, x⟫_𝕜)]

/-- The operator of `truncSVD A k` is `A` composed with the orthogonal projection onto the span
of the first `k` right singular vectors of `A`. -/
theorem toEuclideanLin_truncSVD (A : Matrix m n 𝕜) (k : ℕ) :
    toEuclideanLin (truncSVD A k) = toEuclideanLin A ∘ₗ
      ((toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < k}).starProjection := by
  refine (toEuclideanLin A).rightSingularBasis.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_truncSVD_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  generalize toEuclideanLin A = T
  by_cases hj : (j : ℕ) < k
  · rw [Submodule.starProjection_eq_self_iff.2 (OrthonormalBasis.mem_spanIndices_of_mem _ hj),
      T.apply_rightSingularBasis, Finset.sum_eq_single_of_mem j (by simpa using hj)]
    · simp
    · intro i _ hij
      simp [OrthonormalBasis.inner_eq_zero _ hij]
  · rw [(Submodule.starProjection_apply_eq_zero_iff _).2 ?_, map_zero]
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : i ≠ j := by rintro rfl; exact hj (by simpa using hi)
      simp [OrthonormalBasis.inner_eq_zero _ hij]
    · rw [OrthonormalBasis.orthogonal_spanIndices]
      exact OrthonormalBasis.mem_spanIndices_of_mem _ (by simpa using hj)

/-- From the number of columns on, the truncated singular value expansion is `A` itself. -/
theorem truncSVD_eq_self_of_card_le (A : Matrix m n 𝕜) {k : ℕ} (hk : Fintype.card n ≤ k) :
    truncSVD A k = A := by
  refine toEuclideanLin.injective ?_
  rw [toEuclideanLin_truncSVD]
  refine (toEuclideanLin A).rightSingularBasis.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_eq_self_iff.2 (OrthonormalBasis.mem_spanIndices_of_mem _ ?_)]
  exact j.isLt.trans_le (by rwa [finrank_euclideanSpace])

/-- The truncated singular value expansion `truncSVD A k` has rank at most `k`. -/
theorem rank_truncSVD_le (A : Matrix m n 𝕜) (k : ℕ) : (truncSVD A k).rank ≤ k := by
  set v := (toEuclideanLin A).rightSingularBasis
  rw [rank_eq_finrank_range_toEuclideanLin, toEuclideanLin_truncSVD, LinearMap.range_comp]
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [Submodule.range_starProjection]
  have h := v.rank_spanIndices_val_lt_le k
  rw [Finset.coe_filter_univ] at h
  exact Module.finrank_le_of_rank_le h

/-- A matrix of rank at most `k` has zero singular values from index `k` on. -/
theorem singularValues_toEuclideanLin_eq_zero_of_rank_le {B : Matrix m n 𝕜} {k i : ℕ}
    (hB : B.rank ≤ k) (hi : k ≤ i) : (toEuclideanLin B).singularValues i = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, ← rank_eq_finrank_range_toEuclideanLin]
  exact hB.trans hi

section L2

open scoped Matrix.Norms.L2Operator

/-- The spectral error of the truncated singular value expansion is the singular value of index
`k`: `‖A - truncSVD A k‖ = σ_k`, which is `0` for `k` at least the number of columns. -/
theorem l2_opNorm_sub_truncSVD (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A - truncSVD A k‖ = (toEuclideanLin A).singularValues k := by
  set T := LinearMap.toContinuousLinearMap (toEuclideanLin A)
  have h : LinearMap.toContinuousLinearMap (toEuclideanLin (A - truncSVD A k)) =
      T - T ∘L ((T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rightSingularBasis.spanIndices
        {i | (i : ℕ) < k}).starProjection := by
    ext1 x
    simp [T, toEuclideanLin_truncSVD]
  rw [l2_opNorm_def, LinearEquiv.trans_apply, h, ← coe_nnNorm,
    T.nnnorm_sub_comp_rightSingularBasis_starProjection,
    T.singularValue_eq_linearMap_singularValues k]
  rfl

/-- **The Eckart–Young theorem in the spectral norm.** The singular value `σ_k` of `A` is the
least spectral distance `‖A - B‖` from `A` to a matrix `B` of rank at most `k`, attained by the
truncated singular value expansion `truncSVD A k`. -/
theorem isLeast_rankApproximation_l2 (A : Matrix m n 𝕜) (k : ℕ) :
    IsLeast {t : ℝ | ∃ B : Matrix m n 𝕜, B.rank ≤ k ∧ t = ‖A - B‖}
      ((toEuclideanLin A).singularValues k) := by
  refine ⟨⟨truncSVD A k, rank_truncSVD_le A k, (l2_opNorm_sub_truncSVD A k).symm⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  set T := LinearMap.toContinuousLinearMap (toEuclideanLin A)
  set R := LinearMap.toContinuousLinearMap (toEuclideanLin B)
  have hR : R.rank ≤ k := by
    have h : (R : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rank =
        finrank 𝕜 (LinearMap.range (toEuclideanLin B)) :=
      (Module.finrank_eq_rank 𝕜 (LinearMap.range (toEuclideanLin B))).symm
    rw [h, ← rank_eq_finrank_range_toEuclideanLin]
    exact_mod_cast hB
  have hTR : T - R = LinearMap.toContinuousLinearMap (toEuclideanLin (A - B)) := by
    simp [T, R]
  have hσ : (toEuclideanLin A).singularValues k = T.singularValue k :=
    (T.singularValue_eq_linearMap_singularValues k).symm
  rw [l2_opNorm_def, LinearEquiv.trans_apply, ← hTR, ← coe_nnNorm, hσ]
  exact_mod_cast T.singularValue_le_nnnorm_sub hR

end L2

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius error of the truncated singular value expansion is the squared tail
`∑_{i ≥ k} σᵢ²` of the singular values. -/
theorem frobenius_norm_sub_truncSVD_sq (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A - truncSVD A k‖ ^ 2 = tailSq A k := by
  rw [← frobenius_toEuclideanLin,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply (toEuclideanLin A).rightSingularBasis,
    map_sub, toEuclideanLin_truncSVD, tailSq_def, ← finrank_euclideanSpace (𝕜 := 𝕜)]
  generalize toEuclideanLin A = T
  set v := T.rightSingularBasis
  have hj (j : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      ‖T (v j) - T ((v.spanIndices {i | (i : ℕ) < k}).starProjection (v j))‖ ^ 2 =
        if k ≤ (j : ℕ) then T.singularValues j ^ 2 else 0 := by
    by_cases hjk : (j : ℕ) < k
    · rw [ite_eq_right (not_le.2 hjk),
        Submodule.starProjection_eq_self_iff.2 (v.mem_spanIndices_of_mem hjk), sub_self,
        norm_zero, sq, zero_mul]
    · have hV : v j ∈ (v.spanIndices {i | (i : ℕ) < k})ᗮ := by
        rw [v.orthogonal_spanIndices]
        exact v.mem_spanIndices_of_mem (by simpa using hjk)
      rw [ite_eq_left (not_lt.1 hjk), (Submodule.starProjection_apply_eq_zero_iff _).2 hV, map_zero,
        sub_zero, T.norm_apply_rightSingularBasis]
  simp_rw [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hj]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if k ≤ i then T.singularValues i ^ 2 else 0),
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- **The Eckart–Young–Mirsky theorem in the Frobenius norm.** The squared tail `∑_{i ≥ k} σᵢ²`
of the singular values of `A` is the least squared Frobenius distance `‖A - B‖_F²` from `A` to a
matrix `B` of rank at most `k`, attained by the truncated singular value expansion
`truncSVD A k`. -/
theorem isLeast_rankApproximation_frobenius_sq (A : Matrix m n 𝕜) (k : ℕ) :
    IsLeast {t : ℝ | ∃ B : Matrix m n 𝕜, B.rank ≤ k ∧ t = ‖A - B‖ ^ 2} (tailSq A k) := by
  refine ⟨⟨truncSVD A k, rank_truncSVD_le A k, (frobenius_norm_sub_truncSVD_sq A k).symm⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  refine le_trans ?_
    (sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B
      (k := Fintype.card n))
  rw [tailSq_def, Fin.sum_univ_eq_sum_range (fun i ↦
    ((toEuclideanLin A).singularValues i - (toEuclideanLin B).singularValues i) ^ 2),
    Finset.range_eq_Ico]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le k))
    fun _ _ _ ↦ sq_nonneg _).trans_eq' ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [singularValues_toEuclideanLin_eq_zero_of_rank_le hB (Finset.mem_Ico.1 hi).1, sub_zero]

end Frobenius

end Matrix
