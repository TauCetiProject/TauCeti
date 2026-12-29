/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.LowRank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# The truncated singular value expansion and the Eckart–Young theorems

For a matrix `A` with singular values `σ₀ ≥ σ₁ ≥ ⋯` (zero-based, those of `Matrix.toEuclideanLin A`,
zero beyond the number of columns), right singular basis `vᵢ` and left singular vectors `uᵢ`, the
truncated singular value expansion `Matrix.truncSVD A k = ∑_{i < k} σᵢ uᵢ vᵢᴴ` has rank at most `k`.
Its error `A - truncSVD A k` has spectral norm `σ_k` and squared Frobenius norm the tail
`Matrix.tailSq A k = ∑_{i ≥ k} σᵢ²`, and both errors are optimal among the matrices of rank at
most `k` (Eckart–Young in the spectral norm, Eckart–Young–Mirsky in the Frobenius norm), and
more generally in every unitarily invariant seminorm (Mirsky). The
minimizer is not unique: for `A = diag(3, 1)` and `k = 1`, both `diag(3, 0)` and `diag(2, 0)` are
at spectral distance `1` from `A`.

The operator of `truncSVD A k` is `A` composed with the orthogonal projection onto the span of the
first `k` right singular vectors, so the spectral statements are the operator results
`ContinuousLinearMap.nnnorm_sub_comp_rightSingularBasis_starProjection` and
`ContinuousLinearMap.singularValue_eq_linearMap_singularValues` read through
`Matrix.toEuclideanLin`. The Frobenius lower bound is the singular-value Hoffman–Wielandt
inequality, since a matrix of rank at most `k` has zero singular values from index `k` on. The
statement for unitarily invariant seminorms is the operator form
`TauCeti.UnitarilyInvariantSeminorm.map_sub_comp_rightSingularBasis_starProjection_le` of Mirsky's
theorem.

The spectral norm is Mathlib's scoped `Matrix.Norms.L2Operator` instance and the Frobenius norm is
Mathlib's scoped `Matrix.Norms.Frobenius` instance; each statement opens only the one it uses.

## Main results

* `Matrix.truncSVD A k`: the truncated singular value expansion `∑_{i < k} σᵢ uᵢ vᵢᴴ`.
* `Matrix.tailSq A k`: the squared tail `∑_{i ≥ k} σᵢ²` of the singular values.
* `Matrix.tailSq_eq_sum_eigenvalues₀`: the squared tail is the sum of the decreasing eigenvalues
  of `A Aᴴ` of index at least `k`.
* `Matrix.toEuclideanLin_truncSVD`: the operator of `truncSVD A k` is `A ∘ P`, for `P` the
  orthogonal projection onto the span of the first `k` right singular vectors.
* `Matrix.sub_truncSVD_mul_conjTranspose_truncSVD`: the rows of `A - truncSVD A k` are orthogonal
  to those of `truncSVD A k`.
* `Matrix.mul_eq_truncSVD`: a matrix fixing the first `k` left singular vectors and annihilating
  the others maps `A` to `truncSVD A k`.
* `Matrix.exists_columns_leftSingularVector`: for `N ≤ card m`, a matrix `Q` with `N` orthonormal
  columns, the left singular vectors of nonzero singular value among them, has
  `Q Qᴴ A = truncSVD A N`.
* `Matrix.rank_truncSVD_le`: `truncSVD A k` has rank at most `k`.
* `Matrix.l2_opNorm_sub_truncSVD`: `‖A - truncSVD A k‖ = σ_k` in the spectral norm.
* `Matrix.frobenius_norm_sub_truncSVD_sq`: `‖A - truncSVD A k‖_F² = ∑_{i ≥ k} σᵢ²`.
* `Matrix.singularValues_toEuclideanLin_sub_truncSVD`: the singular values of `A - truncSVD A k`
  are `σ_k, σ_{k+1}, …`.
* `Matrix.frobenius_norm_sub_mul_conjTranspose_mul_sq`: `‖A - U Uᴴ A‖_F² = ∑_{i ≥ r} σᵢ²` when the
  `r` columns of `U` are orthonormal eigenvectors of `A Aᴴ` for the first `r` squared singular
  values.
* `Matrix.isLeast_rankApproximation_l2`: **Eckart–Young**, `σ_k` is the least spectral distance
  from `A` to a matrix of rank at most `k`.
* `Matrix.isLeast_rankApproximation_frobenius_sq`: **Eckart–Young–Mirsky**, `∑_{i ≥ k} σᵢ²` is
  the least squared Frobenius distance from `A` to a matrix of rank at most `k`.
* `Matrix.isLeast_rankApproximation_unitarilyInvariantSeminorm`: **Mirsky**, in every unitarily
  invariant seminorm `N`, `N (A - truncSVD A k)` is the least distance from `A` to a matrix of rank
  at most `k`.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997: Theorems 5.8 and 5.9,
  pp. 35–36.
* N. Halko, P.-G. Martinsson, J. A. Tropp, *Finding structure with randomness*, SIAM Review 53
  (2011): Theorem 2.11 and (2.3c), p. 30.
* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. Oxford
  Ser. (2) **11** (1960), 50–59, Theorem 3.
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

/-- The squared tail of the singular values is nonnegative. -/
theorem tailSq_nonneg (A : Matrix m n 𝕜) (k : ℕ) : 0 ≤ tailSq A k := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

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
@[simp]
theorem tailSq_eq_zero_of_card_le (A : Matrix m n 𝕜) {k : ℕ} (hk : Fintype.card n ≤ k) :
    tailSq A k = 0 := by
  rw [tailSq_def, Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]

/-- The squared tail vanishes from the rank of the matrix on. -/
theorem tailSq_eq_zero_of_rank_le (A : Matrix m n 𝕜) {k : ℕ} (hk : A.rank ≤ k) :
    tailSq A k = 0 := by
  rw [tailSq_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [singularValues_toEuclideanLin_eq_zero_of_rank_le hk (Finset.mem_Ico.mp hi).1,
    zero_pow (by decide : 2 ≠ 0)]

/-- The squared tail `∑_{i ≥ k} σᵢ²` of the singular values of `A` is the sum of the decreasing
eigenvalues of the row Gram matrix `A Aᴴ` of index at least `k`. -/
theorem tailSq_eq_sum_eigenvalues₀ [DecidableEq m] (A : Matrix m n 𝕜) (k : ℕ) :
    tailSq A k = ∑ j : Fin (Fintype.card m) with k ≤ j.val,
      (isHermitian_mul_conjTranspose_self A).eigenvalues₀ j := by
  set σ := (toEuclideanLin A).singularValues
  have hrow : ∑ j : Fin (Fintype.card m) with k ≤ j.val,
      (isHermitian_mul_conjTranspose_self A).eigenvalues₀ j =
        ∑ i ∈ Finset.Ico k (Fintype.card m), σ i ^ 2 := by
    simp_rw [eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues]
    rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if k ≤ i then σ i ^ 2 else 0),
      ← Finset.sum_filter, Finset.range_eq_Ico, Finset.Ico_filter_le_of_left_le (Nat.zero_le k)]
  -- Both sides sum `σᵢ²` over intervals from `k`, and `σ` vanishes outside their intersection.
  rw [hrow, tailSq_def]
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ ↦ rfl <;> intro i hi hi' <;>
    simp only [Finset.mem_Ico] at hi hi' <;>
    rw [singularValues_toEuclideanLin_eq_zero_of_min_le A (by omega), sq, zero_mul]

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
  rw [OrthonormalBasis.starProjection_spanIndices_apply_self]
  simp only [Set.mem_ofPred_eq]
  by_cases hj : (j : ℕ) < k
  · rw [ite_eq_left hj,
      T.apply_rightSingularBasis, Finset.sum_eq_single_of_mem j (by simpa using hj)]
    · simp
    · intro i _ hij
      simp [OrthonormalBasis.inner_eq_zero _ hij]
  · rw [ite_eq_right hj, map_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := by rintro rfl; exact hj (by simpa using hi)
    simp [OrthonormalBasis.inner_eq_zero _ hij]

/-- The rows of the error `A - truncSVD A k` are orthogonal to the rows of `truncSVD A k`:
`(A - truncSVD A k) * (truncSVD A k)ᴴ = 0`. Both are `A` composed with complementary orthogonal
projections of the row space. -/
theorem sub_truncSVD_mul_conjTranspose_truncSVD (A : Matrix m n 𝕜) (k : ℕ) :
    (A - truncSVD A k) * (truncSVD A k)ᴴ = 0 := by
  -- `truncSVD A k = A * Q` for the matrix `Q` of the projection in `toEuclideanLin_truncSVD`
  set Q : Matrix n n 𝕜 := (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm
    ((toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < k}).starProjection
  have hQ : IsStarProjection Q := isStarProjection_starProjection.map toEuclideanCLM.symm
  have hAQ : truncSVD A k = A * Q := toEuclideanLin.injective <| by
    rw [toEuclideanLin_truncSVD, toLpLin_mul_same, ← coe_toEuclideanCLM_eq_toEuclideanLin Q,
      StarAlgEquiv.apply_symm_apply]
  have hQh : Qᴴ = Q := hQ.isSelfAdjoint
  simp [hAQ, hQh, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ.isIdempotentElem.eq]

/-- From the number of columns on, the truncated singular value expansion is `A` itself. -/
@[simp]
theorem truncSVD_eq_self_of_card_le (A : Matrix m n 𝕜) {k : ℕ} (hk : Fintype.card n ≤ k) :
    truncSVD A k = A := by
  refine toEuclideanLin.injective ?_
  rw [toEuclideanLin_truncSVD]
  refine (toEuclideanLin A).rightSingularBasis.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.starProjection_spanIndices_apply_self]
  have hj : (j : ℕ) < k :=
    j.isLt.trans_le (by simpa only [finrank_euclideanSpace] using hk)
  simp only [Set.mem_ofPred_eq, ite_eq_left hj]

/-- A matrix `P` that fixes the left singular vectors `uᵢ` of `A` with `i < k` and annihilates
those with `i ≥ k` (at the indices with `σᵢ ≠ 0`) maps `A` to its truncated singular value
expansion: `P A = truncSVD A k`. -/
theorem mul_eq_truncSVD (A : Matrix m n 𝕜) {k : ℕ} (P : Matrix m m 𝕜)
    (hP : ∀ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)), (toEuclideanLin A).singularValues i ≠ 0 →
      P *ᵥ (fun a ↦ (toEuclideanLin A).leftSingularVector i a) =
        if (i : ℕ) < k then fun a ↦ (toEuclideanLin A).leftSingularVector i a else 0) :
    P * A = truncSVD A k := by
  classical
  refine toEuclideanLin.injective ?_
  rw [toEuclideanLin_truncSVD, toLpLin_mul_same]
  refine (toEuclideanLin A).rightSingularBasis.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.starProjection_spanIndices_apply_self,
    LinearMap.apply_rightSingularBasis]
  by_cases hσ : (toEuclideanLin A).singularValues j = 0
  · split_ifs <;> simp [LinearMap.apply_rightSingularBasis, hσ]
  -- `hP` is the action of `P` on `uⱼ`, written in coordinates
  have hPu : toEuclideanLin P ((toEuclideanLin A).leftSingularVector j) =
      if (j : ℕ) < k then (toEuclideanLin A).leftSingularVector j else 0 := by
    rw [toLpLin_apply]
    ext a
    have h := congrFun (hP j hσ) a
    rw [PiLp.toLp_apply, WithLp.ofLp_toLp]
    split_ifs at h ⊢
    · exact h
    · rwa [WithLp.ofLp_zero]
  rw [map_smul, hPu]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp [LinearMap.apply_rightSingularBasis]

/-- The first `N` vectors of an orthonormal basis of `𝕜^m` adapted to the left singular vectors of
`A`, as the columns of a matrix `Q`: `Qᴴ Q = 1`, `Q Qᴴ A` is the truncated singular value
expansion `truncSVD A N`, and the `j`-th column is the left singular vector `uⱼ` whenever
`σⱼ ≠ 0`. This needs only `N ≤ card m`, also when `N` exceeds the rank of `A`. -/
theorem exists_columns_leftSingularVector (A : Matrix m n 𝕜) {N : ℕ}
    (hN : N ≤ Fintype.card m) :
    ∃ Q : Matrix m (Fin N) 𝕜, Qᴴ * Q = 1 ∧ Q * Qᴴ * A = truncSVD A N ∧
      ∀ (i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n))) (j : Fin N), (i : ℕ) = j →
        (toEuclideanLin A).singularValues i ≠ 0 →
          (fun a ↦ Q a j) = fun a ↦ (toEuclideanLin A).leftSingularVector i a := by
  obtain ⟨w, hw⟩ := (toEuclideanLin A).exists_orthonormalBasis_apply_eq_leftSingularVector
  have hNm : N ≤ finrank 𝕜 (EuclideanSpace 𝕜 m) := by simpa using hN
  let Q : Matrix m (Fin N) 𝕜 := Matrix.of fun a j ↦ w (Fin.castLE hNm j) a
  -- `Qᴴ Q` is the Gram matrix of `w₀, …, w_{N−1}`
  have hinner (j j' : Fin (finrank 𝕜 (EuclideanSpace 𝕜 m))) :
      ∑ a, star (w j a) * w j' a = if j = j' then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp w.orthonormal j j', EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext j j'
    simp only [Q, Matrix.mul_apply, conjTranspose_apply, of_apply, hinner, Matrix.one_apply,
      (Fin.castLE_injective hNm).eq_iff]
  · refine mul_eq_truncSVD A _ fun i hσ ↦ ?_
    have hi : (i : ℕ) < finrank 𝕜 (EuclideanSpace 𝕜 m) :=
      lt_of_not_ge fun h' ↦ hσ ((toEuclideanLin A).singularValues_of_finrank_le_right h')
    rw [← hw i ⟨i, hi⟩ rfl hσ]
    ext a
    simp only [mulVec, dotProduct, Q, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hinner, mul_ite, mul_one, mul_zero]
    have hcast (j : Fin N) : Fin.castLE hNm j = ⟨i, hi⟩ ↔ (j : ℕ) = i := by
      rw [Fin.ext_iff, Fin.val_castLE]
    split_ifs with hiN
    · rw [Finset.sum_eq_single ⟨i, hiN⟩
        (fun j _ hj ↦ ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext ((hcast j).1 h)) hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [(hcast ⟨i, hiN⟩).2 rfl, ↓reduceIte]
    · exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.2 fun h ↦ absurd ((hcast j).1 h ▸ j.isLt) hiN
  · intro i j hij hσ
    ext a
    rw [← hw i (Fin.castLE hNm j) (hij.trans (Fin.val_castLE hNm j).symm) hσ]
    simp only [Q, of_apply]

/-- The truncated singular value expansion `truncSVD A k` has rank at most `k`. -/
theorem rank_truncSVD_le (A : Matrix m n 𝕜) (k : ℕ) : (truncSVD A k).rank ≤ k := by
  rw [rank_eq_finrank_range_toEuclideanLin, toEuclideanLin_truncSVD]
  exact (toEuclideanLin A).finrank_range_comp_rightSingularBasis_starProjection_le k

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
    T.singularValue_eq_linearMap_singularValues k, LinearMap.coe_toContinuousLinearMap]

/-- **The Eckart–Young theorem in the spectral norm.** The singular value `σ_k` of `A` is the
least spectral distance `‖A - B‖` from `A` to a matrix `B` of rank at most `k`, attained by the
truncated singular value expansion `truncSVD A k`. -/
theorem isLeast_rankApproximation_l2 (A : Matrix m n 𝕜) (k : ℕ) :
    IsLeast {t : ℝ | ∃ B : Matrix m n 𝕜, B.rank ≤ k ∧ t = ‖A - B‖}
      ((toEuclideanLin A).singularValues k) := by
  refine ⟨⟨truncSVD A k, rank_truncSVD_le A k, (l2_opNorm_sub_truncSVD A k).symm⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  have h := (toEuclideanLin A).abs_singularValues_sub_singularValues_le (toEuclideanLin B) k
  rw [singularValues_toEuclideanLin_eq_zero_of_rank_le hB le_rfl, sub_zero] at h
  simpa only [l2_opNorm_def, LinearEquiv.trans_apply, map_sub] using (le_abs_self _).trans h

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
    rw [v.starProjection_spanIndices_apply_self]
    by_cases hjk : (j : ℕ) < k
    · simp [hjk, not_le.2 hjk]
    · simp [hjk, not_lt.1 hjk, v, T.norm_apply_rightSingularBasis]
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

/-- **The Frobenius error of the projection onto leading left singular vectors.** If the columns
of `U` are orthonormal, `Uᴴ * U = 1`, and are eigenvectors of `A * Aᴴ` for the first `r` squared
singular values of `A`, then the squared Frobenius distance from `A` to `U * Uᴴ * A` is the
squared tail `∑_{i ≥ r} σᵢ²`. The hypotheses do not ask `U * Uᴴ * A` to be the truncated singular
value expansion `truncSVD A r`, which it need not be when singular values repeat. -/
theorem frobenius_norm_sub_mul_conjTranspose_mul_sq (A : Matrix m n 𝕜) {r : ℕ}
    (U : Matrix m (Fin r) 𝕜) (hU : Uᴴ * U = 1)
    (hA : A * Aᴴ * U = U * diagonal fun i : Fin r ↦
      (((toEuclideanLin A).singularValues i ^ 2 : ℝ) : 𝕜)) :
    ‖A - U * Uᴴ * A‖ ^ 2 = tailSq A r := by
  have hP := U.isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one hU
  -- The projected part has squared norm `tr (Uᴴ A Aᴴ U)`, the sum of the first `r` values.
  have htr : ((U * Uᴴ * A)ᴴ * (U * Uᴴ * A)).trace = (Uᴴ * (A * Aᴴ * U)).trace := by
    have hU' (X : Matrix (Fin r) n 𝕜) : Uᴴ * (U * X) = X := by
      simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hU']
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hhead : ‖U * Uᴴ * A‖ ^ 2 =
      ∑ i ∈ Finset.range r, (toEuclideanLin A).singularValues i ^ 2 := by
    rw [← re_trace_conjTranspose_mul_self, htr, hA, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      trace_diagonal, map_sum, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (toEuclideanLin A).singularValues i ^ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _
  have hsplit := hP.frobenius_norm_sq_eq_add A
  rcases le_total r (Fintype.card n) with hr | hr
  · have htot := frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le A (min_le_right _ _)
    rw [← Finset.sum_range_add_sum_Ico _ hr] at htot
    rw [tailSq_def]
    linarith
  · rw [tailSq_eq_zero_of_card_le A hr]
    rw [← frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le A
      ((min_le_right _ _).trans hr)] at hhead
    linarith

end Frobenius

section UnitarilyInvariant

/-- The singular values of the truncation error `A - truncSVD A k` are the tail of those of `A`:
`σᵢ(A - truncSVD A k) = σ_{k+i}(A)`. -/
theorem singularValues_toEuclideanLin_sub_truncSVD (A : Matrix m n 𝕜) (k i : ℕ) :
    (toEuclideanLin (A - truncSVD A k)).singularValues i =
      (toEuclideanLin A).singularValues (k + i) := by
  rw [map_sub, toEuclideanLin_truncSVD]
  exact (toEuclideanLin A).singularValues_sub_comp_rightSingularBasis_starProjection k i

/-- **Mirsky's theorem.** For every unitarily invariant seminorm `N` on the linear maps
`EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m`, the least value of `N (A - B)` over the matrices
`B` of rank at most `k` is attained by the truncated singular value expansion `truncSVD A k`.
The spectral and Frobenius cases are `isLeast_rankApproximation_l2` and
`isLeast_rankApproximation_frobenius_sq`. -/
theorem isLeast_rankApproximation_unitarilyInvariantSeminorm
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    (A : Matrix m n 𝕜) (k : ℕ) :
    IsLeast {t : ℝ | ∃ B : Matrix m n 𝕜, B.rank ≤ k ∧ t = N (toEuclideanLin (A - B))}
      (N (toEuclideanLin (A - truncSVD A k))) := by
  refine ⟨⟨truncSVD A k, rank_truncSVD_le A k, rfl⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [map_sub toEuclideanLin, map_sub toEuclideanLin, toEuclideanLin_truncSVD]
  exact N.map_sub_comp_rightSingularBasis_starProjection_le _
    (by rwa [← rank_eq_finrank_range_toEuclideanLin])

end UnitarilyInvariant

end Matrix
