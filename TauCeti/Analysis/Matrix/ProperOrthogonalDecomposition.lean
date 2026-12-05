/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Weighted proper orthogonal decomposition

For a snapshot matrix `S` with `nₛ` columns `uᵢ ∈ ℝ^{N_h}`, a weight `X` and a basis matrix `W`
with `N` columns, `TauCeti.podError X S W` is the snapshot projection error
`∑ᵢ ‖uᵢ − W Wᵀ X uᵢ‖²_X = trace(Dᵀ X D)` with `D = S − W Wᵀ X S`. For `X = Rᵀ R` with `R`
invertible, the least error over `X`-orthonormal `W` (`Wᵀ X W = 1`) is the squared singular-value
tail `∑_{i ≥ N} σᵢ(R S)²`, attained by the POD basis `TauCeti.podBasis R S`, which applies `R⁻¹`
to the first `N` left singular vectors of `R S`.

## Main results

* `TauCeti.podError`, `TauCeti.podBasis`: the snapshot projection error and the POD basis.
* `TauCeti.podError_mul_self_eq`: `podError (Rᵀ R) S W = ‖R S − (R W)(R W)ᵀ (R S)‖_F²`.
* `TauCeti.tailSq_le_podError`: the lower bound `∑_{i ≥ N} σᵢ(R S)² ≤ podError (Rᵀ R) S W`, for
  every `W`.
* `TauCeti.isLeast_podError`: **weighted POD**, the least error over `X`-orthonormal `W` is
  `Matrix.tailSq (R * S) N`.
* `TauCeti.podBasis_spec`: for `N` at most the rank of `S`, the POD basis is `X`-orthonormal and
  attains the least error.

## Implementation notes

Since `R (S − W Wᵀ X S) = R S − (R W)(R W)ᵀ (R S)`, the error is a squared Frobenius distance
from `R S` to a matrix of rank at most `N`, so Eckart–Young–Mirsky
(`Matrix.isLeast_rankApproximation_frobenius_sq`) gives the lower bound, for every `W`. For the
attainment, the left singular vectors of `R S` with nonzero singular value extend to an
orthonormal basis `(wⱼ)` of `ℝ^{N_h}`
(`LinearMap.exists_orthonormalBasis_apply_eq_leftSingularVector`); for
`Q = [w₀ | ⋯ | w_{N−1}]` the matrix `Q Qᵀ` fixes the first `N` left singular vectors and
annihilates the others, so `Q Qᵀ (R S)` is the truncated singular value expansion
(`Matrix.mul_eq_truncSVD`), and `W = R⁻¹ Q` is `X`-orthonormal. Below the rank of `S` the POD
basis is this `W`.

The unweighted statement and its proof through Eckart–Young–Mirsky follow
`NASC/ModelReduction/ReducedModels.lean` of B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>).

## References

* A. Quarteroni, A. Manzoni, F. Negri, *Reduced Basis Methods for Partial Differential
  Equations*, Springer, 2016, Propositions 6.1 and 6.2, pp. 125–127.
-/

public section

noncomputable section

open Matrix Module
open scoped InnerProductSpace

namespace TauCeti

variable {Nh ns N : ℕ}

/-- The snapshot projection error `∑ᵢ ‖uᵢ − W Wᵀ X uᵢ‖²_X` of a basis matrix `W` for the snapshot
matrix `S` and the weight `X`, written as the trace of `Dᵀ X D` with `D = S − W Wᵀ X S`. -/
def podError (X : Matrix (Fin Nh) (Fin Nh) ℝ) (S : Matrix (Fin Nh) (Fin ns) ℝ)
    (W : Matrix (Fin Nh) (Fin N) ℝ) : ℝ :=
  ((S - W * Wᵀ * X * S)ᵀ * X * (S - W * Wᵀ * X * S)).trace

/-- The POD basis `R⁻¹ [ζ₀ | ⋯ | ζ_{N−1}]`, from the left singular vectors `ζᵢ` of `R S`. -/
def podBasis (R : Matrix (Fin Nh) (Fin Nh) ℝ) (S : Matrix (Fin Nh) (Fin ns) ℝ) (hN : N ≤ ns) :
    Matrix (Fin Nh) (Fin N) ℝ :=
  Matrix.of fun a i ↦ (R⁻¹ *ᵥ (fun b ↦ (toEuclideanLin (R * S)).leftSingularVector
    ((Fin.castLE hN i).cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) b)) a

open scoped Matrix.Norms.Frobenius in
/-- The weighted snapshot projection error is a squared Frobenius distance:
`podError (Rᵀ R) S W = ‖R S − (R W)(R W)ᵀ (R S)‖_F²`. -/
theorem podError_mul_self_eq (R : Matrix (Fin Nh) (Fin Nh) ℝ) (S : Matrix (Fin Nh) (Fin ns) ℝ)
    (W : Matrix (Fin Nh) (Fin N) ℝ) :
    podError (Rᵀ * R) S W = ‖R * S - (R * W) * (R * W)ᵀ * (R * S)‖ ^ 2 := by
  have hD : R * (S - W * Wᵀ * (Rᵀ * R) * S) = R * S - (R * W) * (R * W)ᵀ * (R * S) := by
    simp only [Matrix.mul_sub, transpose_mul, Matrix.mul_assoc]
  have h := frobenius_norm_sq_eq_trace (R * (S - W * Wᵀ * (Rᵀ * R) * S))ᵀ
  simp only [frobenius_norm_transpose, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, RCLike.ofReal_real_eq_id, id_eq] at h
  rw [podError, ← hD, h, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The lower bound of weighted POD holds for every basis matrix `W`, orthonormal or not: the
snapshot projection error is at least the squared singular-value tail of `R S` from index `N`. -/
theorem tailSq_le_podError (S : Matrix (Fin Nh) (Fin ns) ℝ) (R : Matrix (Fin Nh) (Fin Nh) ℝ)
    (W : Matrix (Fin Nh) (Fin N) ℝ) : tailSq (R * S) N ≤ podError (Rᵀ * R) S W := by
  have hr : ((R * W) * (R * W)ᵀ * (R * S)).rank ≤ N :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (rank_le_width _))
  open scoped Matrix.Norms.Frobenius in
  exact podError_mul_self_eq R S W ▸
    (isLeast_rankApproximation_frobenius_sq (R * S) N).2 ⟨_, hr, rfl⟩

/-- The first `N` vectors of an orthonormal basis of `ℝ^{N_h}` adapted to the left singular
vectors of `A`, as the columns of a matrix `Q`: `Qᵀ Q = 1`, `Q Qᵀ A` is the truncated singular
value expansion, and the columns are the left singular vectors with nonzero singular value. -/
private theorem exists_columns_leftSingularVector (A : Matrix (Fin Nh) (Fin ns) ℝ)
    (hN : N ≤ Nh) :
    ∃ Q : Matrix (Fin Nh) (Fin N) ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ * A = truncSVD A N ∧
      ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin ns)))) (j : Fin N), (i : ℕ) = j →
        (toEuclideanLin A).singularValues i ≠ 0 →
          (fun a ↦ Q a j) = fun a ↦ (toEuclideanLin A).leftSingularVector i a := by
  obtain ⟨w, hw⟩ := (toEuclideanLin A).exists_orthonormalBasis_apply_eq_leftSingularVector
  have hNh : N ≤ finrank ℝ (EuclideanSpace ℝ (Fin Nh)) := by simpa using hN
  let Q : Matrix (Fin Nh) (Fin N) ℝ := Matrix.of fun a j ↦ w (Fin.castLE hNh j) a
  -- `Qᵀ Q` is the Gram matrix of `w₀, …, w_{N−1}`
  have hinner (j j' : Fin (finrank ℝ (EuclideanSpace ℝ (Fin Nh)))) :
      ∑ a, w j a * w j' a = if j = j' then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp w.orthonormal j j', EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext j j'
    simp only [Q, Matrix.mul_apply, transpose_apply, of_apply, hinner, Matrix.one_apply,
      (Fin.castLE_injective hNh).eq_iff]
  · refine mul_eq_truncSVD A _ fun i hσ ↦ ?_
    have hi : (i : ℕ) < finrank ℝ (EuclideanSpace ℝ (Fin Nh)) := by
      have h := (toEuclideanLin A).singularValues_of_finrank_le_right (i := i)
      exact lt_of_not_ge fun h' ↦ hσ (h h')
    rw [← hw i ⟨i, hi⟩ rfl hσ]
    ext a
    simp only [mulVec, dotProduct, Q, Matrix.mul_apply, transpose_apply, of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hinner, mul_ite, mul_one, mul_zero]
    split_ifs with hiN
    · rw [Finset.sum_eq_single ⟨i, hiN⟩ (fun j _ hj ↦ by
        have hne : Fin.castLE hNh j ≠ ⟨i, hi⟩ := fun h ↦ hj (Fin.ext (by
          simpa using congrArg Fin.val h))
        simp only [hne, ↓reduceIte]) (by simp)]
      simp [Fin.castLE]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Fin.castLE hNh j ≠ ⟨i, hi⟩ := fun h ↦ hiN (by
        have h' := congrArg Fin.val h
        simp only [Fin.val_castLE] at h'
        exact h' ▸ j.isLt)
      simp only [hne, ↓reduceIte]
  · intro i j hij hσ
    ext a
    rw [← hw i (Fin.castLE hNh j) hij hσ]
    rfl

/-- **Weighted POD** (Quarteroni–Manzoni–Negri, Proposition 6.2): for `X = Rᵀ R` with `R`
invertible and `N ≤ N_h`, the least snapshot projection error over `X`-orthonormal `W` is the
squared singular-value tail of `R S` from index `N`. -/
theorem isLeast_podError (S : Matrix (Fin Nh) (Fin ns) ℝ) (R : Matrix (Fin Nh) (Fin Nh) ℝ)
    (hR : IsUnit R) (hN : N ≤ Nh) :
    IsLeast {e : ℝ | ∃ W : Matrix (Fin Nh) (Fin N) ℝ, Wᵀ * (Rᵀ * R) * W = 1 ∧
      e = podError (Rᵀ * R) S W} (tailSq (R * S) N) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, hQA, -⟩ := exists_columns_leftSingularVector (R * S) hN
    have hRR : R * R⁻¹ = 1 := mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR)
    refine ⟨R⁻¹ * Q, ?_, ?_⟩
    · rw [transpose_mul, show Qᵀ * R⁻¹ᵀ * (Rᵀ * R) * (R⁻¹ * Q) = Qᵀ * (R * R⁻¹)ᵀ * (R * R⁻¹) * Q
        by simp only [transpose_mul, Matrix.mul_assoc], hRR, transpose_one, Matrix.mul_one,
        Matrix.mul_one, hQ]
    · have hW : R * (R⁻¹ * Q) = Q := by rw [← Matrix.mul_assoc, hRR, Matrix.one_mul]
      open scoped Matrix.Norms.Frobenius in
      rw [podError_mul_self_eq, hW, hQA, frobenius_norm_sub_truncSVD_sq]
  · rintro _ ⟨W, -, rfl⟩
    exact tailSq_le_podError S R W

/-- The POD basis is `X`-orthonormal and attains the least error, for `N` at most the rank
of `S`. -/
theorem podBasis_spec (S : Matrix (Fin Nh) (Fin ns) ℝ) (R : Matrix (Fin Nh) (Fin Nh) ℝ)
    (hR : IsUnit R) (hN : N ≤ S.rank) :
    (podBasis R S (hN.trans (S.rank_le_width)))ᵀ * (Rᵀ * R) *
        podBasis R S (hN.trans (S.rank_le_width)) = 1 ∧
      podError (Rᵀ * R) S (podBasis R S (hN.trans (S.rank_le_width))) = tailSq (R * S) N := by
  have hdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hrank : (R * S).rank = S.rank := rank_mul_eq_right_of_isUnit_det R S hdet
  obtain ⟨Q, hQ, hQA, hcol⟩ := exists_columns_leftSingularVector (R * S)
    (hN.trans (S.rank_le_card_height.trans (Fintype.card_fin Nh).le))
  -- below the rank of `S`, the POD basis is `R⁻¹ Q`
  have hpod : podBasis R S (hN.trans (S.rank_le_width)) = R⁻¹ * Q := by
    ext a j
    have hσ : (toEuclideanLin (R * S)).singularValues j ≠ 0 := by
      rw [Ne, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin, hrank, not_le]
      exact j.isLt.trans_le hN
    rw [podBasis, of_apply, Matrix.mul_apply, ← hcol _ j rfl hσ]
    rfl
  have hRR : R * R⁻¹ = 1 := mul_nonsing_inv R hdet
  rw [hpod]
  refine ⟨?_, ?_⟩
  · rw [transpose_mul, show Qᵀ * R⁻¹ᵀ * (Rᵀ * R) * (R⁻¹ * Q) = Qᵀ * (R * R⁻¹)ᵀ * (R * R⁻¹) * Q
      by simp only [transpose_mul, Matrix.mul_assoc], hRR, transpose_one, Matrix.mul_one,
      Matrix.mul_one, hQ]
  · have hW : R * (R⁻¹ * Q) = Q := by rw [← Matrix.mul_assoc, hRR, Matrix.one_mul]
    open scoped Matrix.Norms.Frobenius in
    rw [podError_mul_self_eq, hW, hQA, frobenius_norm_sub_truncSVD_sq]

end TauCeti
