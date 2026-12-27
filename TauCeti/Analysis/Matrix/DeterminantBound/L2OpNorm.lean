/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.ConditionNumber
import TauCeti.Analysis.Matrix.EckartYoung
import TauCeti.Analysis.Matrix.SingularValues

/-!
# The determinant and the `ℓ²` operator norm

The determinant of a square matrix over `𝕜` has norm at most the `|n|`-th power of its `ℓ²`
operator norm: by Hadamard's inequality it is at most the product of the Euclidean norms of the
rows, and each row has Euclidean norm at most the operator norm. In positive dimension, one
operator-norm factor can be replaced by the least singular value. If `A` lies within `ε` of a
matrix of rank at most `k`, then `|n| - k` factors can be replaced by `ε`: the singular values
from index `k` on are at most `ε` by the Eckart–Young theorem. Hadamard's inequality also
bounds the variation of the determinant and its squared norm. A positive lower bound on the
determinant norm also gives an upper bound on the inverse operator norm, through its expression
as the reciprocal of the least singular value (`Matrix.l2_opNorm_inv_eq_inv_minimalStretch`).

## Main results

* `Matrix.norm_det_le_l2_opNorm_pow`: `‖det A‖ ≤ ‖A‖ ^ |n|` for the scoped `ℓ²` operator norm.
* `Matrix.norm_det_le_l2_opNorm_pow_mul_l2_opNorm_sub_pow`:
  `‖det A‖ ≤ ‖A‖ ^ k * ‖A - Z‖ ^ (|n| - k)` when `Z` has rank at most `k ≤ |n|`. So a matrix with
  `‖det A‖ ≥ 1`, such as an integral matrix with nonzero determinant, cannot lie close to a matrix
  of low rank unless `‖A‖` is large.
* `Matrix.l2_opNorm_inv_le_of_le_norm_det`: an inverse norm bound in terms of the determinant
  norm.
* `Matrix.norm_det_sub_le_l2_opNorm` and `Matrix.abs_norm_det_sq_sub_le_l2_opNorm`: perturbation
  bounds for the determinant and its squared norm in the scoped `ℓ²` operator norm.
* `Matrix.norm_det_le_one_add_pow`, `Matrix.one_sub_pow_le_norm_det`: if `‖M - 1‖ ≤ η`, then
  `‖det M‖ ≤ (1 + η) ^ |n|`, and if also `η ≤ 1`, then `(1 - η) ^ |n| ≤ ‖det M‖`.
* `Matrix.norm_det_sub_one_le`: if `‖M - 1‖ ≤ η`, then
  `‖det M - 1‖ ≤ |n| * (1 + η) ^ (|n| - 1) * η`.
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

/-- Given a positive lower bound `d` on the determinant norm, the inverse Euclidean operator
norm is at most `‖A‖ ^ (card n - 1) / d`. -/
theorem l2_opNorm_inv_le_of_le_norm_det (A : Matrix n n 𝕜) {d : ℝ} (hd : 0 < d)
    (hdet : d ≤ ‖A.det‖) : ‖A⁻¹‖ ≤ ‖A‖ ^ (Fintype.card n - 1) / d := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [norm_of_subsingleton A⁻¹]
    positivity
  have hcard := Fintype.card_pos_iff.mpr hn
  have hpow : 0 < ‖A‖ ^ (Fintype.card n - 1) := by
    have hnorm : 0 < ‖A‖ := norm_pos_iff.mpr fun h ↦ (norm_pos_iff.mp (hd.trans_le hdet))
      (by simp [h])
    positivity
  have hstretch : d / ‖A‖ ^ (Fintype.card n - 1) ≤ A.toEuclideanLin.minimalStretch := by
    simpa only [LinearMap.minimalStretch_def, finrank_euclideanSpace] using
      A.div_le_singularValues_card_sub_one_of_le_norm_det hcard hdet le_rfl
  have hpos := div_pos hd hpow
  rw [← inv_div]
  exact A.l2_opNorm_inv_eq_inv_minimalStretch.le.trans
    ((inv_le_inv₀ (hpos.trans_le hstretch) hpos).2 hstretch)

/-- The determinant changes by at most `card n * R^(card n - 1)` times the Euclidean operator
norm of the perturbation, where `R` is the larger of the two matrix norms. -/
theorem norm_det_sub_le_l2_opNorm (A B : Matrix n n 𝕜) :
    ‖A.det - B.det‖ ≤ (Fintype.card n : ℝ) * (max ‖A‖ ‖B‖) ^ (Fintype.card n - 1) * ‖A - B‖ := by
  let rows (X : Matrix n n 𝕜) : n → EuclideanSpace 𝕜 n := fun i ↦ WithLp.toLp 2 (X i)
  have hrows (X : Matrix n n 𝕜) : ‖rows X‖ ≤ ‖X‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr fun i ↦ ?_
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (norm_nonneg X)]
    exact sum_norm_sq_le_l2_opNorm_sq X i
  have hd : rows A - rows B = rows (A - B) := by
    funext i
    simp only [rows, Pi.sub_apply, ← WithLp.toLp_sub]
    congr 1
  let b := (EuclideanSpace.basisFun n 𝕜).toBasis
  have h := b.det.norm_image_sub_le_of_bound zero_le_one
    (fun v ↦ by simpa only [one_mul] using (EuclideanSpace.basisFun n 𝕜).norm_det_le_prod_norm v)
    (rows A) (rows B)
  have hdet (X : Matrix n n 𝕜) : b.det (rows X) = X.det := basisFun_toBasis_det_toLp X
  rw [hdet A, hdet B, one_mul, hd] at h
  exact h.trans (by gcongr <;> apply hrows)

/-- The squared norm of the determinant is Lipschitz on the Euclidean operator-norm ball of
radius `R`, with constant `2 * card n * R^(card n - 1) * R^card n`. -/
theorem abs_norm_det_sq_sub_le_l2_opNorm {A B : Matrix n n 𝕜} {R : ℝ}
    (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) :
    |‖A.det‖ ^ 2 - ‖B.det‖ ^ 2| ≤
      2 * (Fintype.card n : ℝ) * R ^ (Fintype.card n - 1) * R ^ Fintype.card n * ‖A - B‖ := by
  have hR := (norm_nonneg A).trans hA
  have hdet (X : Matrix n n 𝕜) (hX : ‖X‖ ≤ R) : ‖X.det‖ ≤ R ^ Fintype.card n :=
    X.norm_det_le_l2_opNorm_pow.trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
  calc
    _ ≤ |‖A.det‖ - ‖B.det‖| * 2 * max ‖A.det‖ ‖B.det‖ := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, abs_norm] using
        abs_pow_sub_pow_le ‖A.det‖ ‖B.det‖ 2
    _ ≤ ((Fintype.card n : ℝ) * R ^ (Fintype.card n - 1) * ‖A - B‖) * 2 * R ^ Fintype.card n := by
      gcongr
      · exact (abs_norm_sub_norm_le _ _).trans ((norm_det_sub_le_l2_opNorm A B).trans
          (by gcongr; exact max_le hA hB))
      · exact max_le (hdet A hA) (hdet B hB)
    _ = _ := by ring

/-- **Determinants near the identity, from above.** If `‖M - 1‖ ≤ η` in the `ℓ²` operator norm,
then `‖det M‖ ≤ (1 + η) ^ n`, where `n` is the size of `M`. -/
theorem norm_det_le_one_add_pow {M : Matrix n n 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η) :
    ‖M.det‖ ≤ (1 + η) ^ Fintype.card n :=
  M.norm_det_le_l2_opNorm_pow.trans (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_norm_add_norm_sub' M 1).trans (add_le_add l2_opNorm_one_le hM)) _)

/-- **Determinants near the identity, from below.** If `‖M - 1‖ ≤ η ≤ 1` in the `ℓ²` operator
norm, then `(1 - η) ^ n ≤ ‖det M‖`, where `n` is the size of `M`. -/
theorem one_sub_pow_le_norm_det {M : Matrix n n 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η) (hη : η ≤ 1) :
    (1 - η) ^ Fintype.card n ≤ ‖M.det‖ := by
  -- `M` stretches every vector by at least `1 - η`, since `u = M u + (1 - M) u`.
  have hu (u : EuclideanSpace 𝕜 n) : (1 - η) * ‖u‖ ≤ ‖M.toEuclideanLin u‖ := by
    have h1 := l2_opNorm_mulVec (1 - M) u.ofLp
    have h2 : M.toEuclideanLin u + WithLp.toLp 2 ((1 - M) *ᵥ u.ofLp) = u := by
      ext i; simp [sub_mulVec]
    rw [WithLp.toLp_ofLp, norm_sub_rev] at h1
    have h3 := norm_add_le (M.toEuclideanLin u) (WithLp.toLp 2 ((1 - M) *ᵥ u.ofLp))
    rw [h2] at h3
    nlinarith [mul_le_mul_of_nonneg_right hM (norm_nonneg u)]
  rw [← LinearMap.det_toLpLin 2 M, ← LinearMap.normDet_eq_norm_det]
  simpa only [finrank_euclideanSpace] using
    M.toEuclideanLin.pow_finrank_le_normDet_of_mul_norm_le (sub_nonneg.2 hη) hu

/-- **The determinant is near `1` near the identity.** If `‖M - 1‖ ≤ η` in the `ℓ²` operator norm,
then `‖det M - 1‖ ≤ n * (1 + η) ^ (n - 1) * η`, where `n` is the size of `M`. -/
theorem norm_det_sub_one_le {M : Matrix n n 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η) :
    ‖M.det - 1‖ ≤ Fintype.card n * (1 + η) ^ (Fintype.card n - 1) * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hM
  have hmax : max ‖M‖ ‖(1 : Matrix n n 𝕜)‖ ≤ 1 + η :=
    max_le ((norm_le_norm_add_norm_sub' M 1).trans (add_le_add l2_opNorm_one_le hM))
      (l2_opNorm_one_le.trans (by linarith))
  have h := norm_det_sub_le_l2_opNorm M 1
  rw [det_one] at h
  exact h.trans (by gcongr)

/-- **The determinant near a matrix of low rank.** If `Z` has rank at most `k ≤ |n|`, then
`‖det A‖ ≤ ‖A‖ ^ k * ‖A - Z‖ ^ (|n| - k)` in the `ℓ²` operator norm. For `k = |n|` this is
`Matrix.norm_det_le_l2_opNorm_pow`. -/
theorem norm_det_le_l2_opNorm_pow_mul_l2_opNorm_sub_pow (A Z : Matrix n n 𝕜) {k : ℕ}
    (hZ : Z.rank ≤ k) (hk : k ≤ Fintype.card n) :
    ‖A.det‖ ≤ ‖A‖ ^ k * ‖A - Z‖ ^ (Fintype.card n - k) := by
  set σ := (toEuclideanLin A).singularValues
  have hσ (i : ℕ) : 0 ≤ σ i := LinearMap.singularValues_nonneg _ i
  rw [norm_det_eq_prod_singularValues, Fin.prod_univ_eq_prod_range σ,
    ← Finset.prod_range_mul_prod_Ico σ hk]
  have hhead : ∏ i ∈ Finset.range k, σ i ≤ ‖A‖ ^ k := by
    rw [l2_opNorm_eq_singularValues_zero]
    exact (toEuclideanLin A).prod_range_singularValues_le_pow k
  have htail : ∏ i ∈ Finset.Ico k (Fintype.card n), σ i ≤ ‖A - Z‖ ^ (Fintype.card n - k) := calc
    _ ≤ ∏ _i ∈ Finset.Ico k (Fintype.card n), ‖A - Z‖ :=
      Finset.prod_le_prod₀ (fun i _ ↦ hσ i) fun i hi ↦
        ((toEuclideanLin A).singularValues_antitone (Finset.mem_Ico.mp hi).1).trans
          ((isLeast_rankApproximation_l2 A k).2 ⟨Z, hZ, rfl⟩)
    _ = _ := by rw [Finset.prod_const, Nat.card_Ico]
  exact mul_le_mul hhead htail (Finset.prod_nonneg fun i _ ↦ hσ i)
    (pow_nonneg (norm_nonneg A) k)

end Matrix
