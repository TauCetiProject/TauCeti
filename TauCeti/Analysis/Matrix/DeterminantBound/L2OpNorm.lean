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

/-!
# The determinant and the `ℓ²` operator norm

The determinant of a square matrix over `𝕜` has norm at most the `|n|`-th power of its `ℓ²`
operator norm: by Hadamard's inequality it is at most the product of the Euclidean norms of the
rows, and each row has Euclidean norm at most the operator norm. In positive dimension, one
operator-norm factor can be replaced by the least singular value. Hadamard's inequality also
bounds the variation of the determinant and its squared norm. A positive lower bound on the
determinant norm also gives an upper bound on the inverse operator norm, through its expression
as the reciprocal of the least singular value (`Matrix.l2_opNorm_inv_eq_inv_minimalStretch`).

## Main results

* `Matrix.norm_det_le_l2_opNorm_pow`: `‖det A‖ ≤ ‖A‖ ^ |n|` for the scoped `ℓ²` operator norm.
* `Matrix.l2_opNorm_inv_le_of_le_norm_det`: an inverse norm bound in terms of the determinant
  norm.
* `Matrix.norm_det_sub_le_l2_opNorm` and `Matrix.abs_norm_det_sq_sub_le_l2_opNorm`: perturbation
  bounds for the determinant and its squared norm in the scoped `ℓ²` operator norm.
* `Matrix.norm_det_le_one_add_pow`, `Matrix.one_sub_pow_le_norm_det`, `Matrix.norm_det_mem_Icc`:
  if `‖M - 1‖ ≤ η`, then `‖det M‖ ≤ (1 + η) ^ |n|`, and if also `η ≤ 1`, then
  `(1 - η) ^ |n| ≤ ‖det M‖`.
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
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  have hx : ‖1 - M‖ ≤ η := by rwa [norm_sub_rev]
  -- For `‖1 - M‖ < 1`, `M⁻¹` is the geometric series in `1 - M`, of norm at most
  -- `(1 - ‖1 - M‖)⁻¹`; bound its determinant by `Matrix.norm_det_le_l2_opNorm_pow`.
  rcases (hx.trans hη).lt_or_eq with hx1 | hx1
  · have hinv := geom_series_mul_neg (1 - M) hx1
    rw [sub_sub_cancel] at hinv
    have hN : ‖∑' i, (1 - M) ^ i‖ ≤ (1 - ‖1 - M‖)⁻¹ :=
      (tsum_geometric_le_of_norm_lt_one (1 - M) hx1).trans
        (by linarith [l2_opNorm_one_le (n := n) (𝕜 := 𝕜)])
    have hpos : 0 < 1 - ‖1 - M‖ := by linarith
    have h1 : ‖(∑' i, (1 - M) ^ i).det‖ * ‖M.det‖ = 1 := by
      rw [← norm_mul, ← det_mul, hinv, det_one, norm_one]
    calc (1 - η) ^ Fintype.card n ≤ (1 - ‖1 - M‖) ^ Fintype.card n :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = (1 - ‖1 - M‖) ^ Fintype.card n * (‖(∑' i, (1 - M) ^ i).det‖ * ‖M.det‖) := by
          rw [h1, mul_one]
      _ ≤ (1 - ‖1 - M‖) ^ Fintype.card n * ((1 - ‖1 - M‖)⁻¹ ^ Fintype.card n * ‖M.det‖) := by
          gcongr
          exact (norm_det_le_l2_opNorm_pow _).trans (pow_le_pow_left₀ (norm_nonneg _) hN _)
      _ = ‖M.det‖ := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
  · rw [show η = 1 by linarith, sub_self, zero_pow Fintype.card_ne_zero]
    exact norm_nonneg _

/-- **Determinants near the identity.** If `‖M - 1‖ ≤ η ≤ 1` in the `ℓ²` operator norm, then
`‖det M‖` lies between `(1 - η) ^ n` and `(1 + η) ^ n`, where `n` is the size of `M`. -/
theorem norm_det_mem_Icc {M : Matrix n n 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η) (hη : η ≤ 1) :
    ‖M.det‖ ∈ Set.Icc ((1 - η) ^ Fintype.card n) ((1 + η) ^ Fintype.card n) :=
  ⟨one_sub_pow_le_norm_det hM hη, norm_det_le_one_add_pow hM⟩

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

end Matrix
