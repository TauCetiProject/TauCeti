/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Resolvent.RankOne
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# The resolvent identity of a sample covariance matrix

Let `X` be a `p × n` matrix with columns `xₖ = X.col k`, let `S = X Xᴴ / n` be its sample
covariance, and let `Sₖ = sampleCovariance (X.updateCol k 0) = S - n⁻¹ xₖ xₖᴴ` be the
leave-one-out matrix, which depends only on the columns other than `xₖ`. For non-real `z`,
write `R = (S - z • 1)⁻¹`, `Rₖ = (Sₖ - z • 1)⁻¹` and `qₖ = xₖᴴ Rₖ xₖ`. This file proves the exact
finite-dimensional identity

`p + z tr R = n - ∑ₖ (1 + n⁻¹ qₖ)⁻¹`.

It follows by taking the trace of `S R = 1 + z R`, expanding `S` as the average of the rank-one
matrices `xₖ xₖᴴ`, and evaluating each quadratic form `xₖᴴ R xₖ` by the rank-one resolvent update
from `Sₖ`. Each summand is bounded by `|z| / |Im z|`, since `Sₖ` is positive semidefinite.

In terms of the resolvent transform `m(z) = ∫ (x - z)⁻¹ dL_S(x)` of the empirical spectral measure,
the identity reads `p (1 + z m(z)) = n - ∑ₖ (1 + n⁻¹ qₖ)⁻¹`. This is the deterministic input of the
resolvent proof of the Marchenko–Pastur law. When `p / n → y` and each `n⁻¹ qₖ` is close to
`n⁻¹ tr Rₖ`, hence to `y m(z)`, it becomes the self-consistent equation
`y z m² + (z + y - 1) m + 1 = 0`.

The file also bounds the dependence of the resolvent on the data `X`. Since `S R = 1 + z R`, the
operator norm of `R X` is at most a constant depending on `z` times `√n`. So traces `tr (B R)` for
two data matrices differ by at most a constant times `‖B‖ √(p / n)` times the Frobenius norm of the
difference of the data, without any bound on the data.

## Main results

* `Matrix.card_add_mul_trace_inv_sampleCovariance_sub_smul_one`: the identity
  `p + z tr R = n - ∑ₖ (1 + n⁻¹ qₖ)⁻¹`.
* `Matrix.card_mul_one_add_mul_resolventTransform_spectralMeasure_sampleCovariance`: the same
  identity for the resolvent transform of the empirical spectral measure.
* `Matrix.norm_inv_one_add_mul_dotProduct_inv_sampleCovariance_updateCol_sub_smul_one_mulVec_le`:
  each summand has norm at most `|z| / |Im z|`.
* `Matrix.star_col_vecMul_inv_sampleCovariance_sub_smul_one`: the rank-one update in the form
  `xₖᴴ R = (1 + n⁻¹ qₖ)⁻¹ xₖᴴ Rₖ`.
* `Matrix.norm_inv_sampleCovariance_sub_smul_one_mul_sq_le`: the bound
  `‖R X‖² ≤ n (1 + |z| / |Im z|) / |Im z|` for the operator norm.
* `Matrix.norm_trace_mul_inv_sampleCovariance_sub_inv_sampleCovariance_le`: normalized traces of
  resolvents of sample covariances are Lipschitz in the data for the normalized Frobenius norm.

## References

* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), 611–677, §2.2 (proof of Theorem 2.5 by Stieltjes transforms).
* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed.,
  Springer, 2010, §3.3.
-/

public section

noncomputable section

open MeasureTheory

namespace Matrix

variable {𝕜 p n : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]

/-- The row vector `xₖᴴ R` is the multiple `(1 + n⁻¹ xₖᴴ Rₖ xₖ)⁻¹` of `xₖᴴ Rₖ`, where `Rₖ` is the
resolvent of the sample covariance with the `k`-th column removed. -/
theorem star_col_vecMul_inv_sampleCovariance_sub_smul_one (X : Matrix p n 𝕜) (k : n) {z : 𝕜}
    (hz : RCLike.im z ≠ 0) :
    star (X.col k) ᵥ* (sampleCovariance X - z • 1)⁻¹ = (1 + (Fintype.card n : 𝕜)⁻¹ *
      (star (X.col k) ⬝ᵥ ((sampleCovariance (X.updateCol k 0) - z • 1)⁻¹ *ᵥ X.col k)))⁻¹ •
        (star (X.col k) ᵥ* (sampleCovariance (X.updateCol k 0) - z • 1)⁻¹) := by
  have hk := isHermitian_sampleCovariance (X.updateCol k 0)
  have hS : sampleCovariance (X.updateCol k 0) +
      (((Fintype.card n : ℝ)⁻¹ : ℝ) : 𝕜) • vecMulVec (X.col k) (star (X.col k)) =
        sampleCovariance X := by
    rw [← RCLike.real_smul_eq_coe_smul, inv_eq_one_div, sampleCovariance_updateCol_zero_add]
  have h := hk.inv_add_smul_vecMulVec_sub_smul_one (Fintype.card n : ℝ)⁻¹ (X.col k) hz
  have hden := hk.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero
    (Fintype.card n : ℝ)⁻¹ (X.col k) hz
  rw [hS] at h
  simp only [RCLike.ofReal_inv, RCLike.ofReal_natCast] at h hden
  rw [h, vecMul_sub, vecMul_smul, vecMul_vecMulVec]
  generalize star (X.col k) ⬝ᵥ ((sampleCovariance (X.updateCol k 0) - z • 1)⁻¹ *ᵥ X.col k) = q
    at hden ⊢
  generalize star (X.col k) ᵥ* (sampleCovariance (X.updateCol k 0) - z • 1)⁻¹ = v
  generalize (Fintype.card n : 𝕜)⁻¹ = c at hden ⊢
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **Resolvent identity of a sample covariance matrix.** For `S = X Xᴴ / n`, the leave-one-out
matrices `Sₖ = sampleCovariance (X.updateCol k 0)` and non-real `z`,
`p + z tr (S - z • 1)⁻¹ = n - ∑ₖ (1 + n⁻¹ xₖᴴ (Sₖ - z • 1)⁻¹ xₖ)⁻¹`. -/
theorem card_add_mul_trace_inv_sampleCovariance_sub_smul_one (X : Matrix p n 𝕜) {z : 𝕜}
    (hz : RCLike.im z ≠ 0) :
    (Fintype.card p : 𝕜) + z * (sampleCovariance X - z • 1)⁻¹.trace =
      Fintype.card n - ∑ k, (1 + (Fintype.card n : 𝕜)⁻¹ *
        (star (X.col k) ⬝ᵥ ((sampleCovariance (X.updateCol k 0) - z • 1)⁻¹ *ᵥ X.col k)))⁻¹ := by
  set R := (sampleCovariance X - z • 1)⁻¹
  have hR : sampleCovariance X * R = 1 + z • R := by
    have h := mul_nonsing_inv _
      (((isHermitian_sampleCovariance X).isUnit_sub_smul_one_of_im_ne_zero hz).map
        Matrix.detMonoidHom)
    rw [sub_mul, smul_mul_assoc, one_mul] at h
    rw [← h]
    abel
  -- Each column contributes `n⁻¹ xₖᴴ R xₖ`, evaluated by the rank-one update from `Sₖ`.
  have hterm (k : n) : (Fintype.card n : 𝕜)⁻¹ * (star (X.col k) ⬝ᵥ (R *ᵥ X.col k)) =
      1 - (1 + (Fintype.card n : 𝕜)⁻¹ *
        (star (X.col k) ⬝ᵥ ((sampleCovariance (X.updateCol k 0) - z • 1)⁻¹ *ᵥ X.col k)))⁻¹ := by
    have hden := (isHermitian_sampleCovariance
      (X.updateCol k 0)).one_add_mul_dotProduct_inv_sub_smul_one_ne_zero
        (Fintype.card n : ℝ)⁻¹ (X.col k) hz
    simp only [RCLike.ofReal_inv, RCLike.ofReal_natCast] at hden
    rw [dotProduct_mulVec, star_col_vecMul_inv_sampleCovariance_sub_smul_one X k hz,
      smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]
    generalize star (X.col k) ⬝ᵥ ((sampleCovariance (X.updateCol k 0) - z • 1)⁻¹ *ᵥ X.col k) = q
      at hden ⊢
    generalize (Fintype.card n : 𝕜)⁻¹ = c at hden ⊢
    field_simp
    ring
  have h := congrArg trace hR
  rw [trace_sampleCovariance_mul, trace_add, trace_one, trace_smul, smul_eq_mul,
    Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib] at h
  simpa [eq_sub_iff_add_eq] using h.symm

/-- Each summand in the resolvent identity of a sample covariance matrix has norm at most
`|z| / |Im z|`, because the leave-one-out matrix is positive semidefinite. -/
theorem norm_inv_one_add_mul_dotProduct_inv_sampleCovariance_updateCol_sub_smul_one_mulVec_le
    (X : Matrix p n 𝕜) (k : n) {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    ‖(1 + (Fintype.card n : 𝕜)⁻¹ *
        (star (X.col k) ⬝ᵥ ((sampleCovariance (X.updateCol k 0) - z • 1)⁻¹ *ᵥ X.col k)))⁻¹‖ ≤
      ‖z‖ / |RCLike.im z| := by
  simpa using PosSemidef.norm_inv_one_add_mul_dotProduct_inv_sub_smul_one_mulVec_le
    (posSemidef_sampleCovariance (X.updateCol k 0))
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card n))) (X.col k) hz

/-- **Resolvent identity of a sample covariance matrix, transform form.** The resolvent transform
`m` of the empirical spectral measure of `S = X Xᴴ / n` satisfies
`p (1 + z m(z)) = n - ∑ₖ (1 + n⁻¹ xₖᴴ (Sₖ - z • 1)⁻¹ xₖ)⁻¹` at every non-real `z`, where
`Sₖ = sampleCovariance (X.updateCol k 0)`. -/
theorem card_mul_one_add_mul_resolventTransform_spectralMeasure_sampleCovariance [Nonempty p]
    (X : Matrix p n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    (Fintype.card p : ℂ) * (1 + z * resolventTransform
        ((sampleCovariance X).spectralMeasure (isHermitian_sampleCovariance X) : Measure ℝ) z) =
      Fintype.card n - ∑ k, (1 + (Fintype.card n : ℂ)⁻¹ *
        (star (X.col k) ⬝ᵥ ((sampleCovariance (X.updateCol k 0) - z • 1)⁻¹ *ᵥ X.col k)))⁻¹ := by
  have hp : (Fintype.card p : ℂ) ≠ 0 := by simp
  rw [resolventTransform_spectralMeasure _ _
      ((isHermitian_sampleCovariance X).notMem_spectrum_of_im_ne_zero hz),
    normalizedResolventTrace_def,
    ← card_add_mul_trace_inv_sampleCovariance_sub_smul_one X hz]
  field_simp

/-! ### Dependence on the data -/

section Data

open scoped Matrix.Norms.L2Operator

/-- The product of the resolvent of a sample covariance with the data matrix has squared operator
norm at most `n (1 + |z| / |Im z|) / |Im z|`, whatever the size of the data. -/
theorem norm_inv_sampleCovariance_sub_smul_one_mul_sq_le (Y : Matrix p n 𝕜) {z : 𝕜}
    (hz : RCLike.im z ≠ 0) :
    ‖(sampleCovariance Y - z • 1)⁻¹ * Y‖ ^ 2 ≤
      Fintype.card n * ((1 + ‖z‖ * |RCLike.im z|⁻¹) * |RCLike.im z|⁻¹) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim ((sampleCovariance Y - z • 1)⁻¹ * Y) 0]
  have hS := isHermitian_sampleCovariance Y
  set R := (sampleCovariance Y - z • 1)⁻¹ with hR
  have hRn : ‖R‖ ≤ |RCLike.im z|⁻¹ := hS.l2_opNorm_inv_sub_smul_one_le hz
  -- `R Y (R Y)ᴴ = n (R S) Rᴴ` with `R S = 1 + z R`.
  have hRS : R * sampleCovariance Y = 1 + z • R := by
    have h := nonsing_inv_mul _ ((hS.isUnit_sub_smul_one_of_im_ne_zero hz).map detMonoidHom)
    rw [← hR, mul_sub, mul_smul_comm, mul_one] at h
    rw [← h, sub_add_cancel]
  have hYY : Y * Yᴴ = (Fintype.card n : 𝕜) • sampleCovariance Y := by
    rw [sampleCovariance_def, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, RCLike.ofReal_div,
      RCLike.ofReal_one, RCLike.ofReal_natCast, mul_one_div_cancel (by simp), one_smul]
  have h : (R * Y) * (R * Y)ᴴ = (Fintype.card n : 𝕜) • ((1 + z • R) * Rᴴ) := by
    rw [conjTranspose_mul, ← hRS, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hYY, smul_mul_assoc,
      mul_smul_comm, Matrix.mul_assoc]
  rw [sq, ← l2_opNorm_mul_conjTranspose_self, h, norm_smul, RCLike.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _)
    (by positivity))) (by positivity)
  · refine (norm_add_le _ _).trans (add_le_add l2_opNorm_one_le ?_)
    rw [norm_smul]
    gcongr
  · rwa [l2_opNorm_conjTranspose]

omit [DecidableEq n] in
/-- The resolvent identity for two sample covariances, with the difference of the covariances
expanded in the difference of the data. -/
private lemma inv_sampleCovariance_sub_inv_sampleCovariance_eq (Y Y' : Matrix p n 𝕜)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    (sampleCovariance Y - z • 1)⁻¹ - (sampleCovariance Y' - z • 1)⁻¹ =
      -((Fintype.card n : ℝ)⁻¹ •
        ((sampleCovariance Y - z • 1)⁻¹ * ((Y - Y') * Y'ᴴ) * (sampleCovariance Y' - z • 1)⁻¹ +
          (sampleCovariance Y - z • 1)⁻¹ * (Y * (Y - Y')ᴴ) *
            (sampleCovariance Y' - z • 1)⁻¹)) := by
  have hS₀ : sampleCovariance Y' - sampleCovariance Y =
      -((Fintype.card n : ℝ)⁻¹ • ((Y - Y') * Y'ᴴ + Y * (Y - Y')ᴴ)) := by
    rw [sampleCovariance_def, sampleCovariance_def, ← smul_sub, ← smul_neg, one_div,
      conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    congr 1
    abel
  rw [Matrix.inv_sub_inv (iff_of_true
      ((isHermitian_sampleCovariance Y).isUnit_sub_smul_one_of_im_ne_zero hz)
      ((isHermitian_sampleCovariance Y').isUnit_sub_smul_one_of_im_ne_zero hz)),
    sub_sub_sub_cancel_right, hS₀, Matrix.mul_neg, Matrix.neg_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq p] in
/-- The Frobenius norm of a `p × n` matrix is at most `√p` times its operator norm. -/
private lemma sqrt_sum_sum_norm_sq_le {M : Matrix p n 𝕜} {c : ℝ} (hc : 0 ≤ c) (hM : ‖M‖ ≤ c) :
    √(∑ i, ∑ j, ‖M i j‖ ^ 2) ≤ √(Fintype.card p) * c := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (sum_sum_norm_sq_le_card_mul_l2_opNorm_sq M).trans ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  gcongr

/-- The trace pairing of a `p × n` matrix `D` with a product, bounded by the Frobenius norm of `D`
and operator norms of the factors. -/
private lemma norm_trace_mul_conjTranspose_mul_mul_le (D W : Matrix p n 𝕜) (U B : Matrix p p 𝕜)
    {r w : ℝ} (hU : ‖U‖ ≤ r) (hW : ‖W‖ ≤ w) :
    ‖(D * (U * B * W)ᴴ).trace‖ ≤
      √(∑ i, ∑ j, ‖D i j‖ ^ 2) * (√(Fintype.card p) * (r * ‖B‖ * w)) := by
  have hr : 0 ≤ r := (norm_nonneg U).trans hU
  have hw : 0 ≤ w := (norm_nonneg W).trans hW
  refine (norm_trace_mul_le_sqrt_mul_sqrt _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [Finset.sum_comm]
  simp only [conjTranspose_apply, norm_star]
  refine sqrt_sum_sum_norm_sq_le (by positivity) ((l2_opNorm_mul _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans ?_) hW (norm_nonneg _) (by positivity)))
  gcongr

omit [DecidableEq n] in
/-- **Resolvent traces are Lipschitz in the data.** For a test matrix `B`, the traces `tr (B R)` for
the sample covariances of `Y` and `Y'` differ by at most a constant depending on `z` times
`‖B‖ √(p / n) ‖Y - Y'‖_F`. No bound on `Y` or `Y'` is needed. -/
theorem norm_trace_mul_inv_sampleCovariance_sub_inv_sampleCovariance_le (Y Y' : Matrix p n 𝕜)
    (B : Matrix p p 𝕜) {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    ‖(B * ((sampleCovariance Y - z • 1)⁻¹ - (sampleCovariance Y' - z • 1)⁻¹)).trace‖ ≤
      2 * √((1 + ‖z‖ * |RCLike.im z|⁻¹) * |RCLike.im z|⁻¹) * |RCLike.im z|⁻¹ * ‖B‖ *
        √(Fintype.card p / Fintype.card n) * √(∑ i, ∑ j, ‖Y i j - Y' i j‖ ^ 2) := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim Y Y']
  have hn : (0 : ℝ) < Fintype.card n := by positivity
  have hz' : RCLike.im ((starRingEnd 𝕜) z) ≠ 0 := by simpa using hz
  set K := (1 + ‖z‖ * |RCLike.im z|⁻¹) * |RCLike.im z|⁻¹ with hK
  set F := √(∑ i, ∑ j, ‖Y i j - Y' i j‖ ^ 2)
  have hS' := isHermitian_sampleCovariance Y'
  set R := (sampleCovariance Y - z • 1)⁻¹ with hR
  set R' := (sampleCovariance Y' - z • 1)⁻¹ with hR'
  have hRn : ‖R‖ ≤ |RCLike.im z|⁻¹ :=
    (isHermitian_sampleCovariance Y).l2_opNorm_inv_sub_smul_one_le hz
  have hRn' : ‖R'‖ ≤ |RCLike.im z|⁻¹ := hS'.l2_opNorm_inv_sub_smul_one_le hz
  have hRY {w : 𝕜} (hw : RCLike.im w ≠ 0)
      (hwz : (1 + ‖w‖ * |RCLike.im w|⁻¹) * |RCLike.im w|⁻¹ = K)
      (W : Matrix p n 𝕜) : ‖(sampleCovariance W - w • 1)⁻¹ * W‖ ≤ √(Fintype.card n * K) :=
    Real.le_sqrt_of_sq_le (hwz ▸ norm_inv_sampleCovariance_sub_smul_one_mul_sq_le W hw)
  have h₁ : ‖(B * (R * ((Y - Y') * Y'ᴴ) * R')).trace‖ ≤
      F * (√(Fintype.card p) * (|RCLike.im z|⁻¹ * ‖B‖ * √(Fintype.card n * K))) := by
    have he : (B * (R * ((Y - Y') * Y'ᴴ) * R')).trace =
        ((Y - Y') * (Rᴴ * Bᴴ * (R'ᴴ * Y'))ᴴ).trace := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [he, ← l2_opNorm_conjTranspose B]
    refine norm_trace_mul_conjTranspose_mul_mul_le _ _ _ _ (by rwa [l2_opNorm_conjTranspose]) ?_
    rw [hR', hS'.conjTranspose_inv_sub_smul_one]
    exact hRY hz' (by simp [hK]) Y'
  have h₂ : ‖(B * (R * (Y * (Y - Y')ᴴ) * R')).trace‖ ≤
      F * (√(Fintype.card p) * (|RCLike.im z|⁻¹ * ‖B‖ * √(Fintype.card n * K))) := by
    have he : (B * (R * (Y * (Y - Y')ᴴ) * R')).trace =
        star ((Y - Y') * (R' * B * (R * Y))ᴴ).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        ← Matrix.mul_assoc B, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [he, norm_star]
    exact norm_trace_mul_conjTranspose_mul_mul_le _ _ _ _ hRn' (hRY hz hK.symm Y)
  rw [hR, hR', inv_sampleCovariance_sub_inv_sampleCovariance_eq Y Y' hz, Matrix.mul_neg, trace_neg,
    norm_neg, mul_smul_comm, trace_smul, norm_smul, Matrix.mul_add, trace_add, norm_inv,
    RCLike.norm_natCast, inv_mul_le_iff₀ hn]
  refine ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq ?_
  rw [Real.sqrt_mul hn.le, Real.sqrt_div (Nat.cast_nonneg _)]
  have hsq := Real.mul_self_sqrt hn.le
  have hs0 : √(Fintype.card n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  field_simp
  linear_combination (2 * F * √(Fintype.card p) * ‖B‖ * √K) * hsq

end Data

end Matrix
