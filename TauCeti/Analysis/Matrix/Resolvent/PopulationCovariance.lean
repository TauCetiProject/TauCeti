/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Resolvent.RankBound
public import TauCeti.Analysis.Matrix.SampleCovariance.SelfConsistency
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.Analysis.Matrix.Resolvent.Companion

/-!
# The resolvent of a sample covariance matrix with a population covariance

Let `Y` be a `p × n` data matrix with columns `yₖ`, let `S = Y Yᴴ / n` be its sample covariance and
`R = (S - z • 1)⁻¹` its resolvent at a non-real `z`. If the columns are independent with population
covariance `T`, then `R` is close to the matrix `Q = (-z • (1 + s • T))⁻¹`, where `s` is the
*companion transform* of `S`, the normalized resolvent trace of `Yᴴ Y / n`. This file proves the
deterministic part of that statement, an identity for `tr (B (R - Q))` with an explicit bound.

Let `Sₖ` be the leave-one-out matrix, `Rₖ = (Sₖ - z • 1)⁻¹` and `C = B Q`. Then
`tr (B (R - Q)) - z (s_Y - s) tr (T R C)` is a sum over the columns of the errors
`n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))`, with weights of modulus at most `|z| / |Im z|`, up to a rank-one
term of order `1 / n`. Here `s` is an arbitrary parameter, so `C` can be kept deterministic, and
independent of `yₖ`, while `s_Y` is random.

## Main definitions

* `Matrix.companionTransform Y z`: the companion transform `s_Y(z)`.
* `Matrix.covarianceEquivalent T s z`: the matrix `(-z • (1 + s • T))⁻¹`.
* `Matrix.populationCovarianceColumnError T Y C z`: the column errors
  `k ↦ n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))`.

## Main results

* `Matrix.trace_mul_inv_sampleCovariance_sub_smul_one_sub_covarianceEquivalent`: the exact
  identity for `tr (B (R - Q))`.
* `Matrix.norm_trace_mul_inv_sampleCovariance_sub_covarianceEquivalent_sub_le`: its error bound, and
  `Matrix.norm_trace_mul_inv_sampleCovariance_sub_covarianceEquivalent_le`: the resulting
  quantitative deterministic equivalent.
* `Matrix.normalizedTrace_covarianceEquivalent`: the normalized trace of `Q` as an integral against
  the spectral measure of `T`.
* `Matrix.norm_covarianceEquivalent_le`: `‖Q‖ ≤ 1 / Im z` for positive semidefinite `T`, `Im z > 0`
  and `0 ≤ Im (z s)`.
* `Matrix.norm_trace_mul_inv_sampleCovariance_sub_inv_sampleCovariance_le`: normalized traces of
  resolvents of sample covariances are Lipschitz in the data for the normalized Frobenius norm.

## References

* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), 611–677, §3.1.
* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed.,
  Springer, 2010, Chapter 4.
-/

public section

noncomputable section

namespace Matrix

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The Cauchy–Schwarz inequality for the trace pairing, with the Frobenius norms written out. -/
private lemma norm_trace_mul_le_sqrt_mul_sqrt {p n : Type*} [Fintype p] [Fintype n]
    (A : Matrix p n ℂ) (B : Matrix n p ℂ) :
    ‖(A * B).trace‖ ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) * √(∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  simpa only [← frobenius_norm_sq_eq_sum_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    norm_trace_mul_le_frobenius_norm_mul A B

end Frobenius

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {p n : Type*} [Fintype p] [DecidableEq p] [Fintype n]

/-! ### The companion transform -/

/-- The *companion transform* `(tr (S - z • 1)⁻¹ - (n - p) z⁻¹) / n` of the sample covariance
`S = Y Yᴴ / n` of a `p × n` matrix `Y`. For non-real `z` it is the normalized resolvent trace of
the `n × n` matrix `Yᴴ Y / n`. -/
def companionTransform (Y : Matrix p n ℂ) (z : ℂ) : ℂ :=
  (Fintype.card n : ℂ)⁻¹ * ((sampleCovariance Y - z • 1)⁻¹.trace -
    ((Fintype.card n : ℂ) - Fintype.card p) * z⁻¹)

/-- The defining formula of `Matrix.companionTransform`. -/
theorem companionTransform_def (Y : Matrix p n ℂ) (z : ℂ) :
    companionTransform Y z = (Fintype.card n : ℂ)⁻¹ * ((sampleCovariance Y - z • 1)⁻¹.trace -
      ((Fintype.card n : ℂ) - Fintype.card p) * z⁻¹) :=
  (rfl)

/-- The companion transform in terms of the resolvent transform `m` of the empirical spectral
measure of the sample covariance: `s = y m(z) - (1 - y) z⁻¹` with `y = p / n`. -/
theorem companionTransform_eq_resolventTransform [Nonempty p] [Nonempty n] (Y : Matrix p n ℂ)
    {z : ℂ} (hz : z.im ≠ 0) :
    companionTransform Y z = (Fintype.card p : ℂ) / Fintype.card n *
        MeasureTheory.resolventTransform ((sampleCovariance Y).spectralMeasure
          (isHermitian_sampleCovariance Y) : MeasureTheory.Measure ℝ) z -
      (1 - (Fintype.card p : ℂ) / Fintype.card n) * z⁻¹ := by
  have hp : (Fintype.card p : ℂ) ≠ 0 := by simp
  have hn : (Fintype.card n : ℂ) ≠ 0 := by simp
  rw [companionTransform_def, resolventTransform_spectralMeasure _ _
    ((isHermitian_sampleCovariance Y).notMem_spectrum_of_im_ne_zero hz),
    normalizedResolventTrace_def]
  field_simp

section LeaveOneOut

variable [DecidableEq n]

/-- `-z s_Y(z)` is the average of the leave-one-out weights `(1 + n⁻¹ yₖᴴ Rₖ yₖ)⁻¹`. -/
theorem card_mul_mul_companionTransform (Y : Matrix p n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    (Fintype.card n : ℂ) * (z * companionTransform Y z) =
      -∑ k, (1 + (Fintype.card n : ℂ)⁻¹ * (star (Y.col k) ⬝ᵥ
        ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ *ᵥ Y.col k)))⁻¹ := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  have hn : (Fintype.card n : ℂ) ≠ 0 := by simp
  have h := card_add_mul_trace_inv_sampleCovariance_sub_smul_one Y hz
  rw [companionTransform_def]
  generalize ∑ k, (1 + (Fintype.card n : ℂ)⁻¹ * (star (Y.col k) ⬝ᵥ
    ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ *ᵥ Y.col k)))⁻¹ = u at h ⊢
  field_simp
  linear_combination h

omit [DecidableEq n] in
/-- For non-real `z` the companion transform has modulus at most `1 / |Im z|`. -/
theorem norm_companionTransform_le (Y : Matrix p n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖companionTransform Y z‖ ≤ |z.im|⁻¹ := by
  classical
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h ↦ hz (by simp [h])
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [companionTransform_def]
  have hn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (Fintype.card n : ℝ) * (‖z‖ * ‖companionTransform Y z‖) ≤
      Fintype.card n * (‖z‖ / |z.im|) := by
    calc _ = ‖(Fintype.card n : ℂ) * (z * companionTransform Y z)‖ := by simp
      _ ≤ ∑ _k : n, ‖z‖ / |z.im| := by
        rw [card_mul_mul_companionTransform Y hz, norm_neg]
        exact norm_sum_le_of_le _ fun k _ ↦
          norm_inv_one_add_mul_dotProduct_inv_sampleCovariance_updateCol_sub_smul_one_mulVec_le
            Y k hz
      _ = _ := by simp
  rw [div_eq_mul_inv] at h
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h hn) hz0

end LeaveOneOut

/-- For `Im z > 0` the companion transform lies in the closed upper half-plane. -/
theorem im_companionTransform_nonneg (Y : Matrix p n ℂ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (companionTransform Y z).im := by
  classical
  have hinv : 0 ≤ (-z⁻¹).im := by
    simpa [Complex.inv_im, neg_div] using div_nonneg hz.le (Complex.normSq_nonneg z)
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [companionTransform_def]
  rcases isEmpty_or_nonempty p with hp | hp
  · simpa [companionTransform_def] using hinv
  have h := resolventTransform_spectralMeasure_sampleCovariance_companion Y z
  dsimp only at h
  rw [companionTransform_eq_resolventTransform Y hz.ne', ← h]
  exact (MeasureTheory.im_resolventTransform_pos (MeasureTheory.IsProbabilityMeasure.ne_zero _)
    hz).le

/-- For `Im z > 0` the product `z s_Y(z)` lies in the closed upper half-plane, since the sample
covariance is positive semidefinite. -/
theorem im_mul_companionTransform_nonneg (Y : Matrix p n ℂ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * companionTransform Y z).im := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [companionTransform_def]
  have hS := posSemidef_sampleCovariance Y
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h : z * companionTransform Y z = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) *
      (∑ j, z * ((hS.isHermitian.eigenvalues j : ℂ) - z)⁻¹ -
        ((Fintype.card n - Fintype.card p : ℝ) : ℂ)) := by
    rw [companionTransform_def, hS.isHermitian.trace_inv_sub_smul_one
      (hS.isHermitian.notMem_spectrum_of_im_ne_zero hz.ne'), ← Finset.mul_sum]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    push_cast
    field_simp
  rw [h, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  -- `Im (z / (λ - z)) = λ Im z / |λ - z|²`.
  have him : (z * ((hS.isHermitian.eigenvalues j : ℂ) - z)⁻¹).im =
      hS.isHermitian.eigenvalues j * z.im /
        Complex.normSq ((hS.isHermitian.eigenvalues j : ℂ) - z) := by
    simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [him]
  exact div_nonneg (mul_nonneg (hS.eigenvalues_nonneg j) hz.le) (Complex.normSq_nonneg _)

/-! ### The deterministic equivalent -/

/-- The matrix `(-z • (1 + s • T))⁻¹`. When `T` is the population covariance and `s` solves the
limiting equation of the companion transform, it is the deterministic equivalent of the resolvent
of the sample covariance. -/
def covarianceEquivalent (T : Matrix p p ℂ) (s z : ℂ) : Matrix p p ℂ :=
  (-z • (1 + s • T))⁻¹

/-- The defining formula of `Matrix.covarianceEquivalent`. -/
theorem covarianceEquivalent_def (T : Matrix p p ℂ) (s z : ℂ) :
    covarianceEquivalent T s z = (-z • (1 + s • T))⁻¹ :=
  (rfl)

variable {T : Matrix p p ℂ} {s s' z : ℂ}

private lemma ne_zero_of_im_pos (hz : 0 < z.im) : z ≠ 0 := fun h ↦ by simp [h] at hz

/-- The spectral form of `-z • (1 + s • T)` for a Hermitian matrix `T`. -/
private lemma neg_smul_one_add_smul_eq (hT : T.IsHermitian) (s z : ℂ) :
    -z • (1 + s • T) = Unitary.conjStarAlgAut ℂ _ hT.eigenvectorUnitary
      (diagonal fun j ↦ -z * (1 + hT.eigenvalues j * s)) := by
  have h : (diagonal fun j ↦ -z * (1 + hT.eigenvalues j * s)) =
      -z • (1 + s • diagonal (RCLike.ofReal ∘ hT.eigenvalues)) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add, ← diagonal_smul]
    simp [mul_comm s]
  rw [h, map_smul, map_add, map_smul, map_one, ← hT.spectral_theorem]

/-- For positive semidefinite `T`, `Im z > 0` and `0 ≤ Im (z s)`, the matrix `-z • (1 + s • T)` is
invertible. -/
theorem PosSemidef.isUnit_neg_smul_one_add_smul (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) : IsUnit (-z • (1 + s • T)) := by
  rw [neg_smul_one_add_smul_eq hT.isHermitian]
  refine IsUnit.map _ ((isUnit_iff_isUnit_det _).2 ?_)
  rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ mul_ne_zero (neg_ne_zero.2 (ne_zero_of_im_pos hz))
    (Complex.one_add_ofReal_mul_ne_zero hz hs (hT.eigenvalues_nonneg j))

/-- For positive semidefinite `T`, `Im z > 0` and `0 ≤ Im (z s)`, the deterministic equivalent
`(-z • (1 + s • T))⁻¹` is conjugate to a diagonal matrix. -/
private lemma covarianceEquivalent_eq (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) :
    covarianceEquivalent T s z = Unitary.conjStarAlgAut ℂ _ hT.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ (-z * (1 + hT.isHermitian.eigenvalues j * s))⁻¹) := by
  rw [covarianceEquivalent_def, neg_smul_one_add_smul_eq hT.isHermitian]
  refine inv_eq_right_inv ?_
  rw [← map_mul, diagonal_mul_diagonal, ← map_one (Unitary.conjStarAlgAut ℂ _
    hT.isHermitian.eigenvectorUnitary), ← diagonal_one]
  congr 2
  ext j
  exact mul_inv_cancel₀ (mul_ne_zero (neg_ne_zero.2 (ne_zero_of_im_pos hz))
    (Complex.one_add_ofReal_mul_ne_zero hz hs (hT.eigenvalues_nonneg j)))

/-- For positive semidefinite `T`, `Im z > 0` and `0 ≤ Im (z s)`, the deterministic equivalent
`(-z • (1 + s • T))⁻¹` has Euclidean operator norm at most `1 / Im z`. -/
theorem norm_covarianceEquivalent_le (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) : ‖covarianceEquivalent T s z‖ ≤ z.im⁻¹ := by
  rw [covarianceEquivalent_eq hT hz hs, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  have hz0 := norm_pos_iff.2 (ne_zero_of_im_pos hz)
  rw [mul_inv, norm_mul, norm_inv, norm_neg, inv_mul_le_iff₀ hz0, ← div_eq_mul_inv]
  exact Complex.norm_inv_one_add_ofReal_mul_le hz hs (hT.eigenvalues_nonneg j)

/-- The normalized trace of the deterministic equivalent `(-z • (1 + s • T))⁻¹` is `-z⁻¹` times the
integral of `(1 + t s)⁻¹` against the empirical spectral measure of `T`. -/
theorem normalizedTrace_covarianceEquivalent [Nonempty p] (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) :
    (Fintype.card p : ℂ)⁻¹ * (covarianceEquivalent T s z).trace =
      -z⁻¹ * ∫ t, (1 + (t : ℂ) * s)⁻¹
        ∂(T.spectralMeasure hT.isHermitian : MeasureTheory.Measure ℝ) := by
  rw [covarianceEquivalent_eq hT hz hs, integral_spectralMeasure, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.star_mul_self_of_mem hT.isHermitian.eigenvectorUnitary.property,
    one_mul, trace_diagonal, Complex.real_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_inv, inv_neg]
  push_cast
  ring

/-- The deterministic equivalent is Lipschitz in the parameter `s`. -/
theorem norm_covarianceEquivalent_sub_le (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) (hs' : 0 ≤ (z * s').im) :
    ‖covarianceEquivalent T s z - covarianceEquivalent T s' z‖ ≤
      ‖z‖ * ‖T‖ * z.im⁻¹ ^ 2 * ‖s - s'‖ := by
  have h : covarianceEquivalent T s z - covarianceEquivalent T s' z =
      (z * (s - s')) • (covarianceEquivalent T s z * T * covarianceEquivalent T s' z) := by
    rw [covarianceEquivalent_def, covarianceEquivalent_def,
      Matrix.inv_sub_inv (iff_of_true (hT.isUnit_neg_smul_one_add_smul hz hs)
        (hT.isUnit_neg_smul_one_add_smul hz hs')), ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    module
  rw [h, norm_smul, norm_mul]
  calc _ ≤ ‖z‖ * ‖s - s'‖ * (z.im⁻¹ * ‖T‖ * z.im⁻¹) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_covarianceEquivalent_le hT hz hs) (norm_nonneg _)))
          (norm_covarianceEquivalent_le hT hz hs') (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-! ### The trace identity -/

omit [DecidableEq p] in
/-- The trace of `S M` is the average over the columns of the quadratic forms `yₖᴴ M yₖ`. -/
theorem trace_sampleCovariance_mul (Y : Matrix p n ℂ) (M : Matrix p p ℂ) :
    (sampleCovariance Y * M).trace =
      ∑ k, (Fintype.card n : ℂ)⁻¹ * (star (Y.col k) ⬝ᵥ (M *ᵥ Y.col k)) := by
  rw [sampleCovariance_eq_sampleSecondMoment, TauCeti.sampleSecondMoment_def,
    TauCeti.finiteMean_eq_inv_smul_sum, smul_mul_assoc, trace_smul, Finset.sum_mul, trace_sum,
    smul_eq_mul, Finset.mul_sum]
  simp only [col_apply', vecMulVec_mul, trace_vecMulVec, dotProduct_comm (fun i ↦ Y i _),
    ← dotProduct_mulVec]

section TraceIdentity

variable [DecidableEq n]

/-- The error of the `k`-th column of `Y` in the trace identity for the population covariance `T`
and the test matrix `C`: the difference `n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))`, where `Rₖ` is the
resolvent of the sample covariance of `Y` with its `k`-th column removed. -/
def populationCovarianceColumnError (T : Matrix p p ℂ) (Y : Matrix p n ℂ) (C : Matrix p p ℂ)
    (z : ℂ) (k : n) : ℂ :=
  (Fintype.card n : ℂ)⁻¹ *
    (star (Y.col k) ⬝ᵥ (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * C) *ᵥ Y.col k) -
      (T * (sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * C).trace)

/-- The defining formula of `Matrix.populationCovarianceColumnError`. -/
theorem populationCovarianceColumnError_def (T : Matrix p p ℂ) (Y : Matrix p n ℂ)
    (C : Matrix p p ℂ) (z : ℂ) (k : n) :
    populationCovarianceColumnError T Y C z k = (Fintype.card n : ℂ)⁻¹ *
      (star (Y.col k) ⬝ᵥ (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * C) *ᵥ Y.col k) -
        (T * (sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * C).trace) :=
  (rfl)

/-- For the identity population and the test matrix `1`, the column error is the one in the
self-consistent equation of the Marchenko–Pastur law. -/
@[simp]
theorem populationCovarianceColumnError_one_one (Y : Matrix p n ℂ) (z : ℂ) (k : n) :
    populationCovarianceColumnError 1 Y 1 z k = sampleCovarianceResolventColumnError Y z k := by
  rw [populationCovarianceColumnError_def, sampleCovarianceResolventColumnError_def, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

/-- For data `Y = A X` with population covariance `A Aᴴ`, the column error is the centered quadratic
form in the column `xₖ` of `X` with the matrix `n⁻¹ Aᴴ Rₖ C A`, which does not depend on `xₖ`. -/
theorem populationCovarianceColumnError_mul_conjTranspose_mul {m : Type*} [Fintype m]
    (A : Matrix p m ℂ) (X : Matrix m n ℂ) (C : Matrix p p ℂ) (z : ℂ) (k : n) :
    let M := (Fintype.card n : ℂ)⁻¹ •
      (Aᴴ * (sampleCovariance (A * X.updateCol k 0) - z • 1)⁻¹ * C * A)
    populationCovarianceColumnError (A * Aᴴ) (A * X) C z k =
      star (X.col k) ⬝ᵥ (M *ᵥ X.col k) - M.trace := by
  intro M
  have hY : (A * X).updateCol k 0 = A * X.updateCol k 0 := by
    rw [mul_updateCol, mulVec_zero]
  have hy : (A * X).col k = A *ᵥ X.col k := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  set R := (sampleCovariance (A * X.updateCol k 0) - z • 1)⁻¹
  have hq : star (A *ᵥ X.col k) ⬝ᵥ (R * C) *ᵥ (A *ᵥ X.col k) =
      star (X.col k) ⬝ᵥ (Aᴴ * R * C * A) *ᵥ X.col k := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  have ht : (A * Aᴴ * R * C).trace = (Aᴴ * R * C * A).trace := by
    rw [Matrix.trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  rw [populationCovarianceColumnError_def, hY, hy, hq, ht, smul_mulVec, dotProduct_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, mul_sub]

/-- The row vector `yₖᴴ R` is the multiple `(1 + n⁻¹ yₖᴴ Rₖ yₖ)⁻¹` of `yₖᴴ Rₖ`, where `Rₖ` is the
resolvent of the sample covariance with the `k`-th column removed. -/
theorem star_col_vecMul_inv_sampleCovariance_sub_smul_one (Y : Matrix p n ℂ) (k : n) {z : ℂ}
    (hz : z.im ≠ 0) :
    star (Y.col k) ᵥ* (sampleCovariance Y - z • 1)⁻¹ = (1 + (Fintype.card n : ℂ)⁻¹ *
      (star (Y.col k) ⬝ᵥ ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ *ᵥ Y.col k)))⁻¹ •
        (star (Y.col k) ᵥ* (sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹) := by
  have hk := isHermitian_sampleCovariance (Y.updateCol k 0)
  have hS : sampleCovariance (Y.updateCol k 0) +
      (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec (Y.col k) (star (Y.col k)) =
        sampleCovariance Y := by
    rw [Complex.coe_smul, inv_eq_one_div, sampleCovariance_updateCol_zero_add]
  have h := hk.inv_add_smul_vecMulVec_sub_smul_one (Fintype.card n : ℝ)⁻¹ (Y.col k) hz
  have hden := hk.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero
    (Fintype.card n : ℝ)⁻¹ (Y.col k) hz
  simp only [RCLike.ofReal_eq_complex_ofReal] at h hden
  rw [hS] at h
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast] at h hden
  rw [h, vecMul_sub, vecMul_smul, vecMul_vecMulVec]
  generalize star (Y.col k) ⬝ᵥ ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ *ᵥ Y.col k) = q
    at hden ⊢
  generalize star (Y.col k) ᵥ* (sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ = v
  generalize (Fintype.card n : ℂ)⁻¹ = c at hden ⊢
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **Trace identity for a population covariance.** Let `S = Y Yᴴ / n`, `R = (S - z • 1)⁻¹`,
`Q = (-z • (1 + s • T))⁻¹` and `C = B Q`. For every parameter `s`, the trace `tr (B (R - Q))` minus
`z (s_Y - s) tr (T R C)`, where `s_Y` is the companion transform, is a weighted sum over the columns
of `n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))` and of the rank-one terms `n⁻¹ tr (T (Rₖ - R) C)`. -/
theorem trace_mul_inv_sampleCovariance_sub_smul_one_sub_covarianceEquivalent [Nonempty n]
    (Y : Matrix p n ℂ) (B : Matrix p p ℂ) (hz : z.im ≠ 0) (hQ : IsUnit (-z • (1 + s • T))) :
    (B * ((sampleCovariance Y - z • 1)⁻¹ - covarianceEquivalent T s z)).trace -
        z * (companionTransform Y z - s) *
          (T * (sampleCovariance Y - z • 1)⁻¹ * (B * covarianceEquivalent T s z)).trace =
      -∑ k, (1 + (Fintype.card n : ℂ)⁻¹ *
          (star (Y.col k) ⬝ᵥ ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ *ᵥ Y.col k)))⁻¹ *
        (populationCovarianceColumnError T Y (B * covarianceEquivalent T s z) z k +
          (Fintype.card n : ℂ)⁻¹ * (T * ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ -
            (sampleCovariance Y - z • 1)⁻¹) * (B * covarianceEquivalent T s z)).trace) := by
  set S := sampleCovariance Y
  set R := (S - z • 1)⁻¹ with hR
  set Q := covarianceEquivalent T s z with hQdef
  set u : n → ℂ := fun k ↦ (1 + (Fintype.card n : ℂ)⁻¹ *
    (star (Y.col k) ⬝ᵥ ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ *ᵥ Y.col k)))⁻¹
  have hu : (Fintype.card n : ℂ) * (z * companionTransform Y z) = -∑ k, u k :=
    card_mul_mul_companionTransform Y hz
  have hn : (Fintype.card n : ℂ) ≠ 0 := by simp
  -- The resolvent identity `R - Q = -Q (S + z s T) R`.
  have hres : R - Q = -(Q * (S + (z * s) • T) * R) := by
    rw [← neg_sub Q R, hQdef, covarianceEquivalent_def, hR, Matrix.inv_sub_inv
      (iff_of_true hQ ((isHermitian_sampleCovariance Y).isUnit_sub_smul_one_of_im_ne_zero hz))]
    congr 3
    module
  -- Each column contributes `uₖ n⁻¹ yₖᴴ Rₖ C yₖ`.
  have hcol (k : n) : star (Y.col k) ⬝ᵥ ((R * (B * Q)) *ᵥ Y.col k) = u k *
      (star (Y.col k) ⬝ᵥ (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * (B * Q)) *ᵥ
        Y.col k)) := by
    rw [dotProduct_mulVec, dotProduct_mulVec, ← vecMul_vecMul _ R (B * Q),
      star_col_vecMul_inv_sampleCovariance_sub_smul_one Y k hz, ← vecMul_vecMul _ _ (B * Q),
      smul_vecMul, smul_dotProduct, smul_eq_mul]
  have htr : (B * (R - Q)).trace = -(∑ k, (Fintype.card n : ℂ)⁻¹ * (u k * (star (Y.col k) ⬝ᵥ
      (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * (B * Q)) *ᵥ Y.col k)))) -
        z * s * (T * R * (B * Q)).trace := by
    have h₁ : (B * (Q * (S + (z * s) • T) * R)).trace =
        (S * (R * (B * Q))).trace + z * s * (T * R * (B * Q)).trace := by
      rw [show B * (Q * (S + (z * s) • T) * R) = B * Q * ((S + (z * s) • T) * R) by
        simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.add_mul, Matrix.add_mul,
        trace_add, smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.mul_assoc S]
    rw [hres, Matrix.mul_neg, trace_neg, h₁, trace_sampleCovariance_mul]
    simp only [hcol]
    ring
  have hsY : z * companionTransform Y z = -∑ k, (Fintype.card n : ℂ)⁻¹ * u k := by
    rw [← Finset.mul_sum, ← mul_neg, ← hu, inv_mul_cancel_left₀ hn]
  have hsum : -(∑ k, u k * (populationCovarianceColumnError T Y (B * Q) z k +
      (Fintype.card n : ℂ)⁻¹ * (T * ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ - R) *
        (B * Q)).trace)) = -(∑ k, (Fintype.card n : ℂ)⁻¹ * (u k * (star (Y.col k) ⬝ᵥ
          (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * (B * Q)) *ᵥ Y.col k)))) +
            (∑ k, (Fintype.card n : ℂ)⁻¹ * u k) * (T * R * (B * Q)).trace := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [populationCovarianceColumnError_def, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    ring
  rw [hsum, htr, mul_sub, sub_mul, hsY]
  ring

/-- Removing one column of `Y` changes `tr (T R C)` by at most `‖T‖ ‖C‖ / |Im z|`. -/
theorem norm_trace_mul_inv_sampleCovariance_updateCol_sub_mul_le (T : Matrix p p ℂ)
    (Y : Matrix p n ℂ) (C : Matrix p p ℂ) (k : n) (hz : z.im ≠ 0) :
    ‖(T * ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ - (sampleCovariance Y - z • 1)⁻¹) *
      C).trace‖ ≤ ‖T‖ * ‖C‖ * |z.im|⁻¹ := by
  have hk := isHermitian_sampleCovariance (Y.updateCol k 0)
  have hY := isHermitian_sampleCovariance Y
  set D := (sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ - (sampleCovariance Y - z • 1)⁻¹
  have hr : D.rank ≤ 1 := by
    rw [hk.rank_inv_sub_smul_one_sub hY hz, ← sampleCovariance_updateCol_zero_add Y k,
      sub_add_cancel_left, ← smul_vecMulVec, ← neg_vecMulVec]
    exact rank_vecMulVec_le _ _
  have hr' : ((D * (C * T)).rank : ℝ) ≤ 1 := by
    exact_mod_cast (rank_mul_le_left _ _).trans hr
  calc ‖(T * D * C).trace‖ = ‖(D * (C * T)).trace‖ := by
        rw [trace_mul_cycle, trace_mul_comm]
    _ ≤ (D * (C * T)).rank * ‖D * (C * T)‖ := norm_trace_le_rank_mul_l2_opNorm _
    _ ≤ 1 * ‖D * (C * T)‖ := by gcongr
    _ ≤ |z.im|⁻¹ * (‖C‖ * ‖T‖) := by
        rw [one_mul]
        exact (norm_mul_le _ _).trans (mul_le_mul (hk.l2_opNorm_inv_sub_smul_one_sub_le hY hz)
          (norm_mul_le _ _) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- **Error bound in the trace identity for a population covariance.** If the column errors
`n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))` for `C = B Q` are at most `ε`, then the average
`n⁻¹ (tr (B (R - Q)) - z (s_Y - s) tr (T R C))` is at most
`(|z| / |Im z|) (ε + ‖T‖ ‖C‖ / (n |Im z|))`. -/
theorem norm_trace_mul_inv_sampleCovariance_sub_covarianceEquivalent_sub_le [Nonempty n]
    (Y : Matrix p n ℂ) (B : Matrix p p ℂ) (hz : z.im ≠ 0) (hQ : IsUnit (-z • (1 + s • T)))
    {ε : ℝ} (hε : ∀ k,
      ‖populationCovarianceColumnError T Y (B * covarianceEquivalent T s z) z k‖ ≤ ε) :
    (Fintype.card n : ℝ)⁻¹ *
        ‖(B * ((sampleCovariance Y - z • 1)⁻¹ - covarianceEquivalent T s z)).trace -
          z * (companionTransform Y z - s) *
            (T * (sampleCovariance Y - z • 1)⁻¹ * (B * covarianceEquivalent T s z)).trace‖ ≤
      ‖z‖ / |z.im| * (ε + (Fintype.card n : ℝ)⁻¹ *
        (‖T‖ * ‖B * covarianceEquivalent T s z‖ * |z.im|⁻¹)) := by
  have hn : (0 : ℝ) < Fintype.card n := by positivity
  rw [trace_mul_inv_sampleCovariance_sub_smul_one_sub_covarianceEquivalent Y B hz hQ, norm_neg,
    inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
    (Finset.sum_const _ |>.trans (by rw [Finset.card_univ, nsmul_eq_mul])).le)
  rw [norm_mul]
  refine mul_le_mul
    (norm_inv_one_add_mul_dotProduct_inv_sampleCovariance_updateCol_sub_smul_one_mulVec_le Y k hz)
    ((norm_add_le _ _).trans (add_le_add (hε k) ?_)) (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (norm_trace_mul_inv_sampleCovariance_updateCol_sub_mul_le T Y _ k hz) (by positivity)

/-- **Deterministic equivalent, quantitative form.** Let `T` be positive semidefinite, `Im z > 0`,
and let `s` and `s'` lie in the region `0 ≤ Im (z s)`. If the column errors for the test matrix
`C = B (-z • (1 + s' • T))⁻¹` are at most `ε`, then the average `n⁻¹ tr (B (R - Q))`, where `R` is
the resolvent of the sample covariance of `Y` and `Q = (-z • (1 + s • T))⁻¹`, is controlled by `ε`,
`1 / n` and the distances of the companion transform `s_Y` to `s'` and of `s'` to `s`. The parameter
`s` may depend on `Y`, for instance `s = s_Y`, while the test matrix `C` only involves `s'`. -/
theorem norm_trace_mul_inv_sampleCovariance_sub_covarianceEquivalent_le [Nonempty n]
    (Y : Matrix p n ℂ) (B : Matrix p p ℂ) (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) (hs' : 0 ≤ (z * s').im) {ε : ℝ} (hε : ∀ k,
      ‖populationCovarianceColumnError T Y (B * covarianceEquivalent T s' z) z k‖ ≤ ε) :
    (Fintype.card n : ℝ)⁻¹ *
        ‖(B * ((sampleCovariance Y - z • 1)⁻¹ - covarianceEquivalent T s z)).trace‖ ≤
      ‖z‖ / z.im * (ε + (Fintype.card n : ℝ)⁻¹ * (‖T‖ * ‖B‖ * z.im⁻¹ ^ 2)) +
        Fintype.card p / Fintype.card n * (‖z‖ * ‖T‖ * ‖B‖ * z.im⁻¹ ^ 2) *
          (‖companionTransform Y z - s'‖ + ‖s' - s‖) := by
  have hR := (isHermitian_sampleCovariance Y).l2_opNorm_inv_sub_smul_one_le hz.ne'
  have hQ := norm_covarianceEquivalent_le hT hz hs'
  have h := norm_trace_mul_inv_sampleCovariance_sub_covarianceEquivalent_sub_le Y B hz.ne'
    (hT.isUnit_neg_smul_one_add_smul hz hs') hε
  simp only [RCLike.im_eq_complex_im, abs_of_pos hz] at h hR
  have hC : ‖B * covarianceEquivalent T s' z‖ ≤ ‖B‖ * z.im⁻¹ :=
    (norm_mul_le _ _).trans (by gcongr)
  set R := (sampleCovariance Y - z • 1)⁻¹
  set C := B * covarianceEquivalent T s' z
  set δ := z * (companionTransform Y z - s') * (T * R * C).trace
  -- Replace `s` by `s'` in `Q`, and remove the term `δ` of the trace identity.
  have hsplit : (B * (R - covarianceEquivalent T s z)).trace =
      ((B * (R - covarianceEquivalent T s' z)).trace - δ) + δ +
        (B * (covarianceEquivalent T s' z - covarianceEquivalent T s z)).trace := by
    rw [sub_add_cancel, ← trace_add, ← Matrix.mul_add, sub_add_sub_cancel]
  have hδ : ‖δ‖ ≤
      Fintype.card p * (‖z‖ * ‖T‖ * ‖B‖ * z.im⁻¹ ^ 2) * ‖companionTransform Y z - s'‖ := by
    have hTRC : ‖(T * R * C).trace‖ ≤ Fintype.card p * (‖T‖ * z.im⁻¹ * (‖B‖ * z.im⁻¹)) :=
      (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul ((norm_mul_le _ _).trans (by gcongr)) hC (norm_nonneg _) (by positivity)))
        (Nat.cast_nonneg _))
    rw [norm_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left hTRC (by positivity)).trans_eq ?_
    ring
  have hB : ‖(B * (covarianceEquivalent T s' z - covarianceEquivalent T s z)).trace‖ ≤
      Fintype.card p * (‖z‖ * ‖T‖ * ‖B‖ * z.im⁻¹ ^ 2) * ‖s' - s‖ := by
    refine (norm_trace_le_card_mul_l2_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (norm_covarianceEquivalent_sub_le hT hz hs' hs) (norm_nonneg B)))
      (Nat.cast_nonneg _)).trans_eq ?_)
    ring
  have h₁ : (Fintype.card n : ℝ)⁻¹ * ‖(B * (R - covarianceEquivalent T s' z)).trace - δ‖ ≤
      ‖z‖ / z.im * (ε + (Fintype.card n : ℝ)⁻¹ * (‖T‖ * ‖B‖ * z.im⁻¹ ^ 2)) := by
    refine h.trans ?_
    have : ‖T‖ * ‖C‖ * z.im⁻¹ ≤ ‖T‖ * ‖B‖ * z.im⁻¹ ^ 2 := by
      calc _ ≤ ‖T‖ * (‖B‖ * z.im⁻¹) * z.im⁻¹ := by gcongr
        _ = _ := by ring
    gcongr
  rw [hsplit]
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ * (‖(B * (R - covarianceEquivalent T s' z)).trace - δ‖ + ‖δ‖ +
        ‖(B * (covarianceEquivalent T s' z - covarianceEquivalent T s z)).trace‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
        rw [mul_add, mul_add, add_assoc]
        refine add_le_add h₁ ((add_le_add (mul_le_mul_of_nonneg_left hδ (by positivity))
          (mul_le_mul_of_nonneg_left hB (by positivity))).trans_eq ?_)
        ring

end TraceIdentity

/-! ### Dependence on the data -/

/-- Multiplication by `A` on the left increases the sum of the squared entries by at most the
factor `‖A‖²`. -/
theorem sum_sum_norm_sq_mul_le (A : Matrix p p ℂ) (X : Matrix p n ℂ) :
    ∑ i, ∑ j, ‖(A * X) i j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ ‖X i j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ sum_norm_sq_mulVec_le A (X.col j)

variable [DecidableEq n]

/-- The product of the resolvent of a sample covariance with the data matrix has squared operator
norm at most `n (1 + |z| / |Im z|) / |Im z|`, whatever the size of the data. -/
theorem norm_inv_sampleCovariance_sub_smul_one_mul_sq_le (Y : Matrix p n ℂ) (hz : z.im ≠ 0) :
    ‖(sampleCovariance Y - z • 1)⁻¹ * Y‖ ^ 2 ≤
      Fintype.card n * ((1 + ‖z‖ * |z.im|⁻¹) * |z.im|⁻¹) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim ((sampleCovariance Y - z • 1)⁻¹ * Y) 0]
  have hS := isHermitian_sampleCovariance Y
  set R := (sampleCovariance Y - z • 1)⁻¹ with hR
  have hRn : ‖R‖ ≤ |z.im|⁻¹ := hS.l2_opNorm_inv_sub_smul_one_le hz
  -- `R Y (R Y)ᴴ = n (R S) Rᴴ` with `R S = 1 + z R`.
  have hRS : R * sampleCovariance Y = 1 + z • R := by
    have h := nonsing_inv_mul _ ((hS.isUnit_sub_smul_one_of_im_ne_zero hz).map detMonoidHom)
    rw [← hR, mul_sub, mul_smul_comm, mul_one] at h
    rw [← h, sub_add_cancel]
  have hYY : Y * Yᴴ = (Fintype.card n : ℝ) • sampleCovariance Y := by
    rw [sampleCovariance_def, smul_smul, mul_one_div_cancel (by simp), one_smul]
  have h : (R * Y) * (R * Y)ᴴ = (Fintype.card n : ℝ) • ((1 + z • R) * Rᴴ) := by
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
private lemma inv_sampleCovariance_sub_inv_sampleCovariance_eq (Y Y' : Matrix p n ℂ)
    (hz : z.im ≠ 0) :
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
private lemma sqrt_sum_sum_norm_sq_le {M : Matrix p n ℂ} {c : ℝ} (hc : 0 ≤ c) (hM : ‖M‖ ≤ c) :
    √(∑ i, ∑ j, ‖M i j‖ ^ 2) ≤ √(Fintype.card p) * c := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (sum_sum_norm_sq_le_card_mul_l2_opNorm_sq M).trans ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  gcongr

/-- The trace pairing of a `p × n` matrix `D` with a product, bounded by the Frobenius norm of `D`
and operator norms of the factors. -/
private lemma norm_trace_mul_conjTranspose_mul_mul_le (D W : Matrix p n ℂ) (U B : Matrix p p ℂ)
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
theorem norm_trace_mul_inv_sampleCovariance_sub_inv_sampleCovariance_le (Y Y' : Matrix p n ℂ)
    (B : Matrix p p ℂ) (hz : z.im ≠ 0) :
    ‖(B * ((sampleCovariance Y - z • 1)⁻¹ - (sampleCovariance Y' - z • 1)⁻¹)).trace‖ ≤
      2 * √((1 + ‖z‖ * |z.im|⁻¹) * |z.im|⁻¹) * |z.im|⁻¹ * ‖B‖ *
        √(Fintype.card p / Fintype.card n) * √(∑ i, ∑ j, ‖Y i j - Y' i j‖ ^ 2) := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim Y Y']
  have hn : (0 : ℝ) < Fintype.card n := by positivity
  have hz' : ((starRingEnd ℂ) z).im ≠ 0 := by simpa using hz
  set K := (1 + ‖z‖ * |z.im|⁻¹) * |z.im|⁻¹ with hK
  set F := √(∑ i, ∑ j, ‖Y i j - Y' i j‖ ^ 2)
  have hS' := isHermitian_sampleCovariance Y'
  set R := (sampleCovariance Y - z • 1)⁻¹ with hR
  set R' := (sampleCovariance Y' - z • 1)⁻¹ with hR'
  have hRn : ‖R‖ ≤ |z.im|⁻¹ := (isHermitian_sampleCovariance Y).l2_opNorm_inv_sub_smul_one_le hz
  have hRn' : ‖R'‖ ≤ |z.im|⁻¹ := hS'.l2_opNorm_inv_sub_smul_one_le hz
  have hRY {w : ℂ} (hw : w.im ≠ 0) (hwz : (1 + ‖w‖ * |w.im|⁻¹) * |w.im|⁻¹ = K)
      (W : Matrix p n ℂ) : ‖(sampleCovariance W - w • 1)⁻¹ * W‖ ≤ √(Fintype.card n * K) :=
    Real.le_sqrt_of_sq_le (hwz ▸ norm_inv_sampleCovariance_sub_smul_one_mul_sq_le W hw)
  have h₁ : ‖(B * (R * ((Y - Y') * Y'ᴴ) * R')).trace‖ ≤
      F * (√(Fintype.card p) * (|z.im|⁻¹ * ‖B‖ * √(Fintype.card n * K))) := by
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
      F * (√(Fintype.card p) * (|z.im|⁻¹ * ‖B‖ * √(Fintype.card n * K))) := by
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

end Matrix
