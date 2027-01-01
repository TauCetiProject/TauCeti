/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.SampleCovariance.Companion
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Analysis.Matrix.Resolvent.SampleCovariance
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Companion covariance resolvents

Rectangular Gram matrices formed from the same data have the same nonzero spectrum.
Their transforms differ by the exact dimension correction at zero. Expressing the
correction in the field of scalars gives a single identity for both orders of the two
dimensions. The companion of `XXᴴ/n` is `XᴴX/n`, with the same divisor.

The normalized resolvent trace of the companion, at a non-real point, is the *companion transform*
of the data. The definition here uses the resolvent of the `p × p` sample covariance. The transform
is also the resolvent transform of the spectral measure of the companion, but that description needs
a nonempty index type, while the formula and the trace do not.

## Main definitions

* `Matrix.companionTransform Y z`: the companion transform `s_Y(z)` of a data matrix `Y`.

## Main results

* `Matrix.resolventTransform_spectralMeasure_sampleCovarianceCompanion`: the transform of the
  companion spectrum in terms of the transform of the sample covariance spectrum.
* `Matrix.companionTransform_eq_resolventTransform_sampleCovarianceCompanion`,
  `Matrix.companionTransform_eq_normalizedResolventTrace`: for non-real `z`, `s_Y(z)` is the
  resolvent transform of the spectral measure of `Yᴴ Y / n`, and the normalized trace of its
  resolvent.
* `Matrix.card_mul_mul_companionTransform`: `-z s_Y(z)` as an average over the columns.
* `Matrix.norm_companionTransform_add_inv_le`: `s_Y(z)` is close to `-z⁻¹` if `p / n` is small.
* `Matrix.norm_companionTransform_le`, `Matrix.im_companionTransform_nonneg` and
  `Matrix.im_mul_companionTransform_nonneg`: `|s_Y(z)| ≤ 1 / |Im z|`, and for `Im z > 0` both
  `s_Y(z)` and `z s_Y(z)` lie in the closed upper half-plane.
* `TauCeti.tendsto_resolventTransform_sampleCovarianceCompanion`: the limit of companion
  transforms along a sequence of data matrices.

## References

* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), §2.2.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology

namespace Matrix

section Gram

variable {𝕜 p n : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
  [Nonempty p] [Nonempty n]

/-- The difference in the masses at zero of the two Gram spectra gives a signed dimension
correction in their resolvent transforms. The two Gram matrices have a common real scale. -/
theorem card_mul_resolventTransform_spectralMeasure_smul_conjTranspose_mul_self
    (X : Matrix p n 𝕜) (c : ℝ) (z : ℂ) :
    let A := c • (X * Xᴴ)
    let B := c • (Xᴴ * X)
    let hA : A.IsHermitian := (isHermitian_mul_conjTranspose_self X).smul (by simp [IsSelfAdjoint])
    let hB : B.IsHermitian := (isHermitian_conjTranspose_mul_self X).smul (by simp [IsSelfAdjoint])
    (Fintype.card n : ℂ) * resolventTransform (B.spectralMeasure hB : Measure ℝ) z =
      Fintype.card p * resolventTransform (A.spectralMeasure hA : Measure ℝ) z -
        ((Fintype.card n : ℂ) - Fintype.card p) * z⁻¹ := by
  dsimp only
  have hp : (Fintype.card p : ℂ) ≠ 0 := by simp
  have hn : (Fintype.card n : ℂ) ≠ 0 := by simp
  have hA : (c • (X * Xᴴ)).IsHermitian :=
    (isHermitian_mul_conjTranspose_self X).smul (by simp [IsSelfAdjoint])
  have hB : (c • (Xᴴ * X)).IsHermitian :=
    (isHermitian_conjTranspose_mul_self X).smul (by simp [IsSelfAdjoint])
  rcases le_total (Fintype.card p) (Fintype.card n) with h | h
  · have hchar := charpoly_mul_comm_of_le Xᴴ (c • X) h
    rw [Matrix.mul_smul, Matrix.smul_mul] at hchar
    rw [resolventTransform_spectralMeasure_of_charpoly_eq_X_pow_mul hB hA hchar,
      Nat.cast_sub h]
    field_simp
  · have hchar := charpoly_mul_comm_of_le (c • X) Xᴴ h
    rw [Matrix.mul_smul, Matrix.smul_mul] at hchar
    rw [resolventTransform_spectralMeasure_of_charpoly_eq_X_pow_mul hA hB hchar,
      Nat.cast_sub h]
    field_simp
    ring

/-- The companion transform of a sample covariance matrix is the original transform times
the aspect ratio, plus the signed correction at zero. The companion uses the original column
count as its divisor. -/
theorem resolventTransform_spectralMeasure_sampleCovarianceCompanion (X : Matrix p n 𝕜) (z : ℂ) :
    let y := (Fintype.card p : ℂ) / Fintype.card n
    resolventTransform ((sampleCovarianceCompanion X).spectralMeasure
        (isHermitian_sampleCovarianceCompanion X) : Measure ℝ) z =
      y * resolventTransform
        ((sampleCovariance X).spectralMeasure (isHermitian_sampleCovariance X) : Measure ℝ) z -
      (1 - y) * z⁻¹ := by
  dsimp only
  have hn : (Fintype.card n : ℂ) ≠ 0 := by simp
  apply mul_left_cancel₀ hn
  have h := card_mul_resolventTransform_spectralMeasure_smul_conjTranspose_mul_self X
    (1 / (Fintype.card n : ℝ)) z
  simp only [sampleCovariance_def, sampleCovarianceCompanion_def]
  rw [h]
  field_simp

end Gram

/-! ### The companion transform -/

section CompanionTransform

variable {p n : Type*} [Fintype p] [DecidableEq p] [Fintype n]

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

/-- For non-real `z`, the companion transform in terms of the resolvent transform `m` of the
empirical spectral measure of the sample covariance: `s = y m(z) - (1 - y) z⁻¹` with `y = p / n`. -/
theorem companionTransform_eq_resolventTransform [Nonempty p] [Nonempty n] (Y : Matrix p n ℂ)
    {z : ℂ} (hz : z.im ≠ 0) :
    companionTransform Y z = (Fintype.card p : ℂ) / Fintype.card n *
        resolventTransform ((sampleCovariance Y).spectralMeasure
          (isHermitian_sampleCovariance Y) : Measure ℝ) z -
      (1 - (Fintype.card p : ℂ) / Fintype.card n) * z⁻¹ := by
  have hp : (Fintype.card p : ℂ) ≠ 0 := by simp
  have hn : (Fintype.card n : ℂ) ≠ 0 := by simp
  rw [companionTransform_def, resolventTransform_spectralMeasure _ _
    ((isHermitian_sampleCovariance Y).notMem_spectrum_of_im_ne_zero hz),
    normalizedResolventTrace_def]
  field_simp

/-- For non-real `z` the companion transform of `Y` is the resolvent transform of the empirical
spectral measure of the companion matrix `Yᴴ Y / n`. The dimension `p` may be zero. -/
theorem companionTransform_eq_resolventTransform_sampleCovarianceCompanion [DecidableEq n]
    [Nonempty n] (Y : Matrix p n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    companionTransform Y z = resolventTransform ((sampleCovarianceCompanion Y).spectralMeasure
      (isHermitian_sampleCovarianceCompanion Y) : Measure ℝ) z := by
  have hspec := (isHermitian_sampleCovarianceCompanion Y).notMem_spectrum_of_im_ne_zero (z := z)
    (by simpa only [RCLike.im_eq_complex_im] using hz)
  rcases isEmpty_or_nonempty p with hp | hp
  · have h0 : sampleCovarianceCompanion Y = 0 := by
      rw [sampleCovarianceCompanion_def, Subsingleton.elim Y 0, Matrix.mul_zero, smul_zero]
    have hz0 : -z ≠ 0 := neg_ne_zero.2 fun h ↦ hz (by simp [h])
    have hinv : (0 - z • (1 : Matrix n n ℂ))⁻¹ = (-z)⁻¹ • 1 := inv_eq_right_inv <| by
      rw [zero_sub, ← neg_smul, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, Matrix.one_mul]
    rw [resolventTransform_spectralMeasure _ _ hspec, normalizedResolventTrace_def, h0, hinv]
    simp [companionTransform_def, mul_comm z⁻¹]
  · rw [companionTransform_eq_resolventTransform Y hz]
    exact (resolventTransform_spectralMeasure_sampleCovarianceCompanion Y z).symm

/-- For non-real `z` the companion transform of `Y` is the normalized resolvent trace of the
companion matrix `Yᴴ Y / n`. The dimensions may be zero. -/
theorem companionTransform_eq_normalizedResolventTrace [DecidableEq n] (Y : Matrix p n ℂ) {z : ℂ}
    (hz : z.im ≠ 0) :
    companionTransform Y z = (sampleCovarianceCompanion Y).normalizedResolventTrace z := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [companionTransform_def, normalizedResolventTrace_def]
  rw [companionTransform_eq_resolventTransform_sampleCovarianceCompanion Y hz,
    resolventTransform_spectralMeasure _ _
      ((isHermitian_sampleCovarianceCompanion Y).notMem_spectrum_of_im_ne_zero
        (by simpa only [RCLike.im_eq_complex_im] using hz))]

/-- For non-real `z`, `-z s_Y(z)` is the average of the column weights `(1 + n⁻¹ yₖᴴ Rₖ yₖ)⁻¹`. -/
theorem card_mul_mul_companionTransform [DecidableEq n] (Y : Matrix p n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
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

/-- For non-real `z` the companion transform has modulus at most `1 / |Im z|`. -/
theorem norm_companionTransform_le (Y : Matrix p n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖companionTransform Y z‖ ≤ |z.im|⁻¹ := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [companionTransform_def]
  rw [companionTransform_eq_resolventTransform_sampleCovarianceCompanion Y hz]
  refine (norm_resolventTransform_le hz).trans_eq ?_
  rw [probReal_univ, mul_one]

/-- For non-real `z`, the companion transform of a data matrix with few rows in comparison with the
number of columns is close to `-z⁻¹`, its value for a data matrix without rows. -/
theorem norm_companionTransform_add_inv_le [Nonempty n] (Y : Matrix p n ℂ) {z : ℂ}
    (hz : z.im ≠ 0) : ‖companionTransform Y z + z⁻¹‖ ≤
      (Fintype.card p : ℝ) / Fintype.card n * (|z.im|⁻¹ + ‖z‖⁻¹) := by
  rcases isEmpty_or_nonempty p with hp | hp
  · simp [companionTransform_def]
  have hm := norm_resolventTransform_le (μ := ((sampleCovariance Y).spectralMeasure
    (isHermitian_sampleCovariance Y) : Measure ℝ)) hz
  rw [probReal_univ, mul_one] at hm
  have hadd (c a b : ℂ) : c * a - (1 - c) * b + b = c * (a + b) := by ring
  rw [companionTransform_eq_resolventTransform Y hz, hadd, norm_mul]
  refine mul_le_mul (by simp) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
  exact add_le_add hm (norm_inv z).le

/-- For `Im z > 0` the companion transform lies in the closed upper half-plane. -/
theorem im_companionTransform_nonneg (Y : Matrix p n ℂ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (companionTransform Y z).im := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [companionTransform_def]
  rw [companionTransform_eq_resolventTransform_sampleCovarianceCompanion Y hz.ne']
  exact (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le

open scoped ComplexOrder in
/-- For `Im z > 0` the product `z s_Y(z)` lies in the closed upper half-plane, since the sample
covariance is positive semidefinite. -/
theorem im_mul_companionTransform_nonneg (Y : Matrix p n ℂ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * companionTransform Y z).im := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [companionTransform_def]
  have hS := posSemidef_sampleCovariance Y
  have hz0 : z ≠ 0 := Complex.ne_zero_of_im_pos hz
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

end CompanionTransform

end Matrix

namespace TauCeti

/-- A weak limit of sample covariance spectra and a limit of the aspect ratios determine
the limit of the companion transforms at every nonreal parameter. The companion at each
index uses the same divisor as the sample covariance itself. -/
theorem tendsto_resolventTransform_sampleCovarianceCompanion
    {𝕜 ι : Type*} [RCLike 𝕜] {l : Filter ι} {p n : ι → Type*}
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)] [∀ i, Nonempty (p i)]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (X : ∀ i, Matrix (p i) (n i) 𝕜) {y : ℝ}
    (hy : Tendsto (fun i ↦ (Fintype.card (p i) : ℝ) / Fintype.card (n i)) l (𝓝 y))
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun i ↦ (sampleCovariance (X i)).spectralMeasure
      (isHermitian_sampleCovariance _)) l (𝓝 μ))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ resolventTransform ((sampleCovarianceCompanion (X i)).spectralMeasure
      (isHermitian_sampleCovarianceCompanion _) : Measure ℝ) z) l
      (𝓝 ((y : ℂ) * resolventTransform (μ : Measure ℝ) z - (1 - (y : ℂ)) * z⁻¹)) := by
  have hcomp (i : ι) :=
    resolventTransform_spectralMeasure_sampleCovarianceCompanion (X i) z
  have hθ := (Complex.continuous_ofReal.tendsto y).comp hy
  have hm := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hμ hz
  simp_rw [hcomp]
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using
    (hθ.mul hm).sub ((tendsto_const_nhds (x := (1 : ℂ))).sub hθ |>.mul_const z⁻¹)

end TauCeti
