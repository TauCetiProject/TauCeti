/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Weighted
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Sobolev.Homogeneous
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# The Littlewood–Paley form of the homogeneous Sobolev seminorm

Let `φ` be a bump function on a finite-dimensional real inner product space `V`, and let `Pⱼ`,
`j ∈ ℤ`, be the `L²` Fourier multipliers whose symbols are the homogeneous Littlewood–Paley cutoffs
`ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` (`ContDiffBump.littlewoodPaley`). For `f ∈ L²(V, F)` and a real
`s`, the homogeneous Sobolev norm of `f` has two standard expressions: the Fourier-side seminorm

`|f|_{\dot H^s} = ‖ ‖2πξ‖ˢ 𝓕 f ‖_{L²}` (`MeasureTheory.Lp.eHomogeneousSobolevNorm`),

and the Littlewood–Paley form `(∑ⱼ 2^{2js} ‖Pⱼ f‖₂²)^{1/2}`, which is the norm of `f` in the
homogeneous Besov space `\dot B^s_{2,2}` written through its blocks. This file proves that they are
equivalent, with constants depending only on `φ` and `s`:

`(∑ⱼ 2^{2js} ‖Pⱼ f‖₂²)^{1/2} ≤ C |f|_{\dot H^s}`
(`ContDiffBump.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm`), and, on a nontrivial space,

`|f|_{\dot H^s} ≤ C (∑ⱼ 2^{2js} ‖Pⱼ f‖₂²)^{1/2}`
(`ContDiffBump.exists_eHomogeneousSobolevNorm_le_mul_tsum_sq_rpow`),

as extended nonnegative reals, so either side is finite exactly when the other is. Both hold for
every real `s`, of either sign. Estimates stated with the Littlewood–Paley form, such as the
Strichartz estimates of `TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz`, therefore hold with the
Fourier-side seminorm.

## The argument

By Plancherel's theorem, `‖Pⱼ f‖₂² = ∫ ψⱼ ξ ² ‖𝓕 f ξ‖² dξ`, so by monotone convergence

`∑ⱼ 2^{2js} ‖Pⱼ f‖₂² = ∫ (∑ⱼ ((2^j)^s ψⱼ ξ)²) ‖𝓕 f ξ‖² dξ`

(`ContDiffBump.tsum_sq_ofReal_rpow_mul_enorm_fourierMultiplierCLM_eq_lintegral`), while
`|f|²_{\dot H^s} = ∫ ((2π‖ξ‖)^s)² ‖𝓕 f ξ‖² dξ`. The weights are comparable at every `ξ ≠ 0`
(`ContDiffBump.exists_tsum_rpow_mul_littlewoodPaley_sq_le`,
`ContDiffBump.exists_rpow_sq_le_mul_tsum_rpow_mul_littlewoodPaley_sq`), since `ψⱼ` is supported
where `‖ξ‖ ≈ 2^j`; the origin is a null set on a nontrivial space.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.4 (homogeneous Besov spaces, `\dot B^s_{2,2} = \dot H^s`).
-/

public section

open MeasureTheory Filter Real
open scoped FourierTransform ENNReal NNReal

namespace ContDiffBump

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] (φ : ContDiffBump (0 : V))

/-- **Plancherel's identity for the weighted Littlewood–Paley blocks.** For every real `s` and
`f ∈ L²(V, F)`,

`∑ⱼ ((2^j)^s ‖Pⱼ f‖₂)² = ∫ (∑ⱼ ((2^j)^s ψⱼ ξ)²) ‖𝓕 f ξ‖² dξ`

as extended nonnegative reals, where `Pⱼ` is the `L²` Fourier multiplier with any symbol in
`L^∞` almost everywhere equal to `ψⱼ`. -/
theorem tsum_sq_ofReal_rpow_mul_enorm_fourierMultiplierCLM_eq_lintegral (s : ℝ)
    {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (∑' j : ℤ, (((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
  -- Each weighted block is a single integral, by Plancherel's theorem.
  have hblock (j : ℤ) :
      (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2 =
        ∫⁻ ξ, ENNReal.ofReal ((((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2) *
          ‖(𝓕 f : Lp F 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
    have hw : 0 ≤ ((2 : ℝ) ^ j) ^ s := Real.rpow_nonneg (zpow_pos two_pos j).le s
    have hP : ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ =
        eLpNorm (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure V)) ξ)
          2 volume := by
      rw [← ofReal_norm, ← Lp.norm_fourier_eq, ofReal_norm, Lp.eNorm_def,
        Lp.fourier_fourierMultiplierCLM]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (m j) (𝓕 f), hm j] with ξ h₁ h₂
      rw [h₁, Pi.smul_apply', h₂]
    have hmeas : AEStronglyMeasurable
        (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure V)) ξ) volume :=
      (φ.contDiff_ofReal_littlewoodPaley (n := 0) j).continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable _)
    rw [hP, mul_pow, TauCeti.eLpNorm_two_sq_eq_lintegral hmeas,
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun ξ ↦ ?_
    -- Write both weights as extended norms of reals.
    rw [eNorm_smul, ← ofReal_norm, Complex.norm_real, ofReal_norm, ← Real.eNorm_of_nonneg hw,
      ← Real.eNorm_of_nonneg (sq_nonneg _)]
    simp [mul_pow, mul_assoc]
  simp only [hblock]
  rw [← lintegral_tsum fun j ↦ ?_]
  · refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg _)
      (φ.summable_rpow_mul_littlewoodPaley_sq s ξ)]
  · exact (ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (φ.contDiff_littlewoodPaley (n := 0) j).continuous.measurable).pow_const 2)).aemeasurable.mul
        ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)

/-- The square root of the square of an extended nonnegative real is itself:
`ENNReal.pow_rpow_inv_natCast` with the exponent written as the literal `2⁻¹`. -/
private lemma sq_rpow_inv_two (X : ℝ≥0∞) : (X ^ 2) ^ (2⁻¹ : ℝ) = X := by
  exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero X

/-- The square root of `K X`, for `K : ℝ≥0`, is `√K` times the square root of `X`. -/
private lemma coe_mul_rpow_inv_two (K : ℝ≥0) (X : ℝ≥0∞) :
    ((K : ℝ≥0∞) * X) ^ (2⁻¹ : ℝ) = NNReal.sqrt K * X ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.coe_rpow_of_nonneg _ (by norm_num),
    ← one_div, ← NNReal.sqrt_eq_rpow]

/-- **The Littlewood–Paley form is bounded by the homogeneous Sobolev seminorm.** For every real
`s` there is `C`, depending only on `φ` and `s`, such that for every `f ∈ L²(V, F)`,

`(∑ⱼ 2^{2js} ‖Pⱼ f‖₂²)^{1/2} ≤ C |f|_{\dot H^s}`,

where `Pⱼ` is the `L²` Fourier multiplier with any symbol in `L^∞` almost everywhere equal to
`ψⱼ`. -/
theorem exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (s : ℝ) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) ≤
          C * Lp.eHomogeneousSobolevNorm f s := by
  obtain ⟨A, hA0, hA⟩ := φ.exists_tsum_rpow_mul_littlewoodPaley_sq_le s
  have h2π : 0 < 2 * π := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = A / ((2 * π) ^ s) ^ 2 := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨NNReal.sqrt K, fun m hm f ↦ ?_⟩
  -- Squared, this compares the integrals of `𝓕 f` against the two weights.
  have hsq : ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
      ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2 ≤ K * Lp.eHomogeneousSobolevNorm f s ^ 2 := by
    rw [φ.tsum_sq_ofReal_rpow_mul_enorm_fourierMultiplierCLM_eq_lintegral s hm,
      Lp.eHomogeneousSobolevNorm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← mul_assoc]
    gcongr
    rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hA ξ).trans_eq ?_)
    rw [Real.mul_rpow h2π.le (norm_nonneg ξ), hK]
    field_simp
  calc _ ≤ (K * Lp.eHomogeneousSobolevNorm f s ^ 2) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = NNReal.sqrt K * Lp.eHomogeneousSobolevNorm f s := by
        rw [coe_mul_rpow_inv_two, sq_rpow_inv_two]

/-- **The homogeneous Sobolev seminorm is bounded by the Littlewood–Paley form.** On a nontrivial
space, for every real `s` there is `C`, depending only on `φ` and `s`, such that for every
`f ∈ L²(V, F)`,

`|f|_{\dot H^s} ≤ C (∑ⱼ 2^{2js} ‖Pⱼ f‖₂²)^{1/2}`,

where `Pⱼ` is the `L²` Fourier multiplier with any symbol in `L^∞` almost everywhere equal to
`ψⱼ`. On the zero space every cutoff vanishes, so the Littlewood–Paley form is `0`, while
`|f|_{\dot H^0} = ‖f‖₂`. -/
theorem exists_eHomogeneousSobolevNorm_le_mul_tsum_sq_rpow [Nontrivial V] (s : ℝ) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        Lp.eHomogeneousSobolevNorm f s ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := φ.exists_rpow_sq_le_mul_tsum_rpow_mul_littlewoodPaley_sq s
  have h2π : 0 < 2 * π := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = ((2 * π) ^ s) ^ 2 * B := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨NNReal.sqrt K, fun m hm f ↦ ?_⟩
  set X := ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
    ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2 with hX
  -- Squared, this compares the integrals of `𝓕 f` against the two weights, which are comparable
  -- off the origin, a null set.
  have hsq : Lp.eHomogeneousSobolevNorm f s ^ 2 ≤ K * X := by
    rw [hX, φ.tsum_sq_ofReal_rpow_mul_enorm_fourierMultiplierCLM_eq_lintegral s hm,
      Lp.eHomogeneousSobolevNorm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : V))] with ξ hξ
    rw [← mul_assoc]
    gcongr
    rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow h2π.le (norm_nonneg ξ), hK, mul_pow, mul_assoc]
    gcongr
    exact hB ξ hξ
  calc _ = (Lp.eHomogeneousSobolevNorm f s ^ 2) ^ (2⁻¹ : ℝ) := (sq_rpow_inv_two _).symm
    _ ≤ (K * X) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = NNReal.sqrt K * X ^ (2⁻¹ : ℝ) := coe_mul_rpow_inv_two K X

end ContDiffBump
