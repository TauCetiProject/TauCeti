/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Interval
public import TauCeti.Analysis.SpecialFunctions.SineIntegral
import TauCeti.Analysis.Fourier.Continuous

/-!
# Fourier transforms of truncated Hilbert kernels

The integrable kernel obtained by restricting `1 / (π t)` to `ε ≤ |t| ≤ R` has Fourier
transform `-(2i/π) (Si (2πξR) - Si (2πξε))`. Its modulus is at most two for
`0 < ε ≤ R`, and its transform tends to `-i sign ξ` as the two cutoffs tend independently
to zero and infinity. These scalar identities identify the normalization and sign of the
principal-value Hilbert transform on inverse Fourier tests. Endpoint choices at the four
cutoff points do not affect the integral.

The sine-integral estimates are supplied by `Real.sineIntegral`; no convergence of
Banach-valued principal values is assumed here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  §§5.1–5.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform

namespace TauCeti

/-- The Hilbert kernel `1 / (π t)`, cut off to the closed annulus `ε ≤ |t| ≤ R`. -/
def hilbertTruncatedKernel (ε R : ℝ) : ℝ → ℂ :=
  {t | ε ≤ |t| ∧ |t| ≤ R}.indicator fun t ↦ ((Real.pi * t)⁻¹ : ℝ)

/-- The pointwise formula for the truncated Hilbert kernel. -/
@[simp]
theorem hilbertTruncatedKernel_apply (ε R t : ℝ) :
    hilbertTruncatedKernel ε R t =
      if ε ≤ |t| ∧ |t| ≤ R then (((Real.pi * t)⁻¹ : ℝ) : ℂ) else 0 := by
  classical
  simp only [hilbertTruncatedKernel, indicator_apply, mem_ofPred_eq]

private theorem hilbertTruncatedKernel_eq_add {ε R : ℝ} (hε : 0 < ε) :
    hilbertTruncatedKernel ε R =
      (Icc ε R).indicator (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) +
      (Icc (-R) (-ε)).indicator (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) := by
  ext t
  simp only [hilbertTruncatedKernel_apply, Pi.add_apply, indicator_apply, mem_Icc]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    split_ifs <;> grind
  · rw [abs_of_neg ht]
    split_ifs <;> grind

private theorem hilbertKernel_intervalIntegrable_parts {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    IntervalIntegrable (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) volume ε R ∧
      IntervalIntegrable (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) volume (-R) (-ε) := by
  have hp : ContinuousOn (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) (Icc ε R) := by
    fun_prop (disch := intro t ht; exact mul_ne_zero Real.pi_ne_zero (by linarith [ht.1]))
  have hn : ContinuousOn (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) (Icc (-R) (-ε)) := by
    fun_prop (disch := intro t ht; exact mul_ne_zero Real.pi_ne_zero (by linarith [ht.2]))
  constructor
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hεR] using hp
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (neg_le_neg hεR)] using hn

/-- Every positive, finite annular truncation of the Hilbert kernel is integrable. -/
theorem integrable_hilbertTruncatedKernel {ε R : ℝ} (hε : 0 < ε) :
    Integrable (hilbertTruncatedKernel ε R) := by
  by_cases hεR : ε ≤ R
  · obtain ⟨hp, hn⟩ := hilbertKernel_intervalIntegrable_parts hε hεR
    rw [hilbertTruncatedKernel_eq_add hε]
    exact (((intervalIntegrable_iff_integrableOn_Icc_of_le hεR).mp hp).integrable_indicator
      measurableSet_Icc).add
      (((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hεR)).mp hn).integrable_indicator
        measurableSet_Icc)
  · have hz : hilbertTruncatedKernel ε R = 0 := by
      ext t
      simp only [hilbertTruncatedKernel_apply, Pi.zero_apply]
      split_ifs with ht
      · linarith [ht.1, ht.2]
      · rfl
    rw [hz]
    exact integrable_zero _ _ _

private theorem fourier_hilbertTruncatedKernel_integral {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) :
    𝓕 (hilbertTruncatedKernel ε R) ξ =
      -(2 * I / Real.pi) * ((∫ t in ε..R, Real.sin (2 * Real.pi * ξ * t) / t : ℝ) : ℂ) := by
  let k : ℝ → ℂ := fun t ↦ ((Real.pi * t)⁻¹ : ℝ)
  obtain ⟨hp, hn⟩ := hilbertKernel_intervalIntegrable_parts hε hεR
  have hpI := (intervalIntegrable_iff_integrableOn_Icc_of_le hεR).mp hp
  have hnI := (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hεR)).mp hn
  have hi (v : ℝ) : IntervalIntegrable
      (fun t ↦ Complex.exp (↑(-2 * Real.pi * t * v) * I) * k t) volume ε R :=
    hp.continuousOn_mul (by fun_prop)
  rw [hilbertTruncatedKernel_eq_add hε,
    (Integrable.fourier_add (hpI.integrable_indicator measurableSet_Icc)
      (hnI.integrable_indicator measurableSet_Icc)), Pi.add_apply,
    fourier_indicator_Icc_eq_intervalIntegral hεR,
    fourier_indicator_Icc_eq_intervalIntegral (neg_le_neg hεR)]
  rw [← intervalIntegral.integral_comp_neg]
  simp only [smul_eq_mul, mul_neg, inv_neg, Complex.ofReal_neg]
  rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
  dsimp only [k] at hi
  simp only [neg_mul] at hi ⊢
  have hiNeg := hi (-ξ)
  simp only [mul_neg, neg_neg] at hiNeg ⊢
  rw [← intervalIntegral.integral_sub (hi ξ) hiNeg, ← neg_mul,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hcomm : 2 * Real.pi * t * ξ = 2 * Real.pi * ξ * t := by ring
  rw [hcomm,
    ← sub_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  field_simp; ring

/-- The Fourier transform of the annular Hilbert kernel is a difference of sine integrals. -/
theorem fourier_hilbertTruncatedKernel {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) :
    𝓕 (hilbertTruncatedKernel ε R) ξ = -(2 * I / Real.pi) *
      ((Real.sineIntegral (2 * Real.pi * ξ * R) -
        Real.sineIntegral (2 * Real.pi * ξ * ε) : ℝ) : ℂ) := by
  rw [fourier_hilbertTruncatedKernel_integral hε hεR, Real.integral_sin_mul_div_eq_sub]

/-- The truncated Hilbert kernel has zero Fourier coefficient at the origin.
This form is for rewriting; simplification uses `Real.fourier_apply_zero` first. -/
theorem fourier_hilbertTruncatedKernel_zero {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    𝓕 (hilbertTruncatedKernel ε R) 0 = 0 := by
  simp [fourier_hilbertTruncatedKernel hε hεR]

/-- Every positive annular truncation has Fourier multiplier symbol bounded in modulus by two. -/
theorem norm_fourier_hilbertTruncatedKernel_le {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) :
    ‖𝓕 (hilbertTruncatedKernel ε R) ξ‖ ≤ 2 := by
  have hSi : Real.sineIntegral Real.pi ≤ Real.pi := by
    have heq : Real.sineIntegral Real.pi = ∫ t in (0 : ℝ)..Real.pi, Real.sinc t := by
      simpa using (Real.integral_sinc_eq_sub 0 Real.pi).symm
    rw [heq]
    simpa using intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
      (Real.continuous_sinc.intervalIntegrable 0 Real.pi)
      (continuous_const.intervalIntegrable 0 Real.pi)
      (fun t _ ↦ Real.sinc_le_one t)
  have hR : 0 < R := hε.trans_le hεR
  have hpos (u : ℝ) (hu : 0 ≤ u) :
      |Real.sineIntegral (2 * Real.pi * u * R) -
        Real.sineIntegral (2 * Real.pi * u * ε)| ≤ Real.pi := by
    have h₁ := Real.sineIntegral_nonneg (show 0 ≤ 2 * Real.pi * u * R by positivity)
    have h₂ := Real.sineIntegral_nonneg (show 0 ≤ 2 * Real.pi * u * ε by positivity)
    have h₃ := (Real.sineIntegral_le_sineIntegral_pi (2 * Real.pi * u * R)).trans hSi
    have h₄ := (Real.sineIntegral_le_sineIntegral_pi (2 * Real.pi * u * ε)).trans hSi
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hdiff : |Real.sineIntegral (2 * Real.pi * ξ * R) -
      Real.sineIntegral (2 * Real.pi * ξ * ε)| ≤ Real.pi := by
    rcases le_or_gt 0 ξ with hξ | hξ
    · exact hpos ξ hξ
    · simpa only [mul_neg, neg_mul, Real.sineIntegral_neg, neg_sub_neg, abs_sub_comm]
        using hpos (-ξ) (by linarith)
  rw [fourier_hilbertTruncatedKernel hε hεR, norm_mul, norm_neg, norm_div, norm_mul]
  simp only [norm_ofNat, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc
    2 / Real.pi * |Real.sineIntegral (2 * Real.pi * ξ * R) -
        Real.sineIntegral (2 * Real.pi * ξ * ε)| ≤ 2 / Real.pi * Real.pi := by gcongr
    _ = 2 := div_mul_cancel₀ _ Real.pi_ne_zero

/-- The Fourier symbols converge to `-i sign ξ` as the inner and outer cutoffs tend
independently to zero and infinity. This includes the zero frequency, where all symbols vanish. -/
theorem tendsto_fourier_hilbertTruncatedKernel (ξ : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ 𝓕 (hilbertTruncatedKernel q.1 q.2) ξ)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-I * (Real.sign ξ : ℂ))) := by
  have hR := (Real.tendsto_sineIntegral_mul_atTop (2 * Real.pi * ξ)).comp
    (tendsto_snd : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝[>] 0 ×ˢ atTop) atTop)
  have hε := Real.continuous_sineIntegral.continuousAt.tendsto.comp
    (((tendsto_fst : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[>] 0 ×ˢ atTop) (𝓝[>] 0))
      |>.mono_right nhdsWithin_le_nhds).const_mul (2 * Real.pi * ξ))
  simp only [mul_zero, Real.sineIntegral_zero] at hε
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hR.sub hε)).const_mul
    (-(2 * I / Real.pi))
  have hs : Real.sign (2 * Real.pi * ξ) = Real.sign ξ := by
    rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
    · rw [Real.sign_of_neg hξ, Real.sign_of_neg (by nlinarith [Real.pi_pos])]
    · simp
    · rw [Real.sign_of_pos hξ, Real.sign_of_pos (by positivity)]
  simp only [sub_zero, hs, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at h
  convert h.congr' ?_ using 1
  · field_simp
  · filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
      (eventually_ge_atTop (1 : ℝ))] with q hq
    simpa [Function.comp_def, mul_comm q.2] using
      (fourier_hilbertTruncatedKernel hq.1.1 (hq.1.2.le.trans hq.2) ξ).symm

end TauCeti
