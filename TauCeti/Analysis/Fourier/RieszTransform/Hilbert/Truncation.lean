/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Interval
public import TauCeti.Analysis.SpecialFunctions.SineIntegral
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Integral.OddSymmetric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier transforms of truncated Hilbert kernels

The integrable kernel obtained by restricting `1 / (π t)` to `ε ≤ |t| ≤ R` has Fourier
transform `-(2i/π) (Si (2πξR) - Si (2πξε))`. Its modulus is at most two for
`0 < ε`, and its transform tends to `-i sign ξ` as the two cutoffs tend independently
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
def truncatedHilbertKernel (ε R : ℝ) : ℝ → ℂ :=
  {t | ε ≤ |t| ∧ |t| ≤ R}.indicator fun t ↦ ((Real.pi * t)⁻¹ : ℝ)

/-- The pointwise formula for the truncated Hilbert kernel. -/
@[simp]
theorem truncatedHilbertKernel_apply (ε R t : ℝ) :
    truncatedHilbertKernel ε R t =
      if ε ≤ |t| ∧ |t| ≤ R then (((Real.pi * t)⁻¹ : ℝ) : ℂ) else 0 := by
  classical
  simp only [truncatedHilbertKernel, indicator_apply, mem_ofPred_eq]

/-- Integrating against the truncated Hilbert kernel gives the real-scalar Hilbert integral
on the closed annulus, for arbitrary cutoffs and complex normed-space data. -/
theorem integral_truncatedHilbertKernel_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (ε R : ℝ) (f : ℝ → E) :
    (∫ t, truncatedHilbertKernel ε R t • f t) =
      ∫ t in {t | ε ≤ |t| ∧ |t| ≤ R}, (Real.pi * t)⁻¹ • f t := by
  have hs : MeasurableSet {t : ℝ | ε ≤ |t| ∧ |t| ≤ R} := by measurability
  simp only [truncatedHilbertKernel, ← indicator_smul_left, integral_indicator hs,
    Complex.coe_smul]

/-- The truncation is zero when the cutoffs are in reverse order. -/
theorem truncatedHilbertKernel_eq_zero_of_lt {ε R : ℝ} (hRε : R < ε) :
    truncatedHilbertKernel ε R = 0 := by
  ext t
  simp only [truncatedHilbertKernel_apply, Pi.zero_apply]
  split_ifs with ht
  · linarith [ht.1, ht.2]
  · rfl

/-- The truncated Hilbert kernel is odd, for arbitrary cutoffs. -/
theorem truncatedHilbertKernel_neg (ε R t : ℝ) :
    truncatedHilbertKernel ε R (-t) = -truncatedHilbertKernel ε R t := by
  simp only [truncatedHilbertKernel_apply, abs_neg, mul_neg, inv_neg, Complex.ofReal_neg]
  split_ifs <;> simp

/-- Closed and strict annular cutoffs of the Hilbert kernel agree almost everywhere. -/
theorem truncatedHilbertKernel_ae_eq_indicator (ε R : ℝ) :
    truncatedHilbertKernel ε R =ᵐ[volume]
      {t | ε < |t| ∧ |t| < R}.indicator (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) := by
  filter_upwards [volume.ae_ne ε, volume.ae_ne (-ε), volume.ae_ne R, volume.ae_ne (-R)]
    with t htε htε' htR htR'
  have hε : |t| ≠ ε := by
    intro h
    exact (eq_or_eq_neg_of_abs_eq h).elim htε htε'
  have hR : |t| ≠ R := by
    intro h
    exact (eq_or_eq_neg_of_abs_eq h).elim htR htR'
  simp only [truncatedHilbertKernel_apply, indicator_apply, mem_ofPred_eq]
  split_ifs <;> grind

/-- The Fourier symbol is the integral over the strict annulus used for principal values. -/
theorem fourier_truncatedHilbertKernel_eq_integral (ε R ξ : ℝ) :
    𝓕 (truncatedHilbertKernel ε R) ξ =
      ∫ t in {t | ε < |t| ∧ |t| < R},
        Complex.exp (↑(-2 * Real.pi * t * ξ) * I) * (((Real.pi * t)⁻¹ : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ t, Complex.exp (↑(-2 * Real.pi * t * ξ) * I) •
        ({t | ε < |t| ∧ |t| < R}.indicator
          (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ))) t :=
      integral_congr_ae (by
        filter_upwards [truncatedHilbertKernel_ae_eq_indicator ε R] with t ht
        rw [ht])
    _ = _ := by
      rw [← indicator_smul, integral_indicator]
      · simp only [smul_eq_mul]
      · exact (isOpen_lt continuous_const continuous_abs).measurableSet.inter
          (isOpen_lt continuous_abs continuous_const).measurableSet

private theorem truncatedHilbertKernel_eq_add {ε R : ℝ} (hε : 0 < ε) :
    truncatedHilbertKernel ε R =
      (Icc ε R).indicator (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) +
      (Icc (-R) (-ε)).indicator (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) := by
  ext t
  simp only [truncatedHilbertKernel_apply, Pi.add_apply, indicator_apply, mem_Icc]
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
theorem integrable_truncatedHilbertKernel {ε R : ℝ} (hε : 0 < ε) :
    Integrable (truncatedHilbertKernel ε R) := by
  by_cases hεR : ε ≤ R
  · obtain ⟨hp, hn⟩ := hilbertKernel_intervalIntegrable_parts hε hεR
    rw [truncatedHilbertKernel_eq_add hε]
    exact (((intervalIntegrable_iff_integrableOn_Icc_of_le hεR).mp hp).integrable_indicator
      measurableSet_Icc).add
      (((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hεR)).mp hn).integrable_indicator
        measurableSet_Icc)
  · rw [truncatedHilbertKernel_eq_zero_of_lt (lt_of_not_ge hεR)]
    exact integrable_zero _ _ _

private theorem hilbertKernel_exp_sub (ξ t : ℝ) :
    Complex.exp (↑(-2 * Real.pi * t * ξ) * I) * (((Real.pi * t)⁻¹ : ℝ) : ℂ) -
      Complex.exp (↑(2 * Real.pi * t * ξ) * I) * (((Real.pi * t)⁻¹ : ℝ) : ℂ) =
        -(2 * I / Real.pi) * ((Real.sin (2 * Real.pi * ξ * t) / t : ℝ) : ℂ) := by
  have hcomm : 2 * Real.pi * t * ξ = 2 * Real.pi * ξ * t := by ring
  simp only [neg_mul, hcomm, Complex.ofReal_neg]
  rw [← neg_mul]
  rw [← sub_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  push_cast
  field_simp
  ring

private theorem fourier_truncatedHilbertKernel_integral {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) :
    𝓕 (truncatedHilbertKernel ε R) ξ =
      -(2 * I / Real.pi) * ((∫ t in ε..R, Real.sin (2 * Real.pi * ξ * t) / t : ℝ) : ℂ) := by
  obtain ⟨hp, hn⟩ := hilbertKernel_intervalIntegrable_parts hε hεR
  have hpI := (intervalIntegrable_iff_integrableOn_Icc_of_le hεR).mp hp
  have hnI := (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hεR)).mp hn
  have hi (v : ℝ) : IntervalIntegrable
      (fun t ↦ Complex.exp (↑(-2 * Real.pi * t * v) * I) *
        (((Real.pi * t)⁻¹ : ℝ) : ℂ)) volume ε R :=
    hp.continuousOn_mul (by fun_prop)
  have hiNeg : IntervalIntegrable
      (fun t ↦ Complex.exp (↑(2 * Real.pi * t * ξ) * I) *
        (((Real.pi * t)⁻¹ : ℝ) : ℂ)) volume ε R := by
    simpa only [mul_neg, neg_mul, neg_neg] using hi (-ξ)
  have hneg : (∫ t in (-R)..(-ε), Complex.exp (↑(-2 * Real.pi * t * ξ) * I) *
      (((Real.pi * t)⁻¹ : ℝ) : ℂ)) =
      -(∫ t in ε..R, Complex.exp (↑(2 * Real.pi * t * ξ) * I) *
        (((Real.pi * t)⁻¹ : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_comp_neg]
    simp [mul_neg, neg_mul, inv_neg, intervalIntegral.integral_neg]
  rw [truncatedHilbertKernel_eq_add hε,
    (Integrable.fourier_add (hpI.integrable_indicator measurableSet_Icc)
      (hnI.integrable_indicator measurableSet_Icc)), Pi.add_apply,
    fourier_indicator_Icc_eq_intervalIntegral hεR,
    fourier_indicator_Icc_eq_intervalIntegral (neg_le_neg hεR)]
  simp only [smul_eq_mul]
  rw [hneg, ← sub_eq_add_neg, ← intervalIntegral.integral_sub (hi ξ) hiNeg,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ hilbertKernel_exp_sub ξ t

/-- The Fourier transform of the annular Hilbert kernel is a difference of sine integrals. -/
theorem fourier_truncatedHilbertKernel {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) :
    𝓕 (truncatedHilbertKernel ε R) ξ = -(2 * I / Real.pi) *
      ((Real.sineIntegral (2 * Real.pi * ξ * R) -
        Real.sineIntegral (2 * Real.pi * ξ * ε) : ℝ) : ℂ) := by
  rw [fourier_truncatedHilbertKernel_integral hε hεR, Real.integral_sin_mul_div_eq_sub]

/-- The truncated Hilbert kernel has zero Fourier coefficient at the origin.
This form is for rewriting; simplification uses `Real.fourier_apply_zero` first. -/
theorem fourier_truncatedHilbertKernel_zero (ε R : ℝ) :
    𝓕 (truncatedHilbertKernel ε R) 0 = 0 := by
  rw [Real.fourier_apply_zero]
  exact integral_eq_zero_of_odd (Filter.Eventually.of_forall (truncatedHilbertKernel_neg ε R))

/-- Every positive annular truncation has Fourier multiplier symbol bounded in modulus by two. -/
theorem norm_fourier_truncatedHilbertKernel_le {ε R : ℝ}
    (hε : 0 < ε) (ξ : ℝ) :
    ‖𝓕 (truncatedHilbertKernel ε R) ξ‖ ≤ 2 := by
  by_cases hεR : ε ≤ R
  swap
  · rw [truncatedHilbertKernel_eq_zero_of_lt (lt_of_not_ge hεR),
      Real.fourier_real_eq_integral_exp_smul]
    simp
  have hR : 0 < R := hε.trans_le hεR
  have hpos (u : ℝ) (hu : 0 ≤ u) :
      |Real.sineIntegral (2 * Real.pi * u * R) -
        Real.sineIntegral (2 * Real.pi * u * ε)| ≤ Real.pi := by
    exact (Real.abs_sineIntegral_sub_le_of_nonneg (by positivity) (by positivity)).trans
      Real.sineIntegral_pi_le_pi
  have hdiff : |Real.sineIntegral (2 * Real.pi * ξ * R) -
      Real.sineIntegral (2 * Real.pi * ξ * ε)| ≤ Real.pi := by
    rcases le_or_gt 0 ξ with hξ | hξ
    · exact hpos ξ hξ
    · simpa only [mul_neg, neg_mul, Real.sineIntegral_neg, neg_sub_neg, abs_sub_comm]
        using hpos (-ξ) (by linarith)
  rw [fourier_truncatedHilbertKernel hε hεR, norm_mul, norm_neg, norm_div, norm_mul]
  simp only [norm_ofNat, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc
    2 / Real.pi * |Real.sineIntegral (2 * Real.pi * ξ * R) -
        Real.sineIntegral (2 * Real.pi * ξ * ε)| ≤ 2 / Real.pi * Real.pi := by gcongr
    _ = 2 := div_mul_cancel₀ _ Real.pi_ne_zero

/-- The Fourier symbols converge to `-i sign ξ` as the inner and outer cutoffs tend
independently to zero and infinity. This includes the zero frequency, where all symbols vanish. -/
theorem tendsto_fourier_truncatedHilbertKernel (ξ : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ 𝓕 (truncatedHilbertKernel q.1 q.2) ξ)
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
    simpa only [Function.comp_def, mul_comm q.2] using
      (fourier_truncatedHilbertKernel hq.1.1 (hq.1.2.le.trans hq.2) ξ).symm

end TauCeti
