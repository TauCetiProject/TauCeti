/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Gaussian
public import TauCeti.Analysis.Fourier.STFT.Indicator
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.Fourier.STFT.Schwartz
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments
import TauCeti.Data.Nat.Choose.Central
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod

/-!
# The first moment of a spectrogram

For a window `g`, consider the first moment `∫ ‖u‖ |V_g g(u)|² du` over phase space, with `‖u‖`
the Euclidean norm. Windows for which it is finite form the class `M*` of Abreu, Gröchenig and
Romero. For such windows they bound the error in counting the eigenvalues of a time-frequency
localization operator by a constant times this moment times the perimeter of the region.

Every Schwartz window belongs to this class, and for the unit Gaussian in dimension `d` the first
moment is `d (2d choose d) / 4 ^ d`. Not every window in `L²` belongs to it. The coefficient of two
intervals on the line decays only like `|ω|⁻¹` in the frequency `ω`, for all positions in an open
set, and its first moment diverges.

Phase space is the product `E × E`, whose norm is the supremum norm. The Euclidean norm of a phase
point `u` is therefore written `‖WithLp.toLp 2 u‖`.

## Main results

* `TauCeti.TimeFrequencyAnalysis.integrable_norm_toLp_pow_mul_norm_stft_toLp_sq`: for Schwartz
  signal and window all moments of the squared coefficient are finite.
* `TauCeti.TimeFrequencyAnalysis.integrable_norm_toLp_mul_norm_stft_toLp_sq`: every Schwartz window
  has a finite first moment.
* `TauCeti.TimeFrequencyAnalysis.integral_norm_toLp_mul_norm_stft_unitGaussian_sq`: the first
  moment of the unit Gaussian window.
* `TauCeti.TimeFrequencyAnalysis.not_integrable_norm_toLp_mul_norm_stft_indicatorConstLp_Icc_sq`:
  the first moment of the squared coefficient of two nondegenerate intervals is infinite.
  `TauCeti.TimeFrequencyAnalysis.not_integrable_abs_snd_mul_norm_stft_indicatorConstLp_Icc_sq` is
  the corresponding statement for the frequency variable alone.

## References

* L. D. Abreu, K. Gröchenig and J. L. Romero, *On accumulated spectrograms*,
  [arXiv:1404.7713v2](https://arxiv.org/pdf/1404.7713v2), condition (7) and the class `M*`, p. 4,
  and Proposition 3.4, p. 12.
-/

public section

open MeasureTheory Module Set
open scoped Nat Real SchwartzMap

namespace TauCeti.TimeFrequencyAnalysis

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a Schwartz signal and a Schwartz window, the squared modulus of the short-time Fourier
transform has finite moments of every order. -/
theorem integrable_norm_toLp_pow_mul_norm_stft_toLp_sq (g f : 𝓢(E, ℂ)) (k : ℕ) :
    Integrable fun u : E × E ↦
      ‖WithLp.toLp 2 u‖ ^ k * ‖stft (g.toLp 2 volume) (f.toLp 2 volume) u‖ ^ 2 := by
  rw [Measure.volume_eq_prod]
  exact ((stftSchwartz g f).integrable_norm_pow_mul_norm_sq k).comp_toLp_prod.congr
    (.of_forall fun ⟨x, ω⟩ ↦ by simp only [stftSchwartz_apply])

/-- Every Schwartz window satisfies the first-moment condition
`∫ ‖u‖ |V_g g(u)|² du < ∞`. Compare Abreu–Gröchenig–Romero, *On accumulated spectrograms*, (7),
p. 4. -/
theorem integrable_norm_toLp_mul_norm_stft_toLp_sq (g : 𝓢(E, ℂ)) :
    Integrable fun u : E × E ↦
      ‖WithLp.toLp 2 u‖ * ‖stft (g.toLp 2 volume) (g.toLp 2 volume) u‖ ^ 2 := by
  simpa only [pow_one] using integrable_norm_toLp_pow_mul_norm_stft_toLp_sq g g 1

/-- In dimension `d` the first moment of the spectrogram of the unit Gaussian window is
`d (2d choose d) / 4 ^ d`. -/
theorem integral_norm_toLp_mul_norm_stft_unitGaussian_sq :
    ∫ u : E × E, ‖WithLp.toLp 2 u‖ *
      ‖stft ((unitGaussian E).toLp 2 volume) ((unitGaussian E).toLp 2 volume) u‖ ^ 2 =
        finrank ℝ E * (finrank ℝ E).centralBinom / 4 ^ finrank ℝ E := by
  have hd : finrank ℝ (WithLp 2 (E × E)) = 2 * finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (E × E)).finrank_eq, finrank_prod, two_mul]
  have h := integral_norm_rpow_mul_exp_neg_mul_norm_sq (E := WithLp 2 (E × E)) (q := 1)
    Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ (WithLp 2 (E × E)))])
  simp only [Real.rpow_one, hd] at h
  simp_rw [norm_stft_unitGaussian_sq]
  rw [(WithLp.volume_preserving_toLp E E).integral_comp
      (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding
      (fun z ↦ ‖z‖ * Real.exp (-π * ‖z‖ ^ 2)), h, div_self Real.pi_ne_zero, Real.one_rpow,
    one_mul, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_cancel_left₀ _ two_ne_zero,
    Real.Gamma_nat_add_half_eq_factorial, ← Real.sqrt_eq_rpow,
    ← Nat.centralBinom_mul_factorial_mul_factorial]
  rcases (finrank ℝ E).eq_zero_or_pos with h0 | h0
  · simp [h0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 h0
  rw [hm, Nat.cast_add_one, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
  push_cast
  field_simp

end Euclidean

section Interval

variable {a b a' b' : ℝ} {c d : ℂ}

/-- For two nondegenerate intervals with nonzero constant values, the squared modulus of the
short-time Fourier transform has infinite first moment in the frequency variable. -/
theorem not_integrable_abs_snd_mul_norm_stft_indicatorConstLp_Icc_sq (hab : a < b) (hab' : a' < b')
    (hc : c ≠ 0) (hd : d ≠ 0) :
    ¬ Integrable fun u : ℝ × ℝ ↦ |u.2| *
      ‖stft (indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b)) measure_Icc_lt_top.ne c)
        (indicatorConstLp 2 (measurableSet_Icc (a := a') (b := b')) measure_Icc_lt_top.ne d) u‖
          ^ 2 := by
  intro h
  rw [Measure.volume_eq_prod] at h
  -- For positions `x` in an open interval, `[a', b']` and `[a + x, b + x]` overlap in an interval
  -- of positive length.
  obtain ⟨x, hx, hxi⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((Measure.measure_Ioo_pos volume).2 (by linarith : a' - b < b' - a)).ne'
    (ae_restrict_of_ae h.prod_right_ae)
  have hL : max a' (a + x) < min b' (b + x) :=
    max_lt (lt_min hab' (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  refine not_integrable_abs_mul_norm_fourier_indicator_Icc_sq hL <|
    (hxi.const_mul ((‖d‖ * ‖c‖) ^ 2)⁻¹).congr (.of_forall fun ω ↦ ?_)
  have hc' := norm_ne_zero_iff.2 hc
  have hd' := norm_ne_zero_iff.2 hd
  simp only [stft_indicatorConstLp, preimage_sub_const_Icc, Icc_inter_Icc, norm_mul,
    RCLike.norm_conj, mul_pow]
  field_simp

/-- For two nondegenerate intervals with nonzero constant values, the squared modulus of the
short-time Fourier transform has infinite first moment over phase space. In particular the window
`𝟙_[0,1]` on the line fails the first-moment condition `∫ ‖u‖ |V_g g(u)|² du < ∞`. -/
theorem not_integrable_norm_toLp_mul_norm_stft_indicatorConstLp_Icc_sq (hab : a < b)
    (hab' : a' < b') (hc : c ≠ 0) (hd : d ≠ 0) :
    ¬ Integrable fun u : ℝ × ℝ ↦ ‖WithLp.toLp 2 u‖ *
      ‖stft (indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b)) measure_Icc_lt_top.ne c)
        (indicatorConstLp 2 (measurableSet_Icc (a := a') (b := b')) measure_Icc_lt_top.ne d) u‖
          ^ 2 := by
  refine fun h ↦ not_integrable_abs_snd_mul_norm_stft_indicatorConstLp_Icc_sq hab hab' hc hd
    (h.mono' ?_ (.of_forall fun u ↦ ?_))
  · exact (continuous_snd.abs.mul ((continuous_stft _ _).norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact WithLp.norm_snd_le _ (WithLp.toLp 2 u)

end Interval

end TauCeti.TimeFrequencyAnalysis
