/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Interval

/-!
# The short-time Fourier transform of indicators

For sets `s` and `t` of finite volume, the coefficient at `(x, ω)` of the signal `𝟙_t` with the
window `𝟙_s` is the Fourier transform at `ω` of the indicator of the overlap `t ∩ (s + x)`.

On the line the overlap of two intervals is an interval, whose indicator has Fourier transform
of modulus `L |sinc (π L ω)|`, with `L` its length. For equal intervals `[a, b]` the length is the
positive part of `b - a - |x|`. At positions where `L` is positive, the modulus of the coefficient
decays only like `|ω|⁻¹` in the frequency. Elsewhere it is zero.

## Main results

* `TauCeti.TimeFrequencyAnalysis.stft_indicatorConstLp`: the coefficient of two indicators.
* `TauCeti.TimeFrequencyAnalysis.norm_stft_indicatorConstLp_Icc`: its modulus for two intervals.
* `TauCeti.TimeFrequencyAnalysis.norm_stft_indicatorConstLp_Icc_self`: its modulus for two equal
  intervals.
-/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform ComplexConjugate Real

namespace TauCeti.TimeFrequencyAnalysis

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s t : Set E}

/-- The short-time Fourier transform of the indicator of `t` with the indicator of `s` as window.
At position `x` it is the Fourier transform of the indicator of `t ∩ (s + x)`, times the constant
value of the signal and the conjugate of that of the window. -/
theorem stft_indicatorConstLp (hs : MeasurableSet s) (hs' : volume s ≠ ∞) (ht : MeasurableSet t)
    (ht' : volume t ≠ ∞) (c d : ℂ) (x ω : E) :
    stft (indicatorConstLp 2 hs hs' c) (indicatorConstLp 2 ht ht' d) (x, ω) =
      d * conj c * 𝓕 ((t ∩ (· - x) ⁻¹' s).indicator (1 : E → ℂ)) ω := by
  rw [stft_eq_fourier, ← smul_eq_mul, ← Pi.smul_apply, ← Real.fourier_const_smul]
  refine Real.fourier_congr_ae ?_ ω
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := ht') (c := d),
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hs') (c := c))] with y hy hy'
  simp only [Function.comp_apply] at hy'
  rw [hy, hy']
  by_cases h : y ∈ t <;> by_cases h' : y - x ∈ s <;> simp [h, h']

end General

/-- The modulus of the short-time Fourier transform of the indicator of `[a', b']` with the
indicator of `[a, b]` as window. At position `x` it is `L |sinc (π L ω)|` up to the constant values,
where `L` is the length of the overlap of `[a', b']` and `[a + x, b + x]`. -/
theorem norm_stft_indicatorConstLp_Icc (a b a' b' : ℝ) (c d : ℂ) (x ω : ℝ) :
    ‖stft (indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b)) measure_Icc_lt_top.ne c)
      (indicatorConstLp 2 (measurableSet_Icc (a := a') (b := b')) measure_Icc_lt_top.ne d)
        (x, ω)‖ =
      ‖d‖ * ‖c‖ * ((min b' (b + x) - max a' (a + x))⁺ *
        |Real.sinc (π * (min b' (b + x) - max a' (a + x))⁺ * ω)|) := by
  rw [stft_indicatorConstLp, norm_mul, norm_mul, RCLike.norm_conj, preimage_sub_const_Icc,
    Icc_inter_Icc]
  congr 1
  rcases le_or_gt (max a' (a + x)) (min b' (b + x)) with h | h
  · rw [norm_fourier_indicator_Icc_one h, posPart_of_nonneg (sub_nonneg.2 h)]
  · simp [posPart_of_nonpos (sub_nonpos.2 h.le), Icc_eq_empty_of_lt h, Real.fourier_eq]

/-- The modulus of the short-time Fourier transform of the indicator of `[a, b]` with itself as
window. At position `x` it is `L |sinc (π L ω)|` up to the constant values, where
`L = (b - a - |x|)⁺` is the length of the overlap of `[a, b]` and `[a + x, b + x]`. -/
theorem norm_stft_indicatorConstLp_Icc_self (a b : ℝ) (c d : ℂ) (x ω : ℝ) :
    ‖stft (indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b)) measure_Icc_lt_top.ne c)
      (indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b)) measure_Icc_lt_top.ne d)
        (x, ω)‖ =
      ‖d‖ * ‖c‖ * ((b - a - |x|)⁺ * |Real.sinc (π * (b - a - |x|)⁺ * ω)|) := by
  have h : min b (b + x) - max a (a + x) = b - a - |x| := by
    rcases le_total 0 x with hx | hx
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hx]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos hx]; ring
  rw [norm_stft_indicatorConstLp_Icc, h]

end TauCeti.TimeFrequencyAnalysis
