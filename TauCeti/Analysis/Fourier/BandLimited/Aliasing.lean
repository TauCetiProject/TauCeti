/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import TauCeti.Analysis.Fourier.BandLimited
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.RealFrequencySeries
import TauCeti.MeasureTheory.Function.ToIntervalMod

/-!
# The aliasing error of the sampling series

Let `G : ℝ → ℂ` be integrable, `f = 𝓕⁻ G` and `W > 0`. The spectrum of `f` need not lie in
`[-W, W]`, so the sampling series `∑ f(n/2W) sinc(π(2Wt - n))` need not return `f(t)`. Its symmetric
partial sums still converge at every real `t`: the limit is the inverse Fourier integral in which
every frequency `ξ` is replaced by its alias `ξ'`, the representative of `ξ` modulo `2W` in
`(-W, W]`. Frequencies in the band are their own aliases, so the error is an integral over
`|ξ| > W` of `G` against a difference of two unimodular factors, and

`‖f(t) - lim_N S_N(t)‖ ≤ 2 ∫_{|ξ| > W} ‖G(ξ)‖ dξ`.

The constant `2` is optimal. If `G` vanishes almost everywhere off the band the bound is
`0`, which is the sampling theorem for the inverse Fourier transform of an integrable band-limited
spectrum; compare `TauCeti.IsBandLimited.tendstoUniformly_samplingSum`, where the spectrum is
square-integrable and the convergence is unconditional.

The limit is taken along the symmetric index sets `{-N, …, N}`: for integrable `G` the series need
not converge unconditionally.

## Main results

* `TauCeti.tendsto_samplingSum_fourierInv`: the limit of the sampling series is the inverse Fourier
  integral of `G` at the aliased frequencies.
* `TauCeti.exists_tendsto_samplingSum_norm_sub_le`: Brown's bound for the aliasing error.
* `TauCeti.exists_norm_fourierInv_sub_eq_two_mul_integral`: the constant `2` is attained.
* `TauCeti.tendsto_samplingSum_fourierInv_of_ae_eq_zero`: the sampling theorem for an integrable
  spectrum in the band.

## References

* J. L. Brown, Jr., *On the error in reconstructing a non-bandlimited function by means of the
  bandpass sampling theorem*, J. Math. Anal. Appl. 18 (1967), 75–84, Theorem 1.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform Real

namespace TauCeti

variable {G : ℝ → ℂ} {W : ℝ}

/-- A finite sampling sum of `𝓕⁻ G` is the integral of `G` against a partial sum of the Fourier
series of an exponential. -/
private theorem samplingSum_fourierInv_eq_integral (hG : Integrable G) (S : Finset ℤ) (t : ℝ) :
    samplingSum W (𝓕⁻ G) S t =
      ∫ ξ, (∑ n ∈ S, (Real.sinc (π * (2 * W * t - n)) : ℂ) * cexp (n * (π * ξ / W : ℝ) * I)) •
        G ξ := by
  have hint (n : ℤ) : Integrable fun ξ ↦
      ((Real.sinc (π * (2 * W * t - n)) : ℂ) * cexp (n * (π * ξ / W : ℝ) * I)) • G ξ := by
    have hcont : Continuous fun ξ : ℝ ↦
        (Real.sinc (π * (2 * W * t - n)) : ℂ) * cexp (n * (π * ξ / W : ℝ) * I) := by fun_prop
    refine hG.bdd_smul 1 hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, show (n * (π * ξ / W : ℝ) * I : ℂ) = ((n * (π * ξ / W) : ℝ) : ℂ) * I by
      push_cast; rfl, norm_exp_ofReal_mul_I, mul_one, norm_real]
    exact Real.abs_sinc_le_one _
  simp_rw [samplingSum_apply, Finset.sum_smul]
  rw [integral_finsetSum _ fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Real.fourierInv_eq', mul_comm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul, mul_assoc]
  congr 3
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  rw [div_mul_eq_mul_div, mul_div_mul_comm]
  ring_nf

/-- **The aliasing formula.** For integrable `G` and `W > 0`, the symmetric sampling sums of
`𝓕⁻ G` at rate `2W` converge at every `t` to the inverse Fourier integral of `G` in which the
frequency `ξ` is replaced by its representative modulo `2W` in `(-W, W]`. -/
theorem tendsto_samplingSum_fourierInv (hG : Integrable G) (hW : 0 < W) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ samplingSum W (𝓕⁻ G) (Finset.Icc (-(N : ℤ)) N) t) atTop
      (𝓝 (∫ ξ, 𝐞 (toIocMod (mul_pos two_pos hW) (-W) ξ * t) • G ξ)) := by
  simp_rw [samplingSum_fourierInv_eq_integral hG]
  obtain ⟨C, hC⟩ := exists_norm_sum_sinc_mul_cexp_le (2 * W * t)
  have hcont (N : ℕ) : Continuous fun ξ : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (2 * W * t - n)) : ℂ) * cexp (n * (π * ξ / W : ℝ) * I) := by fun_prop
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ C * ‖G ξ‖)
    (fun N ↦ (hcont N).aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (hG.norm.const_mul C) (fun N ↦ .of_forall fun ξ ↦ ?_) ?_
  · rw [norm_smul]
    gcongr
    exact hC N _
  -- the jumps of the limit function, at the odd multiples of `W`, form a countable set
  filter_upwards [(countable_range fun k : ℤ ↦ W + k * (2 * W)).ae_notMem volume] with ξ hξ
  set η := toIocMod (mul_pos two_pos hW) (-W) ξ
  set k := toIocDiv (mul_pos two_pos hW) (-W) ξ
  have hξη : ξ = η + k * (2 * W) := by
    rw [← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]
  have hmem : η ∈ Ioc (-W) (-W + 2 * W) := toIocMod_mem_Ioc _ _ _
  have hne : η ≠ W := fun h ↦ hξ ⟨k, by rw [hξη, h]⟩
  have hlt : η < W := lt_of_le_of_ne (by linarith [hmem.2]) hne
  have habs : |π * η / W| < π := by
    rw [abs_div, abs_mul, abs_of_pos hW, abs_of_pos Real.pi_pos, div_lt_iff₀ hW]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨hmem.1, hlt⟩) Real.pi_pos
  have h := (tendsto_sum_sinc_mul_cexp (2 * W * t) habs).smul_const (G ξ)
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  convert h using 2 with N
  · congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hphase : (n * (π * ξ / W : ℝ) * I : ℂ) =
        n * (π * η / W : ℝ) * I + ((n * k : ℤ) : ℂ) * (2 * π * I) := by
      rw [hξη]
      push_cast
      field_simp
    rw [hphase, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  · rw [Circle.smul_def, Real.fourierChar_apply]
    congr 2
    push_cast
    field_simp

/-- **Brown's bound for the aliasing error.** For integrable `G` and `W > 0`, the symmetric sampling
sums of `f = 𝓕⁻ G` at rate `2W` converge at every real `t`, and the limit differs from `f(t)` by at
most `2 ∫_{|ξ| > W} ‖G(ξ)‖ dξ`. The constant is optimal, by
`TauCeti.exists_norm_fourierInv_sub_eq_two_mul_integral`. -/
theorem exists_tendsto_samplingSum_norm_sub_le (hG : Integrable G) (hW : 0 < W) (t : ℝ) :
    ∃ L : ℂ, Tendsto (fun N : ℕ ↦ samplingSum W (𝓕⁻ G) (Finset.Icc (-(N : ℤ)) N) t) atTop (𝓝 L) ∧
      ‖𝓕⁻ G t - L‖ ≤ 2 * ∫ ξ in {ξ : ℝ | W < |ξ|}, ‖G ξ‖ := by
  refine ⟨_, tendsto_samplingSum_fourierInv hG hW t, ?_⟩
  set η : ℝ → ℝ := toIocMod (mul_pos two_pos hW) (-W)
  have hset : MeasurableSet {ξ : ℝ | W < |ξ|} := measurableSet_lt measurable_const (by fun_prop)
  have h₁ : Integrable fun ξ ↦ 𝐞 (ξ * t) • G ξ := hG.fourierChar_smul (by fun_prop)
  have h₂ : Integrable fun ξ ↦ 𝐞 (η ξ * t) • G ξ :=
    hG.fourierChar_smul ((measurable_toIocMod _ _).mul_const t).aemeasurable
  rw [Real.fourierInv_eq, ← integral_const_mul, ← integral_indicator hset]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm t]
  rw [← integral_sub h₁ h₂]
  refine norm_integral_le_of_norm_le ((hG.norm.const_mul 2).indicator hset) ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-W))] with ξ hξ
  by_cases h : W < |ξ|
  · rw [indicator_of_mem h, two_mul]
    refine (norm_sub_le _ _).trans_eq ?_
    simp only [Circle.norm_smul]
  · -- a frequency in the band is its own alias
    have hle := abs_le.1 (not_lt.1 h)
    have hself : η ξ = ξ := (toIocMod_eq_self _).2
      ⟨lt_of_le_of_ne hle.1 (Ne.symm hξ), by linarith [hle.2]⟩
    rw [indicator_of_notMem h, hself, sub_self, norm_zero]

/-- **The sampling theorem for an integrable spectrum in the band.** If `G` is integrable and
vanishes at almost every `ξ` with `|ξ| > W`, the symmetric sampling sums of `𝓕⁻ G` at rate `2W`
converge to `𝓕⁻ G` at every real `t`. -/
theorem tendsto_samplingSum_fourierInv_of_ae_eq_zero (hG : Integrable G) (hW : 0 < W)
    (hs : ∀ᵐ ξ, W < |ξ| → G ξ = 0) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ samplingSum W (𝓕⁻ G) (Finset.Icc (-(N : ℤ)) N) t) atTop
      (𝓝 (𝓕⁻ G t)) := by
  obtain ⟨L, hL, hle⟩ := exists_tendsto_samplingSum_norm_sub_le hG hW t
  have hset : MeasurableSet {ξ : ℝ | W < |ξ|} := measurableSet_lt measurable_const (by fun_prop)
  rw [setIntegral_congr_ae hset (g := fun _ ↦ (0 : ℝ))
      (hs.mono fun ξ h hξ ↦ by rw [h hξ, norm_zero]), integral_zero, mul_zero, norm_le_zero_iff,
    sub_eq_zero] at hle
  rwa [hle]

/-- Integrating a function against the character `ξ ↦ 𝐞 (-ξt)` cut off to `(W, 3W]`, when the
product of the two is constant there. -/
private theorem integral_smul_indicator_fourierChar (hW : 0 < W) {u : ℝ → Circle} {t : ℝ} {c : ℂ}
    (h : ∀ ξ ∈ Ioc W (3 * W), (u ξ : ℂ) * 𝐞 (-(ξ * t)) = c) :
    ∫ ξ, u ξ • (Ioc W (3 * W)).indicator (fun ξ ↦ (𝐞 (-(ξ * t)) : ℂ)) ξ = 2 * W * c := by
  have hfun : (fun ξ ↦ u ξ • (Ioc W (3 * W)).indicator (fun ξ ↦ (𝐞 (-(ξ * t)) : ℂ)) ξ) =
      (Ioc W (3 * W)).indicator fun _ ↦ c := by
    funext ξ
    by_cases hξ : ξ ∈ Ioc W (3 * W)
    · rw [indicator_of_mem hξ, indicator_of_mem hξ, Circle.smul_def, smul_eq_mul, h ξ hξ]
    · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, smul_zero]
  rw [hfun, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc_of_le (by linarith), real_smul]
  push_cast
  ring

/-- **The constant `2` in Brown's bound is optimal.** For every `W > 0` there are an integrable `G`
with a nonzero tail beyond `W` and a time `t` at which
`TauCeti.exists_tendsto_samplingSum_norm_sub_le` is an equality. Brown's example is
`G(ξ) = e^{-πiξ/(2W)}` on `(W, 3W]` and `0` elsewhere, at `t = 1/(4W)`: there `𝓕⁻ G t = 2W`, while
the sampling sums converge to `-2W`. -/
theorem exists_norm_fourierInv_sub_eq_two_mul_integral (hW : 0 < W) :
    ∃ (G : ℝ → ℂ) (t : ℝ) (L : ℂ), Integrable G ∧
      Tendsto (fun N : ℕ ↦ samplingSum W (𝓕⁻ G) (Finset.Icc (-(N : ℤ)) N) t) atTop (𝓝 L) ∧
      0 < ∫ ξ in {ξ : ℝ | W < |ξ|}, ‖G ξ‖ ∧
      ‖𝓕⁻ G t - L‖ = 2 * ∫ ξ in {ξ : ℝ | W < |ξ|}, ‖G ξ‖ := by
  set t : ℝ := 1 / (4 * W)
  set G : ℝ → ℂ := (Ioc W (3 * W)).indicator fun ξ ↦ (𝐞 (-(ξ * t)) : ℂ) with hGdef
  have hG : Integrable G :=
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  have hnorm : ∫ ξ in {ξ : ℝ | W < |ξ|}, ‖G ξ‖ = 2 * W := by
    have hfun : (fun ξ ↦ ‖G ξ‖) = (Ioc W (3 * W)).indicator fun _ ↦ (1 : ℝ) := by
      funext ξ
      rw [hGdef, norm_indicator_eq_indicator_norm]
      simp
    have hsub : Ioc W (3 * W) ⊆ {ξ : ℝ | W < |ξ|} := fun ξ hξ ↦ hξ.1.trans_le (le_abs_self ξ)
    rw [hfun, setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  have hf : 𝓕⁻ G t = 2 * W := by
    rw [Real.fourierInv_eq]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm t]
    rw [integral_smul_indicator_fourierChar hW (c := 1), mul_one]
    intro ξ _
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
      Circle.coe_one]
  have hL : ∫ ξ, 𝐞 (toIocMod (mul_pos two_pos hW) (-W) ξ * t) • G ξ = -(2 * W) := by
    rw [integral_smul_indicator_fourierChar hW (c := -1), mul_neg_one]
    intro ξ h
    -- on `(W, 3W]` the alias of `ξ` is `ξ - 2W`, which reverses the sign at the time `1/(4W)`
    have hη : toIocMod (mul_pos two_pos hW) (-W) ξ = ξ - 2 * W :=
      (toIocMod_eq_iff _).2 ⟨⟨by linarith [h.1], by linarith [h.2]⟩, 1, by simp⟩
    rw [hη, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      show (ξ - 2 * W) * t + -(ξ * t) = -(1 / 2) by simp only [t]; field_simp; ring,
      Real.fourierChar_apply,
      show ((2 * π * -(1 / 2) : ℝ) : ℂ) * I = -(π * I) by push_cast; ring, exp_neg,
      exp_pi_mul_I, inv_neg_one]
  refine ⟨G, t, _, hG, tendsto_samplingSum_fourierInv hG hW t, by rw [hnorm]; positivity, ?_⟩
  rw [hf, hL, hnorm, sub_neg_eq_add, ← two_mul, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul,
    norm_real, Real.norm_of_nonneg (by positivity)]

end TauCeti
