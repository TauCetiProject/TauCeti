/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Probability.StationaryProcess.Periodogram
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Weak convergence of the periodogram and the Wiener–Khinchin theorem

This file proves the two spectral-recovery theorems for a continuous-time second-order stationary
family `X : ℝ → E` in a complex inner product space:

* **Weak convergence of the periodogram**
  (`TauCeti.IsInnerStationary.tendsto_integral_mul_periodogram`): in a Hilbert space `E`, for
  every `g : ℝ →ᵇ ℝ`, `∫ ξ, g ξ * periodogram X T ξ → ∫ ξ, g ξ ∂spectralMeasure X` as `T → ∞`.
  No continuity hypothesis on `X` is needed: by `L¹` translation continuity, a stationary family
  that is a.e. strongly measurable on `(0, T]` (`0 < T`) is continuous at `0`
  (`TauCeti.IsInnerStationary.continuousAt_zero_of_aestronglyMeasurable`), so outside the
  continuous case both the periodogram and the spectral measure vanish.
* **The Wiener–Khinchin theorem for integrable autocovariances**
  (`TauCeti.IsInnerStationary.spectralMeasure_eq_withDensity_fourier` and
  `TauCeti.IsInnerStationary.tendsto_periodogram_fourier`): when `X` is continuous at `0` and
  `autocov X` is integrable, `spectralMeasure X` is Lebesgue measure with density
  `(𝓕 (autocov X) ξ).re` (in any seminormed complex inner product space), and in a Hilbert space
  `periodogram X T ξ → 𝓕 (autocov X) ξ` at every frequency `ξ` via the Bartlett triangle formula
  `TauCeti.IsInnerStationary.periodogram_eq_integral_triangle_autocov`.

## Main results

* `TauCeti.IsInnerStationary.continuousAt_zero_of_aestronglyMeasurable`,
  `TauCeti.IsInnerStationary.periodogram_eq_zero_of_not_continuousAt_zero`, and
  `TauCeti.IsInnerStationary.spectralMeasure_eq_zero_of_not_continuousAt_zero`: measurability
  forces continuity at `0`, and discontinuous stationary families have vanishing periodogram and
  spectral measure.
* `TauCeti.IsInnerStationary.integrable_periodogram`,
  `TauCeti.IsInnerStationary.integral_mul_periodogram_eq`,
  `TauCeti.IsInnerStationary.integral_periodogram`, and
  `TauCeti.IsInnerStationary.tendsto_integral_mul_periodogram`: integrability, Fejér-smoothing
  identity, total mass, and weak convergence of the periodogram.
* `TauCeti.IsInnerStationary.fourier_autocov_im_eq_zero`,
  `TauCeti.IsInnerStationary.fourier_autocov_eq_re`,
  `TauCeti.IsInnerStationary.fourier_autocov_re_nonneg`,
  `TauCeti.IsInnerStationary.integrable_fourier_autocov`, and
  `TauCeti.IsInnerStationary.spectralMeasure_eq_withDensity_fourier`: properties of `𝓕 (autocov X)`
  and the spectral-density representation of `spectralMeasure X`.
* `TauCeti.IsInnerStationary.periodogram_eq_integral_triangle_autocov`,
  `TauCeti.IsInnerStationary.tendsto_periodogram_fourier`, and
  `TauCeti.IsInnerStationary.tendsto_periodogram_fourier_re`: the Bartlett triangle lag integral
  and pointwise convergence of the periodogram to `𝓕 (autocov X)`.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorems 4:3 and 4:4(b), pp. 83–86 (in angular frequency).
* B. Hajek, *Random Processes for Engineers*, Cambridge University Press, 2015, Section 8.2,
  p. 268.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal FourierTransform InnerProductSpace

namespace TauCeti

open HigherPoleTauberian

namespace IsInnerStationary

/-! ### Continuity from measurability and the discontinuous fallback -/

section Discontinuous

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- A stationary family discontinuous at `0` has discontinuous time-reversed autocovariance, so its
spectral measure is `0`. -/
theorem spectralMeasure_eq_zero_of_not_continuousAt_zero (hX : IsInnerStationary ℂ X)
    (hnc : ¬ ContinuousAt X 0) : spectralMeasure X = 0 := by
  rw [spectralMeasure_def]
  refine bochnerMeasure_eq_zero_of_not fun h ↦ hnc ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hre : Tendsto (fun τ : ℝ ↦ (autocov X (-τ)).re) (𝓝 0) (𝓝 (autocov X 0).re) := by
    simpa only [Function.comp_def, neg_zero] using
      ((Complex.continuous_re.comp h.1).continuousAt (x := (0 : ℝ))).tendsto
  have hsq : Tendsto (fun τ : ℝ ↦ ‖X τ - X 0‖ ^ 2) (𝓝 0) (𝓝 0) := by
    refine (show Tendsto (fun τ : ℝ ↦ 2 * ((autocov X 0).re - (autocov X (-τ)).re)) (𝓝 0) (𝓝 0) by
      simpa only [sub_self, mul_zero] using (hre.const_sub (autocov X 0).re).const_mul 2).congr
      fun τ ↦ by
      rw [norm_sub_sq (𝕜 := ℂ), hX.norm_apply_eq τ, hX.inner_eq_autocov τ 0, zero_sub,
        autocov_zero, ← Complex.ofReal_pow, Complex.ofReal_re, RCLike.re_to_complex]
      ring
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

end Discontinuous

section MeasurableContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- For a stationary family with `f = 1_{(0, T]} X`, on `(|h|, T - |h|]` the translation increment
has constant norm `‖X h - X 0‖`, giving a lower bound on its `L¹` norm. -/
private theorem mul_norm_sub_le_integral_indicator_translate (hX : IsInnerStationary ℂ X)
    {T h : ℝ} (hh : |h| < T / 2)
    (hf : Integrable ((Ioc 0 T).indicator X) volume) :
    (T - 2 * |h|) * ‖X h - X 0‖ ≤
      ∫ z, ‖(Ioc 0 T).indicator X (z - (-h)) - (Ioc 0 T).indicator X (z - 0)‖ := by
  set f := (Ioc 0 T).indicator X
  set J := Ioc |h| (T - |h|)
  have hle : |h| ≤ T - |h| := by linarith
  have hJ : ∀ z ∈ J, ‖f (z - (-h)) - f (z - 0)‖ = ‖X h - X 0‖ := by
    intro z ⟨hz1, hz2⟩
    have hzI : z ∈ Ioc 0 T := ⟨(abs_nonneg h).trans_lt hz1, hz2.trans (by linarith [abs_nonneg h])⟩
    have hzh : z + h ∈ Ioc 0 T := ⟨by linarith [neg_le_abs h], by linarith [le_abs_self h]⟩
    simp only [f, sub_neg_eq_add, sub_zero, indicator_of_mem hzh, indicator_of_mem hzI,
      hX.norm_sub_eq z (z + h), add_sub_cancel_left]
  have hint : Integrable (fun z ↦ ‖f (z - (-h)) - f (z - 0)‖) :=
    ((hf.comp_sub_right (-h)).sub (hf.comp_sub_right 0)).norm
  calc (T - 2 * |h|) * ‖X h - X 0‖
      = ∫ _ in J, ‖X h - X 0‖ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle]
        ring
    _ = ∫ z in J, ‖f (z - (-h)) - f (z - 0)‖ :=
        setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ (hJ z hz).symm
    _ ≤ ∫ z, ‖f (z - (-h)) - f (z - 0)‖ :=
        setIntegral_le_integral hint (ae_of_all _ fun _ ↦ norm_nonneg _)

/-- **Measurability implies continuity for a stationary family.** A stationary family `X : ℝ → E`
that is a.e. strongly measurable on a non-empty interval `(0, T]` is continuous at `0`, and hence
continuous everywhere. -/
theorem continuousAt_zero_of_aestronglyMeasurable (hX : IsInnerStationary ℂ X) {T : ℝ}
    (hT : 0 < T) (hm : AEStronglyMeasurable X (volume.restrict (Ioc 0 T))) :
    ContinuousAt X 0 := by
  have hOn : IntegrableOn X (Ioc 0 T) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := ‖X 0‖)).mono' hm
      (ae_of_all _ fun t ↦ (hX.norm_apply_eq t).le)
  have hf := hOn.integrable_indicator measurableSet_Ioc
  have hlim := hf.tendsto_integral_norm_translate_sub (c := fun h : ℝ ↦ -h) (b := (0 : ℝ))
    (by simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hlim.const_mul (2 / T))
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simp [hT] : |0| < T / 4)]
    with h hh
  have h2 := (mul_le_mul_of_nonneg_right (by linarith : T / 2 ≤ T - 2 * |h|) (norm_nonneg _)).trans
    (mul_norm_sub_le_integral_indicator_translate hX (by linarith : |h| < T / 2) hf)
  calc ‖X h - X 0‖ = (2 / T) * ((T / 2) * ‖X h - X 0‖) := by field_simp
    _ ≤ (2 / T) * ∫ z, ‖(Ioc 0 T).indicator X (z - -h) - (Ioc 0 T).indicator X (z - 0)‖ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Negating time preserves stationarity. -/
private theorem comp_neg (hX : IsInnerStationary ℂ X) :
    IsInnerStationary ℂ fun t : ℝ ↦ X (-t) := by
  refine isInnerStationary_iff.2 fun s t ↦ ?_
  rw [neg_zero, hX.inner_eq_autocov (-s) (-t), hX.inner_eq_autocov 0 (-(t - s))]
  congr 1
  ring

/-- A stationary family that is a.e. strongly measurable on `uIoc 0 T` for any nonzero `T` is
continuous at `0`. -/
private theorem continuousAt_zero_of_aestronglyMeasurable_uIoc (hX : IsInnerStationary ℂ X)
    {T : ℝ} (hT : T ≠ 0) (hm : AEStronglyMeasurable X (volume.restrict (uIoc 0 T))) :
    ContinuousAt X 0 := by
  rcases hT.lt_or_gt with hneg | hpos
  · rw [uIoc_of_ge hneg.le] at hm
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Ioc 0 (-T)))
        (volume.restrict (Ioc T 0)) := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        (measurableSet_Ioc (a := T) (b := (0 : ℝ)))
      have hpre : Neg.neg ⁻¹' Ioc T 0 = Ico 0 (-T) := by
        ext x
        simp only [mem_preimage, mem_Ioc, mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rwa [hpre, Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
    have hcneg : ContinuousAt (fun t : ℝ ↦ X (-t)) (-0) := by
      simpa only [neg_zero] using
        hX.comp_neg.continuousAt_zero_of_aestronglyMeasurable (neg_pos.2 hneg)
          (hm.comp_measurePreserving hmp)
    simpa only [Function.comp_def, neg_neg] using
      hcneg.comp (continuous_neg.continuousAt (x := (0 : ℝ)))
  · rw [uIoc_of_le hpos.le] at hm
    exact hX.continuousAt_zero_of_aestronglyMeasurable hpos hm

/-- **Discontinuous stationary families have vanishing periodogram.** If `X` is stationary and not
continuous at `0`, then `t ↦ exp (-2πiξt) • X t` is not integrable on `uIoc 0 T` for any nonzero
`T`, so the Bochner integral and the periodogram vanish for every `T` and `ξ`. -/
theorem periodogram_eq_zero_of_not_continuousAt_zero (hX : IsInnerStationary ℂ X)
    (hnc : ¬ ContinuousAt X 0) (T ξ : ℝ) : periodogram X T ξ = 0 := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact periodogram_zero X ξ
  rw [periodogram_def]
  suffices hnot : ¬ IntegrableOn (fun t : ℝ ↦ cexp (-(2 * π * ξ * t * I)) • X t) (uIoc 0 T) by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_undef hnot, smul_zero,
      norm_zero, zero_pow two_ne_zero, zero_div]
  intro hint
  have hmul : AEStronglyMeasurable
      (fun t : ℝ ↦ cexp (2 * π * ξ * t * I) • (cexp (-(2 * π * ξ * t * I)) • X t))
      (volume.restrict (uIoc 0 T)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).smul hint.aestronglyMeasurable
  have heq : (fun t : ℝ ↦ cexp (2 * π * ξ * t * I) • (cexp (-(2 * π * ξ * t * I)) • X t)) = X := by
    ext t
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  rw [heq] at hmul
  exact hnc (hX.continuousAt_zero_of_aestronglyMeasurable_uIoc hT hmul)

end MeasurableContinuity

/-! ### Weak convergence of the periodogram -/

section WeakConvergence

/-- Difference between the `squaredSinc` smoothing of `g` at `η` and `g η`, written as an integral
centered at `0`. -/
private theorem integral_mul_squaredSinc_sub (g : ℝ →ᵇ ℝ) {η ell : ℝ} (hell : 0 < ell) :
    (∫ ξ, g ξ * squaredSinc ell (η - ξ)) - g η =
      ∫ v, (g (η - v) - g η) * squaredSinc ell v := by
  have h1 : ∫ ξ, g ξ * squaredSinc ell (η - ξ) = ∫ v, g (η - v) * squaredSinc ell v :=
    (integral_sub_left_eq_self (fun v ↦ g v * squaredSinc ell (η - v)) volume η).symm.trans
      (integral_congr_ae (ae_of_all _ fun v ↦ by simp only [sub_sub_cancel]))
  have h2 : g η = ∫ v, g η * squaredSinc ell v := by
    rw [integral_const_mul, squaredSinc_mass hell, mul_one]
  have hg1 : Integrable fun v : ℝ ↦ g (η - v) * squaredSinc ell v :=
    (integrable_squaredSinc ell).bdd_mul (c := ‖g‖)
      (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ g.norm_coe_le_norm _)
  conv_lhs => rw [h1, h2]
  rw [← integral_sub hg1 ((integrable_squaredSinc ell).const_mul (g η))]
  exact integral_congr_ae (ae_of_all _ fun v ↦ (sub_mul _ _ _).symm)

/-- **Quantitative Fejér smoothing estimate.** If `g : ℝ →ᵇ ℝ` varies by at most `r` within
distance `δ > 0` of `η`, then the `squaredSinc` smoothing at bandwidth `ell > 0` differs from
`g η` by at most `r + 2 ‖g‖ · 2 / (π ell δ)`. -/
private theorem abs_integral_mul_squaredSinc_sub_le (g : ℝ →ᵇ ℝ) {η ell δ r : ℝ}
    (hell : 0 < ell) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hloc : ∀ v : ℝ, |v| < δ → |g (η - v) - g η| ≤ r) :
    |(∫ ξ, g ξ * squaredSinc ell (η - ξ)) - g η| ≤ r + 2 * ‖g‖ * (2 / (π * ell * δ)) := by
  have hdiff (v : ℝ) : |g (η - v) - g η| ≤ 2 * ‖g‖ := by
    calc |g (η - v) - g η| ≤ |g (η - v)| + |g η| := abs_sub _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
      _ = 2 * ‖g‖ := (two_mul _).symm
  have hint : Integrable fun v : ℝ ↦ (g (η - v) - g η) * squaredSinc ell v :=
    (integrable_squaredSinc ell).bdd_mul (c := 2 * ‖g‖)
      ((g.continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by simpa only [Real.norm_eq_abs] using hdiff v)
  set S : Set ℝ := {v | δ ≤ |v|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hcompl : ∫ v in Sᶜ, |(g (η - v) - g η) * squaredSinc ell v| ≤ r := by
    calc ∫ v in Sᶜ, |(g (η - v) - g η) * squaredSinc ell v|
        ≤ ∫ v in Sᶜ, r * squaredSinc ell v := setIntegral_mono_on hint.norm.integrableOn
            ((integrable_squaredSinc ell).const_mul r).integrableOn hS.compl fun v hv ↦ by
            rw [abs_mul, abs_of_nonneg (squaredSinc_nonneg hell.le v)]
            exact mul_le_mul_of_nonneg_right (hloc v (not_le.1 hv)) (squaredSinc_nonneg hell.le v)
      _ = r * ∫ v in Sᶜ, squaredSinc ell v := integral_const_mul _ _
      _ ≤ r * ∫ v, squaredSinc ell v := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (integrable_squaredSinc ell)
            (ae_of_all _ fun v ↦ squaredSinc_nonneg hell.le v)) hr
      _ = r := by rw [squaredSinc_mass hell, mul_one]
  have htail : ∫ v in S, |(g (η - v) - g η) * squaredSinc ell v| ≤
      2 * ‖g‖ * (2 / (π * ell * δ)) := by
    calc ∫ v in S, |(g (η - v) - g η) * squaredSinc ell v|
        ≤ ∫ v in S, (2 * ‖g‖) * squaredSinc ell v := setIntegral_mono_on hint.norm.integrableOn
            ((integrable_squaredSinc ell).const_mul _).integrableOn hS fun v _ ↦ by
            rw [abs_mul, abs_of_nonneg (squaredSinc_nonneg hell.le v)]
            exact mul_le_mul_of_nonneg_right (hdiff v) (squaredSinc_nonneg hell.le v)
      _ = (2 * ‖g‖) * ∫ v in S, squaredSinc ell v := integral_const_mul _ _
      _ ≤ (2 * ‖g‖) * (2 / (π * ell * δ)) :=
          mul_le_mul_of_nonneg_left (integral_squaredSinc_tail_le hell.le hδ) (by positivity)
  rw [integral_mul_squaredSinc_sub g hell]
  calc |∫ v, (g (η - v) - g η) * squaredSinc ell v|
      ≤ ∫ v, |(g (η - v) - g η) * squaredSinc ell v| := abs_integral_le_integral_abs
    _ = (∫ v in S, |(g (η - v) - g η) * squaredSinc ell v|) +
        ∫ v in Sᶜ, |(g (η - v) - g η) * squaredSinc ell v| :=
        (integral_add_compl hS hint.norm).symm
    _ ≤ r + 2 * ‖g‖ * (2 / (π * ell * δ)) := by linarith

/-- **Approximate identity for `squaredSinc`.** Smoothing a bounded continuous function `g` against
`squaredSinc ell` converges pointwise to `g` as `ell → ∞`. -/
private theorem tendsto_integral_mul_squaredSinc (g : ℝ →ᵇ ℝ) (η : ℝ) :
    Tendsto (fun ell : ℝ ↦ ∫ ξ, g ξ * squaredSinc ell (η - ξ)) atTop (𝓝 (g η)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hloc⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := η))
    (ε / 2) (half_pos hε)
  have htail_lim : Tendsto (fun ell : ℝ ↦ 2 * ‖g‖ * (2 / (π * ell * δ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun ell : ℝ ↦ π * ell * δ) atTop atTop :=
      (tendsto_id.const_mul_atTop pi_pos).atTop_mul_const hδ
    simpa only [mul_zero] using (tendsto_const_nhds.div_atTop hmul).const_mul (2 * ‖g‖)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and (htail_lim.eventually (gt_mem_nhds (half_pos hε))))
  refine ⟨N, fun ell hell ↦ ?_⟩
  obtain ⟨hpos, hsmall⟩ := hN ell hell
  rw [Real.dist_eq]
  refine (abs_integral_mul_squaredSinc_sub_le g hpos hδ (half_pos hε).le fun v hv ↦ ?_).trans_lt
    (by linarith)
  exact (hloc (by simpa only [Real.dist_eq, sub_sub_cancel_left, abs_neg] using hv)).le

/-- The product kernel `(ξ, η) ↦ g ξ * squaredSinc ell (η - ξ)` is integrable on `volume × μ`
for every finite measure `μ`, bounded continuous `g`, and bandwidth `ell`. -/
private theorem integrable_mul_squaredSinc_prod (g : ℝ →ᵇ ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ell : ℝ) :
    Integrable (Function.uncurry fun ξ η : ℝ ↦ g ξ * squaredSinc ell (η - ξ)) (volume.prod μ) := by
  have hcont : Continuous (Function.uncurry fun ξ η : ℝ ↦ g ξ * squaredSinc ell (η - ξ)) :=
    (g.continuous.comp continuous_fst).mul
      ((continuous_squaredSinc ell).comp (continuous_snd.sub continuous_fst))
  have hslice (η : ℝ) : Integrable fun ξ ↦ g ξ * squaredSinc ell (η - ξ) :=
    ((integrable_squaredSinc ell).comp_sub_left η).bdd_mul (c := ‖g‖)
      g.continuous.aestronglyMeasurable (ae_of_all _ fun ξ ↦ g.norm_coe_le_norm ξ)
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨ae_of_all _ hslice, (integrable_const (‖g‖ * ∫ v, |squaredSinc ell v|)).mono'
    hcont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (ae_of_all _ fun η ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ ξ, ‖g ξ * squaredSinc ell (η - ξ)‖
      ≤ ∫ ξ, ‖g‖ * |squaredSinc ell (η - ξ)| :=
        integral_mono (hslice η).norm
          (((integrable_squaredSinc ell).norm.comp_sub_left η).const_mul ‖g‖) fun ξ ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm ξ) (abs_nonneg _)
    _ = ‖g‖ * ∫ v, |squaredSinc ell v| := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun v ↦ |squaredSinc ell v|) volume η]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The periodogram of any stationary family is integrable on `ℝ` for every observation time `T`. -/
theorem integrable_periodogram (hX : IsInnerStationary ℂ X) (T : ℝ) :
    Integrable (periodogram X T) := by
  by_cases hE : CompleteSpace E
  · by_cases hc : ContinuousAt X 0
    · have hprod := integrable_mul_squaredSinc_prod (BoundedContinuousFunction.const ℝ (1 : ℝ))
        (spectralMeasure X) (π * T)
      refine hprod.integral_prod_left.congr (ae_of_all _ fun ξ ↦ ?_)
      simp only [Function.uncurry_apply_pair, BoundedContinuousFunction.const_apply, one_mul,
        hX.periodogram_eq_integral_squaredSinc hc T ξ]
    · rw [show periodogram X T = 0 from
        funext (hX.periodogram_eq_zero_of_not_continuousAt_zero hc T)]
      exact integrable_zero _ _ _
  · rw [show periodogram X T = 0 from funext fun ξ ↦ by
      rw [periodogram_def, intervalIntegral.intervalIntegral_eq_integral_uIoc,
        integral_of_not_completeSpace hE, smul_zero, norm_zero, zero_pow two_ne_zero, zero_div,
        Pi.zero_apply]]
    exact integrable_zero _ _ _

variable [CompleteSpace E]

/-- **Fejér-smoothing identity for the periodogram.** Pairing a bounded continuous function `g`
with the periodogram is the same as integrating the Fejér smoothing of `g` against the spectral
measure. No continuity hypothesis on `X` is needed: when `X` is discontinuous at `0`, both sides
vanish. -/
theorem integral_mul_periodogram_eq (hX : IsInnerStationary ℂ X) (g : ℝ →ᵇ ℝ) (T : ℝ) :
    ∫ ξ, g ξ * periodogram X T ξ =
      ∫ η, (∫ ξ, g ξ * squaredSinc (π * T) (η - ξ)) ∂spectralMeasure X := by
  by_cases hc : ContinuousAt X 0
  · have hswap := integral_integral_swap
      (integrable_mul_squaredSinc_prod g (spectralMeasure X) (π * T))
    calc ∫ ξ, g ξ * periodogram X T ξ
        = ∫ ξ, (∫ η, g ξ * squaredSinc (π * T) (η - ξ) ∂spectralMeasure X) := by
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          dsimp only
          rw [integral_const_mul, hX.periodogram_eq_integral_squaredSinc hc T ξ]
      _ = ∫ η, (∫ ξ, g ξ * squaredSinc (π * T) (η - ξ)) ∂spectralMeasure X := hswap
  · simp [hX.periodogram_eq_zero_of_not_continuousAt_zero hc,
      hX.spectralMeasure_eq_zero_of_not_continuousAt_zero hc]

/-- For every positive observation time `T`, the total integral of the periodogram equals the
total mass of the spectral measure. -/
theorem integral_periodogram (hX : IsInnerStationary ℂ X) {T : ℝ} (hT : 0 < T) :
    ∫ ξ, periodogram X T ξ = (spectralMeasure X).real Set.univ := by
  have h := hX.integral_mul_periodogram_eq (BoundedContinuousFunction.const ℝ (1 : ℝ)) T
  simp only [BoundedContinuousFunction.const_apply, one_mul] at h
  rw [h]
  have hmass (η : ℝ) : ∫ ξ, squaredSinc (π * T) (η - ξ) = 1 := by
    rw [integral_sub_left_eq_self (squaredSinc (π * T)) volume η,
      squaredSinc_mass (mul_pos pi_pos hT)]
  simp only [hmass, integral_const, smul_eq_mul, mul_one]

/-- **Weak convergence of the periodogram.** For a stationary family `X` in a Hilbert space and
every bounded continuous test function `g : ℝ →ᵇ ℝ`, the periodogram integrals
`∫ ξ, g ξ * periodogram X T ξ` converge to `∫ ξ, g ξ ∂spectralMeasure X` as `T → ∞`. No continuity
hypothesis on `X` is needed: when `X` is discontinuous at `0`, both the periodogram and the
spectral measure vanish. -/
theorem tendsto_integral_mul_periodogram (hX : IsInnerStationary ℂ X) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun T ↦ ∫ ξ, g ξ * periodogram X T ξ) atTop
      (𝓝 (∫ ξ, g ξ ∂spectralMeasure X)) := by
  simp_rw [hX.integral_mul_periodogram_eq g]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖g‖)
    (Eventually.of_forall fun T ↦
      (integrable_mul_squaredSinc_prod g (spectralMeasure X) (π * T)).integral_prod_right
        |>.aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun η ↦ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine ae_of_all _ fun η ↦ ?_
    have hpos : 0 < π * T := mul_pos pi_pos hT
    calc ‖∫ ξ, g ξ * squaredSinc (π * T) (η - ξ)‖
        ≤ ∫ ξ, ‖g ξ * squaredSinc (π * T) (η - ξ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, ‖g‖ * squaredSinc (π * T) (η - ξ) := by
          refine integral_mono (((integrable_squaredSinc (π * T)).comp_sub_left η).bdd_mul
            (c := ‖g‖) g.continuous.aestronglyMeasurable
            (ae_of_all _ fun ξ ↦ g.norm_coe_le_norm ξ)).norm
            (((integrable_squaredSinc (π * T)).comp_sub_left η).const_mul ‖g‖) fun ξ ↦ ?_
          simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (squaredSinc_nonneg hpos.le _)]
          exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm ξ) (squaredSinc_nonneg hpos.le _)
      _ = ‖g‖ := by
          rw [integral_const_mul, integral_sub_left_eq_self (squaredSinc (π * T)) volume η,
            squaredSinc_mass hpos, mul_one]
  · exact (tendsto_integral_mul_squaredSinc g η).comp (tendsto_id.const_mul_atTop pi_pos)

end WeakConvergence

/-! ### The Wiener–Khinchin theorem for integrable autocovariances -/

section SpectralDensity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The Fourier transform of the autocovariance of a stationary family has vanishing imaginary
part, because `autocov X (-τ) = conj (autocov X τ)`. Neither continuity nor integrability is
needed. -/
@[simp]
theorem fourier_autocov_im_eq_zero (hX : IsInnerStationary ℂ X) (ξ : ℝ) :
    (𝓕 (autocov X) ξ).im = 0 :=
  fourier_im_eq_zero_of_map_neg_eq_conj (autocov X) hX.autocov_neg ξ

/-- The Fourier transform of the autocovariance of a stationary family is real: it equals the
coercion of its real part. -/
theorem fourier_autocov_eq_re (hX : IsInnerStationary ℂ X) (ξ : ℝ) :
    𝓕 (autocov X) ξ = ((𝓕 (autocov X) ξ).re : ℂ) :=
  fourier_eq_re_of_map_neg_eq_conj (autocov X) hX.autocov_neg ξ

/-- The autocovariance of a stationary family is positive definite. -/
private theorem isPositiveDefiniteSub_autocov (hX : IsInnerStationary ℂ X) :
    IsPositiveDefiniteSub (autocov X) :=
  (funext (autocov_def X)).symm ▸ hX.isPositiveDefiniteSub

/-- The Fourier transform of the autocovariance of a stationary family continuous at `0` has
nonnegative real part at every frequency. -/
theorem fourier_autocov_re_nonneg (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (ξ : ℝ) :
    0 ≤ (𝓕 (autocov X) ξ).re :=
  fourier_re_nonneg_of_posSemidef (autocov X) hX.isPositiveDefiniteSub_autocov.posSemidef
    (hX.continuous_of_continuousAt_zero hc).autocov ξ

/-- The Fourier transform of the autocovariance of a stationary family continuous at `0` is
integrable. -/
theorem integrable_fourier_autocov (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) :
    Integrable (𝓕 (autocov X)) :=
  integrable_fourier_of_posSemidef (autocov X) hX.isPositiveDefiniteSub_autocov.posSemidef
    (hX.continuous_of_continuousAt_zero hc).autocov

/-- **Wiener–Khinchin theorem (spectral density).** If `X` is stationary, continuous at `0`, and
has integrable autocovariance, then `spectralMeasure X` is Lebesgue measure with density
`ξ ↦ ENNReal.ofReal (𝓕 (autocov X) ξ).re`. No completeness assumption on `E` is needed. -/
theorem spectralMeasure_eq_withDensity_fourier (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (hint : Integrable (autocov X)) :
    spectralMeasure X = volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕 (autocov X) ξ).re := by
  set F : ℝ → ℂ := fun τ ↦ autocov X (-τ)
  have hinv : 𝓕⁻ F = 𝓕 (autocov X) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]; congr 1; ext τ; simp [F]
  have : IsFiniteMeasure (volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕 (autocov X) ξ).re) :=
    isFiniteMeasure_withDensity_ofReal (hX.integrable_fourier_autocov hc).re.hasFiniteIntegral
  rw [spectralMeasure_def]
  refine (eq_bochnerMeasure (F := F) _ fun v ↦ ?_).symm
  simpa only [hinv] using (integral_fourierAtom_withDensity_re_fourierInv F
    hX.isPositiveDefiniteSub_autocov_neg.posSemidef hint.comp_neg
    (hX.continuous_autocov_neg hc) v).symm

end SpectralDensity

section PointwiseConvergence

/-- For `T, τ ∈ ℝ`, the overlap `(max 0 τ, min T (T + τ)]` has length `max 0 (T - |τ|)`. -/
private theorem min_add_sub_max_zero (T τ : ℝ) : min T (T + τ) - max 0 τ = T - |τ| := by
  rcases le_total 0 τ with h | h
  · rw [abs_of_nonneg h, max_eq_right h, min_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_left h, min_eq_right (by linarith)]
    ring

/-- Writing `∫ t in 0..T, ∫ s in 0..T, φ (t - s)` as an iterated indicator integral over the lag
region `S = {(t, τ) | t ∈ (0, T] ∧ t - τ ∈ (0, T]}`. -/
private theorem double_integral_sub_eq_iterated_indicator (φ : ℝ → ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, φ (t - s) =
      ∫ t, ∫ τ, {p : ℝ × ℝ | p.fst ∈ Ioc 0 T ∧ p.fst - p.snd ∈ Ioc 0 T}.indicator
        (fun p : ℝ × ℝ ↦ φ p.snd) (t, τ) := by
  set S : Set (ℝ × ℝ) := {p | p.fst ∈ Ioc 0 T ∧ p.fst - p.snd ∈ Ioc 0 T}
  rw [intervalIntegral.integral_of_le hT.le, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioc 0 T
  · rw [indicator_of_mem ht, intervalIntegral.integral_of_le hT.le,
      ← integral_indicator measurableSet_Ioc,
      ← integral_sub_left_eq_self ((Ioc 0 T).indicator fun s ↦ φ (t - s)) volume t]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    by_cases hτ : t - τ ∈ Ioc 0 T
    · rw [indicator_of_mem hτ, sub_sub_cancel, indicator_of_mem (show (t, τ) ∈ S from ⟨ht, hτ⟩)]
    · rw [indicator_of_notMem hτ, indicator_of_notMem (fun h : (t, τ) ∈ S ↦ hτ h.2)]
  · rw [indicator_of_notMem ht]
    have h0 : (fun τ ↦ S.indicator (fun p : ℝ × ℝ ↦ φ p.snd) (t, τ)) = 0 :=
      funext fun τ ↦ indicator_of_notMem (fun h : (t, τ) ∈ S ↦ ht h.1) _
    dsimp only
    rw [h0]
    exact (integral_zero ℝ ℂ).symm

/-- **Lag-variable Fubini identity.** For a continuous `φ : ℝ → ℂ` and `0 < T`, changing variables
to `τ = t - s` turns `∫ t in 0..T, ∫ s in 0..T, φ (t - s)` into `∫ τ, max 0 (T - |τ|) * φ τ`. -/
private theorem double_integral_sub_eq_integral_max {φ : ℝ → ℂ} (hφ : Continuous φ)
    {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, φ (t - s) =
      ∫ τ, ((max 0 (T - |τ|) : ℝ) : ℂ) * φ τ := by
  set S : Set (ℝ × ℝ) := {p | p.fst ∈ Ioc 0 T ∧ p.fst - p.snd ∈ Ioc 0 T}
  have hS : MeasurableSet S :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      (measurableSet_Ioc.preimage (measurable_fst.sub measurable_snd))
  have hSsub : S ⊆ Icc 0 T ×ˢ Icc (-T) T := fun ⟨t, τ⟩ ⟨⟨ht0, htT⟩, ⟨h0, hT'⟩⟩ ↦
    ⟨⟨ht0.le, htT⟩, ⟨by linarith, by linarith⟩⟩
  have hint : Integrable (Function.uncurry fun t τ : ℝ ↦
      S.indicator (fun p : ℝ × ℝ ↦ φ p.snd) (t, τ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (((hφ.comp continuous_snd).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hSsub).integrable_indicator hS
  rw [double_integral_sub_eq_iterated_indicator φ hT, integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  have hslice : (fun t ↦ S.indicator (fun p : ℝ × ℝ ↦ φ p.snd) (t, τ)) =
      (Ioc (max 0 τ) (min T (T + τ))).indicator (fun _ ↦ φ τ) := by
    ext t
    have hmem : (t, τ) ∈ S ↔ t ∈ Ioc (max 0 τ) (min T (T + τ)) := by
      simp only [S, mem_ofPred_eq, mem_Ioc, max_lt_iff, le_min_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, by linarith [h3]⟩, ⟨h2, by linarith [h4]⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, ⟨by linarith [h2], by linarith [h4]⟩⟩⟩
    by_cases h : (t, τ) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (hmem.not.mp h)]
  rw [hslice, integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def,
    Real.volume_Ioc, ENNReal.toReal_ofReal', min_add_sub_max_zero, max_comm, Complex.real_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {X : ℝ → E}

/-- **Bartlett triangle formula for the periodogram.** For a stationary family `X` in a Hilbert
space, continuous at `0`, and `0 < T`, the periodogram is the Fourier transform of the
autocovariance multiplied by the Bartlett triangle weight `max 0 (1 - |τ| / T)`. -/
theorem periodogram_eq_integral_triangle_autocov (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    (periodogram X T ξ : ℂ) =
      ∫ τ, ((max 0 (1 - |τ| / T) : ℝ) : ℂ) * cexp (-(2 * π * ξ * τ * I)) * autocov X τ := by
  set φ : ℝ → ℂ := fun τ ↦ cexp (-(2 * π * ξ * τ * I)) * autocov X τ
  have hφ : Continuous φ :=
    (Continuous.cexp (by fun_prop)).mul (hX.continuous_of_continuousAt_zero hc).autocov
  rw [periodogram_def, Complex.ofReal_div, Complex.ofReal_pow,
    hX.norm_intervalIntegral_exp_smul_sq_eq_integral_autocov hc T ξ, div_eq_inv_mul]
  have hrew : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T,
        cexp (2 * π * ξ * (s - t) * I) * autocov X (t - s)) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, φ (t - s) :=
    intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun s _ ↦ by
      simp only [φ]; congr 2; push_cast; ring
  rw [hrew, double_integral_sub_eq_integral_max hφ hT, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  have hscale : T⁻¹ * max 0 (T - |τ|) = max 0 (1 - |τ| / T) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hT.le), mul_zero]; congr 1; field_simp
  simp only [φ, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hscale]

/-- **Wiener–Khinchin theorem (pointwise convergence of the periodogram).** If `X` is stationary
in a Hilbert space, continuous at `0`, and has integrable autocovariance, then the periodogram
converges to `𝓕 (autocov X) ξ` at every frequency `ξ` as `T → ∞`. -/
theorem tendsto_periodogram_fourier (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (hint : Integrable (autocov X)) (ξ : ℝ) :
    Tendsto (fun T ↦ (periodogram X T ξ : ℂ)) atTop (𝓝 (𝓕 (autocov X) ξ)) := by
  have hF : 𝓕 (autocov X) ξ = ∫ τ : ℝ, cexp (-(2 * π * ξ * τ * I)) * autocov X τ := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    simp only [smul_eq_mul]; congr 2; push_cast; ring
  have hlim : Tendsto (fun T : ℝ ↦ ∫ τ : ℝ, ((max 0 (1 - |τ| / T) : ℝ) : ℂ) *
      cexp (-(2 * π * ξ * τ * I)) * autocov X τ) atTop (𝓝 (𝓕 (autocov X) ξ)) := by
    rw [hF]
    refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖autocov X τ‖)
      (Eventually.of_forall fun T : ℝ ↦
        (Continuous.aestronglyMeasurable
          (f := fun τ : ℝ ↦ ((max 0 (1 - |τ| / T) : ℝ) : ℂ) * cexp (-(2 * π * ξ * τ * I)))
          (by fun_prop)).mul hint.aestronglyMeasurable)
      ?_ hint.norm (ae_of_all _ fun τ ↦ ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine ae_of_all _ fun τ ↦ ?_
      have hphase : ‖cexp (-(2 * π * ξ * τ * I))‖ = 1 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          Complex.norm_exp_ofReal_mul_I (-(2 * π * ξ * τ))
      have htri : |max 0 (1 - |τ| / T)| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith [div_nonneg (abs_nonneg τ) hT.le])
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) htri
    · have htri : Tendsto (fun T : ℝ ↦ max (0 : ℝ) (1 - |τ| / T)) atTop (𝓝 1) := by
        simpa only [id_eq, sub_zero, max_eq_right zero_le_one] using
          (tendsto_const_nhds (x := (0 : ℝ))).max
            (((tendsto_const_nhds (x := |τ|)).div_atTop tendsto_id).const_sub 1)
      have htriC : Tendsto (fun T : ℝ ↦ ((max (0 : ℝ) (1 - |τ| / T) : ℝ) : ℂ)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto 1).comp htri
      simpa only [one_mul] using (htriC.mul_const (cexp (-(2 * π * ξ * τ * I)))).mul_const
        (autocov X τ)
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
    (hX.periodogram_eq_integral_triangle_autocov hc hT ξ).symm)

/-- Real-valued form of `TauCeti.IsInnerStationary.tendsto_periodogram_fourier`: the periodogram
converges to the real part `(𝓕 (autocov X) ξ).re` at every frequency `ξ`. -/
theorem tendsto_periodogram_fourier_re (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (hint : Integrable (autocov X)) (ξ : ℝ) :
    Tendsto (fun T ↦ periodogram X T ξ) atTop (𝓝 (𝓕 (autocov X) ξ).re) := by
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp (hX.tendsto_periodogram_fourier hc hint ξ)

end PointwiseConvergence

end IsInnerStationary

/-! ### Concrete checks and sharpness counterexamples -/

section Examples

/-- The Gaussian measure on `ℝ` with density `exp (-π ξ²)`, which has total mass `1`. -/
private def gaussMeasure : Measure ℝ :=
  volume.withDensity fun ξ ↦ ENNReal.ofReal (Real.exp (-π * ξ ^ 2))

private instance : IsFiniteMeasure gaussMeasure :=
  isFiniteMeasure_withDensity_ofReal
    (show Integrable fun ξ : ℝ ↦ Real.exp (-π * ξ ^ 2) by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq pi_pos).hasFiniteIntegral

/-- The Gaussian stationary family `t ↦ expLp gaussMeasure (2πt)` in `L²(gaussMeasure)`. -/
private def gaussProcess (t : ℝ) : Lp ℂ 2 gaussMeasure :=
  gaussMeasure.expLp (2 * π * t)

/-- The autocovariance of `gaussProcess` is the Gaussian `τ ↦ exp (-π τ²)`. -/
private theorem autocov_gaussProcess (τ : ℝ) :
    autocov gaussProcess τ = cexp (-π * (τ : ℂ) ^ 2) := by
  rw [autocov_def, gaussProcess, gaussProcess, Measure.inner_expLp_two_pi_mul, sub_zero,
    gaussMeasure, TauCeti.MeasureTheory.integral_withDensity_ofReal
      (by fun_prop) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hft := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) (-τ)
  rw [Real.fourier_real_eq_integral_exp_smul] at hft
  simp only [mul_one, div_one, one_cpow, one_mul, Complex.ofReal_neg, neg_sq] at hft
  rw [← hft]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [Complex.real_smul, smul_eq_mul, mul_comm, Complex.ofReal_exp]
  congr 2 <;> push_cast <;> ring

private theorem norm_gaussProcess_zero_sq : ‖gaussProcess 0‖ ^ 2 = 1 := by
  have h := autocov_gaussProcess 0
  rw [autocov_zero, ← Complex.ofReal_pow, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero,
    Complex.exp_zero] at h
  exact_mod_cast h

private theorem continuousAt_gaussProcess : ContinuousAt gaussProcess 0 := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ ↦ ‖gaussProcess t - gaussProcess 0‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ 2 * (1 - Real.exp (-π * t ^ 2)) := by fun_prop
    refine (by simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto :
        Tendsto (fun t : ℝ ↦ 2 * (1 - Real.exp (-π * t ^ 2))) (𝓝 0) (𝓝 0)).congr fun t ↦ ?_
    have hstat : IsInnerStationary ℂ gaussProcess := gaussMeasure.isInnerStationary_expLp
    rw [norm_sub_sq (𝕜 := ℂ), hstat.norm_apply_eq t, hstat.inner_eq_autocov t 0, zero_sub,
      RCLike.re_to_complex, norm_gaussProcess_zero_sq, autocov_gaussProcess (-t),
      show (-π * ((-t : ℝ) : ℂ) ^ 2) = ((-π * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

private theorem integrable_autocov_gaussProcess : Integrable (autocov gaussProcess) := by
  rw [show autocov gaussProcess = fun τ : ℝ ↦ ((Real.exp (-π * τ ^ 2) : ℝ) : ℂ) from
    funext fun τ ↦ by
      rw [autocov_gaussProcess,
        show (-π * (τ : ℂ) ^ 2) = ((-π * τ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]]
  exact (show Integrable fun τ : ℝ ↦ Real.exp (-π * τ ^ 2) by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq pi_pos).ofReal (𝕜 := ℂ)

private theorem fourier_autocov_gaussProcess (ξ : ℝ) :
    𝓕 (autocov gaussProcess) ξ = cexp (-π * (ξ : ℂ) ^ 2) := by
  rw [show autocov gaussProcess = fun τ : ℝ ↦ cexp (-π * (1 : ℂ) * (τ : ℂ) ^ 2) from
    funext fun τ ↦ by rw [autocov_gaussProcess, mul_one]]
  simpa only [div_one, one_cpow, one_mul] using
    congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) ξ

/-- Concrete Gaussian spectrum check: `gaussProcess` has spectral density `exp (-π ξ²)` and its
periodogram converges pointwise to `exp (-π ξ²)` at every frequency `ξ`. -/
example (ξ : ℝ) :
    spectralMeasure gaussProcess =
        volume.withDensity (fun η ↦ ENNReal.ofReal (Real.exp (-π * η ^ 2))) ∧
      Tendsto (fun T ↦ periodogram gaussProcess T ξ) atTop (𝓝 (Real.exp (-π * ξ ^ 2))) := by
  have hstat : IsInnerStationary ℂ gaussProcess := gaussMeasure.isInnerStationary_expLp
  have hre (η : ℝ) : (𝓕 (autocov gaussProcess) η).re = Real.exp (-π * η ^ 2) := by
    rw [fourier_autocov_gaussProcess,
      show (-π * (η : ℂ) ^ 2) = ((-π * η ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · simpa only [hre] using hstat.spectralMeasure_eq_withDensity_fourier
      continuousAt_gaussProcess integrable_autocov_gaussProcess
  · simpa only [hre] using hstat.tendsto_periodogram_fourier_re
      continuousAt_gaussProcess integrable_autocov_gaussProcess ξ

/-- The finitely supported subspace of `ℓ²(ℕ, ℂ)`. -/
private def finSuppL2 : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ))

/-- Every vector in `finSuppL2` vanishes outside a finite set of coordinates. -/
private theorem exists_finset_eq_zero_of_mem_finSuppL2 {v : lp (fun _ : ℕ ↦ ℂ) 2}
    (hv : v ∈ finSuppL2) : ∃ s : Finset ℕ, ∀ n ∉ s, v n = 0 := by
  refine Submodule.span_induction (p := fun w _ ↦ ∃ s : Finset ℕ, ∀ n ∉ s, w n = 0)
    ?_ ⟨∅, fun _ _ ↦ rfl⟩ ?_ ?_ hv
  · rintro _ ⟨k, rfl⟩
    exact ⟨{k}, fun n hn ↦ by simp [lp.single_apply, Finset.mem_singleton.not.mp hn]⟩
  · rintro x y _ _ ⟨sx, hx⟩ ⟨sy, hy⟩
    exact ⟨sx ∪ sy, fun n hn ↦ by
      simp [hx n (fun h ↦ hn (Finset.mem_union_left _ h)),
        hy n (fun h ↦ hn (Finset.mem_union_right _ h))]⟩
  · rintro c x _ ⟨sx, hx⟩
    exact ⟨sx, fun n hn ↦ by simp [hx n hn]⟩

/-- The geometric sequence `n ↦ (1 / 2) ^ n` lies in `ℓ²(ℕ, ℂ)`. -/
private def geomL2 : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n : ℂ), by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hq (n : ℕ) : ‖((1 / 2 : ℝ) ^ n : ℂ)‖ ^ (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) ^ n := by
      rw [ENNReal.toReal_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), rpow_two, ← pow_mul, mul_comm, pow_mul]
      norm_num
    simp_rw [hq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

/-- `finSuppL2` is not complete: `geomL2` lies in its closure but not in `finSuppL2`. -/
private theorem not_completeSpace_finSuppL2 : ¬ CompleteSpace finSuppL2 := by
  intro hcomp
  have hclosed := (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
  have hsum : HasSum (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k : ℂ) • lp.single 2 k (1 : ℂ)) geomL2 :=
    (lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) geomL2).congr_fun fun k ↦ by
      ext n; by_cases hnk : n = k <;> simp [lp.single_apply, geomL2, hnk]
  obtain ⟨s, hs⟩ := exists_finset_eq_zero_of_mem_finSuppL2 <|
    hclosed.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun N ↦
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  exact pow_ne_zero (s.sup id + 1) (by norm_num : ((1 / 2 : ℝ) : ℂ) ≠ 0)
    (hs (s.sup id + 1) fun hmem' ↦ by
      have := Finset.le_sup (f := id) hmem'; simp only [id_eq] at this; omega)

/-- Sharpness of `[CompleteSpace E]` in `tendsto_integral_mul_periodogram`: in `finSuppL2`, the
constant unit family has `∫ 1 ∂spectralMeasure X = 1`, while every periodogram vanishes. -/
example : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (X : ℝ → E),
    IsInnerStationary ℂ X ∧ ContinuousAt X 0 ∧
    ¬ Tendsto (fun T ↦ ∫ ξ, (BoundedContinuousFunction.const ℝ (1 : ℝ)) ξ * periodogram X T ξ)
        atTop (𝓝 (∫ ξ, (BoundedContinuousFunction.const ℝ (1 : ℝ)) ξ ∂spectralMeasure X)) := by
  let z : finSuppL2 := ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), Submodule.subset_span ⟨0, rfl⟩⟩
  refine ⟨finSuppL2, inferInstance, inferInstance, fun _ ↦ z,
    isInnerStationary_iff.2 fun _ _ ↦ rfl, continuous_const.continuousAt, ?_⟩
  have hzero (T ξ : ℝ) : periodogram (fun _ : ℝ ↦ z) T ξ = 0 := by
    rw [periodogram_def, intervalIntegral.intervalIntegral_eq_integral_uIoc,
      integral_of_not_completeSpace not_completeSpace_finSuppL2, smul_zero, norm_zero,
      zero_pow two_ne_zero, zero_div]
  have hz : ‖z‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1; simp [lp.norm_single]
  have hspec : spectralMeasure (fun _ : ℝ ↦ z) = Measure.dirac 0 := by
    simpa [hz] using spectralMeasure_exp_smul 0 z
  simp only [hzero, mul_zero, integral_zero, hspec, BoundedContinuousFunction.const_apply,
    integral_dirac]
  exact fun hlim ↦ zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Orthonormal white-noise basis vector `δ_t` in `ℓ²(ℝ, ℂ)`. -/
private def whiteNoise (t : ℝ) : lp (fun _ : ℝ ↦ ℂ) 2 :=
  lp.single (E := fun _ : ℝ ↦ ℂ) 2 t 1

/-- Adding `whiteNoise` to `gaussProcess` destroys continuity at `0`. -/
private theorem not_continuousAt_gaussPlusWhiteNoise :
    ¬ ContinuousAt (fun t : ℝ ↦ WithLp.toLp 2 (gaussProcess t, whiteNoise t)) 0 := by
  intro hc
  set X : ℝ → WithLp 2 (Lp ℂ 2 gaussMeasure × lp (fun _ : ℝ ↦ ℂ) 2) :=
    fun t ↦ WithLp.toLp 2 (gaussProcess t, whiteNoise t)
  have hge (t : ℝ) (ht : t ≠ 0) : (1 : ℝ) ≤ ‖X t - X 0‖ := by
    have hsq : ‖whiteNoise t - whiteNoise 0‖ ≤ ‖X t - X 0‖ := by
      have h := WithLp.prod_norm_sq_eq_of_L2 (X t - X 0)
      change ‖X t - X 0‖ ^ 2 = ‖(X t - X 0).fst‖ ^ 2 + ‖whiteNoise t - whiteNoise 0‖ ^ 2 at h
      nlinarith [norm_nonneg (X t - X 0), norm_nonneg (whiteNoise t - whiteNoise 0)]
    have h1 : (1 : ℝ) ≤ ‖whiteNoise t - whiteNoise 0‖ := by
      simpa [whiteNoise, lp.single_apply, ht] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (whiteNoise t - whiteNoise 0) t
    exact h1.trans hsq
  obtain ⟨δ, hδ, hlt⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mp hc) (1 / 2) (by norm_num))
  have hpt := hlt (y := δ / 2)
    (by simp only [Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ]; norm_num; linarith)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hpt
  linarith [hge (δ / 2) (half_pos hδ).ne']

/-- Sharpness of `ContinuousAt X 0` in both `spectralMeasure_eq_withDensity_fourier` and
`tendsto_periodogram_fourier`: adding white noise `W t = δ_t` to `gaussProcess` keeps stationarity
and integrable autocovariance with `𝓕 (autocov X) = exp (-πξ²)`, while forcing
`spectralMeasure X = 0` and `periodogram X T 0 = 0`. -/
example : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (X : ℝ → E), IsInnerStationary ℂ X ∧ Integrable (autocov X) ∧
    spectralMeasure X ≠ volume.withDensity (fun ξ ↦ ENNReal.ofReal (𝓕 (autocov X) ξ).re) ∧
    ¬ Tendsto (fun T ↦ (periodogram X T 0 : ℂ)) atTop (𝓝 (𝓕 (autocov X) 0)) := by
  let X : ℝ → WithLp 2 (Lp ℂ 2 gaussMeasure × lp (fun _ : ℝ ↦ ℂ) 2) :=
    fun t ↦ WithLp.toLp 2 (gaussProcess t, whiteNoise t)
  have hstatY : IsInnerStationary ℂ gaussProcess := gaussMeasure.isInnerStationary_expLp
  have hstat : IsInnerStationary ℂ X := by
    refine isInnerStationary_iff.2 fun s t ↦ ?_
    have hW : ⟪whiteNoise s, whiteNoise t⟫_ℂ = ⟪whiteNoise 0, whiteNoise (t - s)⟫_ℂ := by
      by_cases hst : t = s <;>
        simp [hst, whiteNoise, lp.inner_single_left, lp.single_apply, sub_eq_zero, eq_comm]
    simpa only [X, WithLp.prod_inner_apply, WithLp.ofLp_toLp] using
      congrArg₂ (· + ·) (isInnerStationary_iff.1 hstatY s t) hW
  have hae : autocov X =ᵐ[volume] autocov gaussProcess := by
    filter_upwards [show ({0} : Set ℝ)ᶜ ∈ ae volume by simp [mem_ae_iff]] with τ hτ
    have hne : τ ≠ 0 := hτ
    simp only [autocov_def, X, whiteNoise, WithLp.prod_inner_apply, lp.inner_single_left,
      lp.single_apply, Pi.single_apply, hne.symm, ↓reduceIte, inner_zero_right, add_zero]
  have hft : 𝓕 (autocov X) = 𝓕 (autocov gaussProcess) := by
    ext ξ; rw [Real.fourier_eq, Real.fourier_eq]
    exact integral_congr_ae (hae.mono fun τ hτ ↦ by dsimp only; rw [hτ])
  have hspec0 :=
    hstat.spectralMeasure_eq_zero_of_not_continuousAt_zero not_continuousAt_gaussPlusWhiteNoise
  have hper0 (T : ℝ) :=
    hstat.periodogram_eq_zero_of_not_continuousAt_zero not_continuousAt_gaussPlusWhiteNoise T 0
  refine ⟨_, inferInstance, inferInstance, inferInstance, X, hstat,
    integrable_autocov_gaussProcess.congr hae.symm, ?_, ?_⟩
  · intro heq
    have hmass := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) heq
    rw [hspec0, FunLike.coe_zero, Pi.zero_apply, hft,
      ← hstatY.spectralMeasure_eq_withDensity_fourier
        continuousAt_gaussProcess integrable_autocov_gaussProcess,
      hstatY.spectralMeasure_univ continuousAt_gaussProcess, norm_gaussProcess_zero_sq,
      ENNReal.ofReal_one] at hmass
    exact zero_ne_one hmass
  · simp only [hper0, Complex.ofReal_zero, hft, fourier_autocov_gaussProcess, zero_pow two_ne_zero,
      mul_zero, Complex.exp_zero]
    exact fun hlim ↦ zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Sharpness of `Integrable (autocov X)` in both `spectralMeasure_eq_withDensity_fourier` and
`tendsto_periodogram_fourier`: the constant unit family in `ℂ` has `spectralMeasure = dirac 0` and
`periodogram X T 0 = T → ∞`, whereas `𝓕 (autocov X) = 0`. -/
example : ∃ X : ℝ → ℂ, IsInnerStationary ℂ X ∧ ContinuousAt X 0 ∧
    spectralMeasure X ≠ volume.withDensity (fun ξ ↦ ENNReal.ofReal (𝓕 (autocov X) ξ).re) ∧
    ¬ Tendsto (fun T ↦ (periodogram X T 0 : ℂ)) atTop (𝓝 (𝓕 (autocov X) 0)) := by
  let X : ℝ → ℂ := fun _ ↦ 1
  have hni : ¬ Integrable (autocov X) := by
    rw [show autocov X = fun _ : ℝ ↦ (1 : ℂ) from funext fun _ ↦ by simp [autocov_def, X],
      integrable_const_iff]
    rintro (h0 | hfin)
    · exact one_ne_zero h0
    · exact hfin.measure_univ_lt_top.ne Real.volume_univ
  have hft : 𝓕 (autocov X) = 0 := by
    ext ξ; rw [Real.fourier_eq, Pi.zero_apply]
    exact integral_undef ((Real.fourierIntegral_convergent_iff ξ).not.mpr hni)
  refine ⟨X, isInnerStationary_iff.2 fun _ _ ↦ rfl, continuous_const.continuousAt, ?_, ?_⟩
  · have hspec : spectralMeasure X = Measure.dirac 0 := by
      simpa [X] using spectralMeasure_exp_smul 0 (1 : ℂ)
    rw [hspec, hft]
    exact fun heq ↦ by simpa using congrArg (fun μ : Measure ℝ ↦ μ Set.univ) heq
  · rw [hft, Pi.zero_apply]
    intro hlim
    have hre : Tendsto (fun T : ℝ ↦ periodogram X T 0) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
        (Complex.continuous_re.tendsto _).comp hlim
    exact not_tendsto_atTop_of_tendsto_nhds hre <|
      tendsto_id.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
        simp only [id_eq, periodogram_def, X, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero,
          Complex.exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
          norm_smul, norm_one, Real.norm_eq_abs, abs_of_pos hT, sq, mul_div_cancel_right₀ _ hT.ne'])

end Examples

end TauCeti
