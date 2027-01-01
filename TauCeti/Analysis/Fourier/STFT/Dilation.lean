/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.TraceDefect
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Leakage under dilation and the asymptotics of eigenvalue counts

Write `κ(u) = |V_g g(u)|²` for the spectrogram of a window `g` against itself. By Tonelli and
translation invariance, the `leakage` of `g` across the boundary of a measurable region `Ω` of
finite volume averages the volume lost under translation against `κ`:

  `2 D_g(Ω) = ∫ κ(u) |(Ω - u) ∆ Ω| du`      (`two_mul_leakage`).

Dilating the region by `R > 0` in both phase-space coordinates scales volumes by `R^(2d)`, so

  `2 D_g(RΩ) / R^(2d) = ∫ κ(u) |(Ω - u/R) ∆ Ω| du`      (`two_mul_leakage_smul_div_pow`),

and the right side tends to zero by continuity of translation in measure and dominated convergence
with the integrable majorant `2 |Ω| κ` (`tendsto_leakage_smul_div_pow`). This holds for every
window. For a unit window the leakage is the trace defect of the concentration operator, so the
counting bound `finite_and_abs_ncard_sub_volume_real_le_leakage_div` shows that, for every
threshold `0 < t < 1`, the number of eigenvalues of the concentration operator on `RΩ` above `t`,
counted with multiplicity, is `R^(2d) |Ω| + o(R^(2d))`
(`tendsto_ncard_div_pow_of_concentration_smul`), while the number of eigenvalues in
`[δ, 1 - δ]` is `o(R^(2d))` (`tendsto_ncard_Icc_div_pow_of_concentration_smul`).

This is a Weyl law for time-frequency localization operators. It extends Abreu–Gröchenig–Romero,
*On accumulated spectrograms*, Proposition 1.1, to every measurable region of finite volume.
-/

public section

noncomputable section

open MeasureTheory Filter Module TauCeti
open scoped ENNReal Topology symmDiff Pointwise

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

variable {Ω : Set (E × E)}

/-- For fixed `z`, the inner leakage integral is a translation integral of the spectrogram. -/
private theorem setIntegral_compl_norm_stft_sub_sq (g : H) (hΩ : MeasurableSet Ω) (z : E × E) :
    ∫ w in Ωᶜ, ‖stft g g (w - z)‖ ^ 2 =
      ∫ u, ((fun x ↦ x + u) ⁻¹' Ωᶜ).indicator 1 z * ‖stft g g u‖ ^ 2 := by
  rw [← integral_indicator hΩ.compl,
    ← integral_add_left_eq_self (fun w ↦ Ωᶜ.indicator (fun w ↦ ‖stft g g (w - z)‖ ^ 2) w) z]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases h : z + u ∈ Ω <;> simp [Set.indicator, h]

/-- The leakage integrates, against the spectrogram `|V_g g|²`, the volume of the part of `Ω`
carried out of `Ω` by each translation. -/
private theorem leakage_eq_integral_measureReal_sdiff (g : H) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) :
    leakage g Ω =
      ∫ u, volume.real (Ω \ (fun x ↦ x + u) ⁻¹' Ω) * ‖stft g g u‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hfin
  have hκm : Measurable fun u : E × E ↦ ‖stft g g u‖ ^ 2 :=
    ((continuous_stft g g).norm.pow 2).measurable
  rw [leakage_def]
  simp_rw [setIntegral_compl_norm_stft_sub_sq g hΩ]
  have hint : Integrable (Function.uncurry fun (z u : E × E) ↦
      ((fun x ↦ x + u) ⁻¹' Ωᶜ).indicator 1 z * ‖stft g g u‖ ^ 2)
      ((volume.restrict Ω).prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod (integrable_norm_stft_sq g g)).mono' ?_
      (.of_forall fun p ↦ ?_)
    · refine (Measurable.mul ?_ (hκm.comp measurable_snd)).aestronglyMeasurable
      exact (measurable_const.indicator hΩ.compl).comp (measurable_fst.add measurable_snd)
    · obtain ⟨z, u⟩ := p
      by_cases h : z + u ∈ Ω <;> simp [Set.indicator, h]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have hm : MeasurableSet ((fun x ↦ x + u) ⁻¹' Ωᶜ) := measurable_add_const u hΩ.compl
  simp only
  rw [integral_mul_const, integral_indicator_one hm, measureReal_restrict_apply hm,
    Set.preimage_compl, Set.inter_comm, Set.sdiff_eq]

/-- The volume carried out of `Ω` by a translation is half the volume of the symmetric
difference of `Ω` and its translate. -/
private theorem two_mul_measureReal_sdiff_preimage_add (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) (u : E × E) :
    2 * volume.real (Ω \ (fun x ↦ x + u) ⁻¹' Ω) = volume.real (((fun x ↦ x + u) ⁻¹' Ω) ∆ Ω) := by
  have hA : MeasurableSet ((fun x ↦ x + u) ⁻¹' Ω) := measurable_add_const u hΩ
  have hvol : volume ((fun x ↦ x + u) ⁻¹' Ω) = volume Ω := measure_preimage_add_right _ _ _
  have hAfin : volume ((fun x ↦ x + u) ⁻¹' Ω) ≠ ∞ := hvol ▸ hfin
  rw [measureReal_symmDiff_eq hA hΩ hAfin hfin, measureReal_def, measureReal_def,
    measure_sdiff_symm hA.nullMeasurableSet hΩ.nullMeasurableSet hvol
      (measure_ne_top_of_subset Set.inter_subset_right hfin), two_mul]

/-- Twice the leakage of a window across the boundary of a measurable region of finite volume
is the average, against the spectrogram `|V_g g|²`, of the volume of the symmetric difference
of the region and its translates. -/
theorem two_mul_leakage (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    2 * leakage g Ω =
      ∫ u, ‖stft g g u‖ ^ 2 * volume.real (((fun x ↦ x + u) ⁻¹' Ω) ∆ Ω) := by
  rw [leakage_eq_integral_measureReal_sdiff g hΩ hfin, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only
  rw [← two_mul_measureReal_sdiff_preimage_add hΩ hfin u]
  ring

/-- Dilating a subset of phase space by `R > 0` multiplies its volume by `R ^ (2d)`. -/
private theorem measureReal_smul_set {R : ℝ} (hR : 0 < R) (s : Set (E × E)) :
    volume.real (R • s) = R ^ (2 * finrank ℝ E) * volume.real s := by
  simp [measureReal_def, Measure.addHaar_smul, finrank_prod, two_mul, abs_of_pos hR, hR.le]

/-- The dilation law for leakage: for `R > 0`, twice the leakage across the boundary of `R • Ω`,
divided by `R ^ (2d)`, averages the volume of the symmetric difference of `Ω` and its translate
by `R⁻¹ • u` against the spectrogram `|V_g g(u)|²`. -/
theorem two_mul_leakage_smul_div_pow (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    {R : ℝ} (hR : 0 < R) :
    2 * leakage g (R • Ω) / R ^ (2 * finrank ℝ E) =
      ∫ u, ‖stft g g u‖ ^ 2 * volume.real (((fun x ↦ x + R⁻¹ • u) ⁻¹' Ω) ∆ Ω) := by
  have hRfin : volume (R • Ω) ≠ ∞ := by simp [Measure.addHaar_smul, ENNReal.mul_eq_top, hfin]
  rw [two_mul_leakage g (hΩ.const_smul₀ R) hRfin, div_eq_iff (pow_pos hR _).ne',
    ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  -- Translating `R • Ω` by `u` is dilating the translate of `Ω` by `R⁻¹ • u`.
  have hpre : (fun x ↦ x + u) ⁻¹' (R • Ω) = R • ((fun x ↦ x + R⁻¹ • u) ⁻¹' Ω) := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', smul_add]
  simp only
  rw [hpre, ← Set.smul_set_symmDiff₀ hR.ne', measureReal_smul_set hR]
  ring

/-- The leakage of any window across the boundary of the dilates `R • Ω` of a measurable region
of finite volume is `o(R ^ (2d))` as `R → ∞`. -/
theorem tendsto_leakage_smul_div_pow (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    Tendsto (fun R : ℝ ↦ leakage g (R • Ω) / R ^ (2 * finrank ℝ E)) atTop (𝓝 0) := by
  have hsd := tendsto_measure_preimage_add_right_symmDiff_nhds_zero (mu := volume)
    hΩ.nullMeasurableSet hfin
  have hlim : Tendsto (fun R : ℝ ↦ ∫ u, ‖stft g g u‖ ^ 2 *
      volume.real (((fun x ↦ x + R⁻¹ • u) ⁻¹' Ω) ∆ Ω)) atTop (𝓝 0) := by
    rw [← integral_zero (E × E) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ ‖stft g g u‖ ^ 2 * (2 * volume.real Ω)) (.of_forall fun R ↦ ?_)
      (.of_forall fun R ↦ .of_forall fun u ↦ ?_) ((integrable_norm_stft_sq g g).mul_const _)
      (.of_forall fun u ↦ ?_)
    · refine (((continuous_stft g g).norm.pow 2).measurable.mul ?_).aestronglyMeasurable
      exact ((measurable_measure_preimage_add_right_symmDiff hΩ).comp
        (measurable_const_smul R⁻¹)).ennreal_toReal
    · have hA : volume.real ((fun x ↦ x + R⁻¹ • u) ⁻¹' Ω) = volume.real Ω := by
        rw [measureReal_def, measure_preimage_add_right, measureReal_def]
      have hle : volume.real (((fun x ↦ x + R⁻¹ • u) ⁻¹' Ω) ∆ Ω) ≤ 2 * volume.real Ω := by
        refine (measureReal_mono Set.symmDiff_subset_union
          (measure_union_ne_top (by rwa [measure_preimage_add_right]) hfin)).trans ?_
        exact (measureReal_union_le _ _).trans (by rw [hA, two_mul])
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    · have hu : Tendsto (fun R : ℝ ↦ R⁻¹ • u) atTop (𝓝 0) := by
        simpa only [zero_smul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const u
      have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hsd.comp hu))
      simpa [Function.comp_def, measureReal_def] using h.const_mul (‖stft g g u‖ ^ 2)
  have hhalf := hlim.const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hhalf
  refine hhalf.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [← two_mul_leakage_smul_div_pow g hΩ hfin hR]
  ring

variable {g : Lp ℂ 2 (volume : Measure E)} {ι : ℝ → Type*}
  {b : ∀ R, HilbertBasis (ι R) ℂ (Lp ℂ 2 (volume : Measure E))} {μ : ∀ R, ι R → ℝ}

/-- The Weyl law for concentration operators on dilated regions. Let `g` be a unit window, `Ω` a
measurable region of finite volume and `0 < t < 1`. For large `R`, choose a Hilbert eigenbasis
`b R` of the concentration operator on `R • Ω`, with eigenvalues `μ R`, and a set `s R` of basis
indices lying between the superlevel sets `{i | t < μ R i}` and `{i | t ≤ μ R i}`. Then the
number of indices in `s R`, divided by `R ^ (2d)`, tends to the volume of `Ω`. Both superlevel
counts, with multiplicity, are instances. -/
theorem tendsto_ncard_div_pow_of_concentration_smul (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞)
    (he : ∀ᶠ R in atTop, ∀ i,
      concentration g (hΩ.const_smul₀ R) (b R i) = (μ R i : ℂ) • b R i)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) {s : ∀ R, Set (ι R)}
    (hs : ∀ᶠ R in atTop, ∀ i ∈ s R, t ≤ μ R i) (hs' : ∀ᶠ R in atTop, ∀ i ∉ s R, μ R i ≤ t) :
    Tendsto (fun R ↦ ((s R).ncard : ℝ) / R ^ (2 * finrank ℝ E)) atTop
      (𝓝 (volume.real Ω)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_leakage_smul_div_pow g hΩ hfin).div_const (min t (1 - t))
  rw [zero_div] at hlim
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [he, hs, hs', eventually_gt_atTop 0] with R he hs hs' hR
  have hRfin : volume (R • Ω) ≠ ∞ := by simp [Measure.addHaar_smul, ENNReal.mul_eq_top, hfin]
  have hpow : 0 < R ^ (2 * finrank ℝ E) := pow_pos hR _
  have h := (finite_and_abs_ncard_sub_volume_real_le_leakage_div hg (hΩ.const_smul₀ R) hRfin
    he ht₀ ht₁ hs hs').2
  rw [measureReal_smul_set hR] at h
  rw [Real.norm_eq_abs, div_sub' hpow.ne', abs_div, abs_of_pos hpow, div_right_comm]
  gcongr

/-- For a unit window, the number of eigenvalues in `[δ, 1 - δ]` of the concentration operator on
the dilate `R • Ω` of a measurable region of finite volume, counted with multiplicity along any
Hilbert eigenbasis, is `o(R ^ (2d))` as `R → ∞`, for every `δ > 0`. -/
theorem tendsto_ncard_Icc_div_pow_of_concentration_smul (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞)
    (he : ∀ᶠ R in atTop, ∀ i,
      concentration g (hΩ.const_smul₀ R) (b R i) = (μ R i : ℂ) • b R i)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    Tendsto (fun R ↦ ({i | μ R i ∈ Set.Icc δ (1 - δ)}.ncard : ℝ) / R ^ (2 * finrank ℝ E))
      atTop (𝓝 0) := by
  rcases le_or_gt 1 δ with hδ₁ | hδ₁
  · -- For `δ ≥ 1` the interval `[δ, 1 - δ]` is empty.
    have h (R : ℝ) : {i | μ R i ∈ Set.Icc δ (1 - δ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi ↦ by linarith [hi.1, hi.2]
    simp only [h, Set.ncard_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  have hlim := (tendsto_leakage_smul_div_pow g hΩ hfin).div_const (δ * (1 - δ))
  rw [zero_div] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with R hR
    positivity
  filter_upwards [he, eventually_gt_atTop 0] with R he hR
  have hRfin : volume (R • Ω) ≠ ∞ := by simp [Measure.addHaar_smul, ENNReal.mul_eq_top, hfin]
  have h := (finite_and_ncard_le_re_trace_concentration_sub_sq_div hg.le (hΩ.const_smul₀ R)
    hRfin he hδ₀ hδ₁).2
  rw [re_trace_concentration_sub_sq hg (hΩ.const_smul₀ R) hRfin] at h
  rw [div_right_comm]
  gcongr

end TauCeti.TimeFrequencyAnalysis
