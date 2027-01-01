/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convolution.AtInfinity
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Causal exponential integrals

The one-sided exponential of rate `rate > 0` has integral `1 / rate`. Convolution by this
kernel gives a causal Volterra operator on the real line, bounded on each `Lᵖ` for
`1 ≤ p ≤ ∞`. For input extended by zero from the positive half-line, the operator
agrees at every nonnegative time with the integral starting at zero. A function dominated on a
measurable set by a multiple of the causal integral of an input's norm, extended by zero from that
set, inherits the `Lᵖ` bound of the input on the set.
-/

public section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Interval Convolution Topology

namespace TauCeti

open Complex in
/-- **An Abelian average.** If `g` is locally integrable on `[0, ∞)` and tends to `c` at infinity,
then `∫₀^T e^{-s(T - u)} g(u) du` tends to `c / s` for `Re s > 0`. -/
theorem tendsto_intervalIntegral_cexp_neg_mul_sub_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {s : ℂ} {g : ℝ → E} {c : E}
    (hg : LocallyIntegrableOn g (Ici 0)) (hc : Tendsto g atTop (𝓝 c)) (hs : 0 < s.re) :
    Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, cexp (-s * (T - u)) • g u) atTop (𝓝 (s⁻¹ • c)) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖)))
  let a := max b 0
  have ha : 0 ≤ a := le_max_right _ _
  let tail := (Ioi a).indicator g
  have ht : Tendsto tail atTop (𝓝 c) := hc.congr' <| by
    filter_upwards [eventually_gt_atTop a] with t ht using (indicator_of_mem ht g).symm
  have hneg : (-s).re < 0 := by simpa using hs
  have hlim := tendsto_posConvolution_atTop (lsmul ℝ ℂ) (M := ‖c‖ + 1)
    (integrableOn_exp_mul_complex_Ioi hneg 0)
    ((hg.mono_set Ioi_subset_Ici_self).aestronglyMeasurable.indicator measurableSet_Ioi)
    (f := tail) (.of_forall fun t ↦ by
      by_cases h : a < t
      · simpa [tail, h] using (hb t ((le_max_left b 0).trans h.le)).le
      · simp [tail, h, add_nonneg (norm_nonneg c) zero_le_one]) ht
  rw [integral_exp_mul_complex_Ioi hneg] at hlim
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div, lsmul_apply] at hlim
  have hzero : Tendsto (fun T : ℝ ↦ cexp (-s * T)) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff] using tendsto_const_nhds.neg_mul_atTop hneg tendsto_id
  have h := (hzero.smul_const (∫ u in (0 : ℝ)..a, cexp (s * u) • g u)).add hlim
  rw [zero_smul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop a] with T hT
  have hpos := ha.trans_lt hT
  let F := fun u : ℝ ↦ cexp (-s * (T - u)) • g u
  have hint : IntervalIntegrable F volume 0 T :=
    (hg.integrableOn_uIcc_of_Ici hpos.le).intervalIntegrable.continuousOn_smul (by fun_prop)
  have htail : posConvolution (fun t : ℝ ↦ cexp (-s * t)) tail (lsmul ℝ ℂ) volume T =
      ∫ u in a..T, F u := by
    rw [posConvolution, indicator_of_mem hpos]
    have heq := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
      ((Ioi a).indicator F) T
    rw [sub_self, sub_zero] at heq
    refine Eq.trans (b := ∫ u in (0 : ℝ)..T, (Ioi a).indicator F u) ?_ ?_
    · simpa [tail, F, indicator, smul_ite] using heq
    rw [intervalIntegral.integral_of_le hpos.le, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi, sup_eq_right.mpr ha,
      intervalIntegral.integral_of_le hT.le]
  have h₁ : IntervalIntegrable F volume 0 a := hint.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le hpos.le]
    exact Icc_subset_Icc_right hT.le)
  have h₂ : IntervalIntegrable F volume a T := hint.mono_set (by
    rw [uIcc_of_le hT.le, uIcc_of_le hpos.le]
    exact Icc_subset_Icc_left ha)
  change _ + _ = ∫ u in (0 : ℝ)..T, F u
  rw [htail, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [F, smul_smul, ← Complex.exp_add, show -s * (T - u) = -s * T + s * u by ring]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The causal exponential kernel of rate `rate`, supported on the nonnegative half-line. -/
noncomputable def causalExpKernel (rate : ℝ) : ℝ → ℝ :=
  (Ici 0).indicator (fun s ↦ Real.exp (-rate * s))

/-- The causal exponential Volterra integral with lower endpoint at minus infinity. -/
noncomputable def causalExpVolterra (rate : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in Iic t, Real.exp (-rate * (t - s)) • f s

/-- On the nonnegative half-line the causal kernel is the exponential. -/
@[simp]
theorem causalExpKernel_of_nonneg (rate : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    causalExpKernel rate s = Real.exp (-rate * s) :=
  indicator_of_mem (mem_Ici.mpr hs) _

/-- On the negative half-line the causal kernel vanishes. -/
@[simp]
theorem causalExpKernel_of_neg (rate : ℝ) {s : ℝ} (hs : s < 0) :
    causalExpKernel rate s = 0 :=
  indicator_of_notMem (fun h ↦ hs.not_ge (mem_Ici.mp h)) _

/-- The causal exponential kernel is pointwise nonnegative. -/
theorem causalExpKernel_nonneg (rate s : ℝ) : 0 ≤ causalExpKernel rate s :=
  indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s

/-- Positive decay rate makes the kernel integrable on the whole real line. -/
theorem integrable_causalExpKernel {rate : ℝ} (hrate : 0 < rate) :
    Integrable (causalExpKernel rate) := by
  rw [causalExpKernel, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0

/-- The integral of the kernel is the reciprocal of its decay rate. -/
theorem integral_causalExpKernel {rate : ℝ} (hrate : 0 < rate) :
    ∫ s, causalExpKernel rate s = rate⁻¹ := by
  rw [causalExpKernel, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hrate)]
  simp [one_div]

private theorem eLpNorm_one_causalExpKernel {rate : ℝ} (hrate : 0 < rate) :
    eLpNorm (causalExpKernel rate) 1 volume = ENNReal.ofReal rate⁻¹ := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_causalExpKernel hrate).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_causalExpKernel hrate)]
  simp_rw [Real.norm_of_nonneg (causalExpKernel_nonneg _ _)]
  rw [integral_causalExpKernel hrate]

/-- The causal integral is the convolution by the one-sided exponential kernel. -/
theorem causalExpVolterra_eq_convolution (rate : ℝ) (f : ℝ → E) :
    causalExpVolterra rate f = causalExpKernel rate ⋆[lsmul ℝ ℝ, volume] f := by
  funext t
  rw [causalExpVolterra, convolution_def, ← integral_sub_left_eq_self _ volume t,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact ae_of_all _ fun s ↦ by
    simp only [sub_sub_self, lsmul_apply]
    by_cases hs : s ≤ t
    · rw [indicator_of_mem (mem_Iic.mpr hs), causalExpKernel_of_nonneg _ (sub_nonneg.mpr hs)]
    · rw [indicator_of_notMem (fun h ↦ hs (mem_Iic.mp h)),
        causalExpKernel_of_neg _ (sub_neg.mpr (lt_of_not_ge hs)), zero_smul]

/-- Young's inequality for the causal exponential integral, with exact kernel mass. -/
theorem eLpNorm_causalExpVolterra_le {rate : ℝ} (hrate : 0 < rate) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (causalExpVolterra rate f) p volume ≤
      ENNReal.ofReal rate⁻¹ * eLpNorm f p volume := by
  rw [causalExpVolterra_eq_convolution]
  refine (eLpNorm_convolution_le (lsmul ℝ ℝ) (integrable_causalExpKernel hrate).aestronglyMeasurable
    hf hp).trans ?_
  rw [eLpNorm_one_causalExpKernel hrate]
  calc
    _ ≤ 1 * ENNReal.ofReal rate⁻¹ * eLpNorm f p volume := by
      gcongr
      exact opENorm_lsmul_le
    _ = _ := by rw [one_mul]

/-- The causal exponential integral preserves `Lᵖ` for `1 ≤ p ≤ ∞`. -/
theorem memLp_causalExpVolterra {rate : ℝ} (hrate : 0 < rate) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → E} (hf : MemLp f p volume) : MemLp (causalExpVolterra rate f) p volume := by
  rw [causalExpVolterra_eq_convolution]
  exact (integrable_causalExpKernel hrate).memLp_convolution (lsmul ℝ ℝ) hf hp

/-- The causal integral on a half-line equals the forward interval integral after zero extension. -/
theorem causalExpVolterra_indicator_Ici {rate a t : ℝ} (hat : a ≤ t) (f : ℝ → E) :
    causalExpVolterra rate ((Ici a).indicator f) t =
      ∫ s in a..t, Real.exp (-rate * (t - s)) • f s := by
  rw [causalExpVolterra, intervalIntegral.integral_of_le hat,
    restrict_Ioc_eq_restrict_Icc, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact ae_of_all _ fun s ↦ by
    by_cases hs : s ∈ Icc a t
    · rw [indicator_of_mem hs, indicator_of_mem hs.2, indicator_of_mem hs.1]
    · rw [indicator_of_notMem hs]
      by_cases ht : s ∈ Iic t
      · have ha : s ∉ Ici a := fun ha ↦ hs (mem_Icc.mpr ⟨mem_Ici.mp ha, mem_Iic.mp ht⟩)
        rw [indicator_of_mem ht, indicator_of_notMem ha, smul_zero]
      · rw [indicator_of_notMem ht]


/-- Differences of causal integrals satisfy the same Young bound as a single input. -/
theorem eLpNorm_causalExpVolterra_sub_le {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℝ → E} (hf : MemLp f p volume) (hg : MemLp g p volume) :
    eLpNorm (causalExpVolterra rate f - causalExpVolterra rate g) p volume ≤
      ENNReal.ofReal rate⁻¹ * eLpNorm (f - g) p volume := by
  have hk := integrable_causalExpKernel hrate
  have heq :
      causalExpVolterra rate f - causalExpVolterra rate g =ᵐ[volume]
        causalExpVolterra rate (f - g) := by
    simp only [causalExpVolterra_eq_convolution]
    filter_upwards [hk.ae_convolution_exists_of_memLp (lsmul ℝ ℝ) hf hp,
      hk.ae_convolution_exists_of_memLp (lsmul ℝ ℝ) hg hp] with t hft hgt
    simp only [Pi.sub_apply, convolution_def, map_sub]
    exact (integral_sub hft hgt).symm
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_causalExpVolterra_le hrate hp (hf.sub hg).aestronglyMeasurable

omit [NormedSpace ℝ E] in
/-- On a measurable set `S`, a function dominated by a multiple of the causal exponential integral
of the input norm extended by zero from `S` belongs to the same `Lᵖ` space on `S`, with norm at most
`c / rate` times the input norm. The comparison is only required almost everywhere on `S`. -/
theorem memLp_and_lpNorm_le_of_causalExpVolterra_indicator_bound {F : Type*}
    [NormedAddCommGroup F] {rate c : ℝ} (hrate : 0 < rate) (hc : 0 ≤ c) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → F} {g : ℝ → E}
    (hf : MemLp f p (volume.restrict S)) (hg : AEStronglyMeasurable g (volume.restrict S))
    (h : ∀ᵐ t ∂volume.restrict S, ‖g t‖ ≤
      c * causalExpVolterra rate (S.indicator fun s ↦ ‖f s‖) t) :
    MemLp g p (volume.restrict S) ∧
      lpNorm g p (volume.restrict S) ≤ (c / rate) * lpNorm f p (volume.restrict S) := by
  let u := S.indicator (fun s ↦ ‖f s‖)
  have hu : MemLp u p volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hf.norm
  let v := c • causalExpVolterra rate u
  have hv : MemLp v p volume := (memLp_causalExpVolterra hrate hp hu).const_smul c
  have hdom : ∀ᵐ t ∂volume.restrict S, ‖g t‖ ≤ v t := by
    simpa only [v, Pi.smul_apply, smul_eq_mul] using h
  have hn : eLpNorm g p (volume.restrict S) ≤ eLpNorm v p volume :=
    (eLpNorm_mono_ae_real hg hdom).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hvnorm :
      eLpNorm v p volume ≤ ENNReal.ofReal (c / rate) * eLpNorm f p (volume.restrict S) := by
    have he : eLpNorm v p volume = ENNReal.ofReal c *
        eLpNorm (causalExpVolterra rate u) p volume := by
      simp only [v, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hc]
    rw [he]
    calc
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal rate⁻¹ * eLpNorm u p volume) := by
        gcongr
        exact eLpNorm_causalExpVolterra_le hrate hp hu.aestronglyMeasurable
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc, ← div_eq_mul_inv]
        dsimp only [u]
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
          eLpNorm_norm _ hf.aestronglyMeasurable]
  refine ⟨(hv.restrict S).mono' hg hdom, ?_⟩
  simpa only [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hc hrate.le)]
    using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) (hn.trans hvnorm)

omit [NormedSpace ℝ E] in
/-- On a bounded time interval, a function dominated by a multiple of the causal exponential
integral of the input norm belongs to the same `Lᵖ` space with norm at most `c / rate` times the
input norm. The comparison is only required almost everywhere on that interval. -/
theorem memLp_and_lpNorm_le_of_causalExpVolterra_bound {F : Type*} [NormedAddCommGroup F]
    {rate c T : ℝ} (hrate : 0 < rate) (hc : 0 ≤ c) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → F} {g : ℝ → E} (hf : MemLp f p (volume.restrict (Icc 0 T)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t‖ ≤
      c * ∫ s in (0 : ℝ)..t, Real.exp (-rate * (t - s)) * ‖f s‖) :
    MemLp g p (volume.restrict (Icc 0 T)) ∧
      lpNorm g p (volume.restrict (Icc 0 T)) ≤
        (c / rate) * lpNorm f p (volume.restrict (Icc 0 T)) := by
  let S := Icc (0 : ℝ) T
  let u := S.indicator (fun s ↦ ‖f s‖)
  have hpoint {t : ℝ} (ht : t ∈ S) :
      causalExpVolterra rate u t = ∫ s in (0 : ℝ)..t, Real.exp (-rate * (t - s)) * ‖f s‖ := by
    have hzero : (Ici (0 : ℝ)).indicator u = u := by
      ext s
      by_cases hs : s ∈ Ici (0 : ℝ)
      · exact indicator_of_mem hs _
      · have hS : s ∉ Icc 0 T := fun hS ↦ hs (mem_Ici.mpr (mem_Icc.mp hS).1)
        simp only [u, S, indicator_of_notMem hs, indicator_of_notMem hS]
    rw [← hzero, causalExpVolterra_indicator_Ici ht.1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsS : s ∈ Icc 0 T := mem_Icc.mpr ⟨hs.1, hs.2.trans ht.2⟩
    simp only [u, S, indicator_of_mem hsS, smul_eq_mul]
  refine memLp_and_lpNorm_le_of_causalExpVolterra_indicator_bound hrate hc hp measurableSet_Icc
    hf hg ?_
  filter_upwards [h, ae_restrict_mem (s := S) measurableSet_Icc] with t ht htS
  rwa [hpoint htS]

omit [NormedSpace ℝ E] in
/-- The `L²` pairing of a potential with a field controlled by its causal exponential envelope
is bounded by `(c / rate) ‖f‖₂²`, with norms taken up to the same truncation time. -/
theorem integral_mul_norm_le_of_causalExpVolterra_bound {F : Type*} [NormedAddCommGroup F]
    {rate c T : ℝ} (hrate : 0 < rate) (hc : 0 ≤ c)
    {f : ℝ → F} {g : ℝ → E} (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t‖ ≤
      c * ∫ s in (0 : ℝ)..t, Real.exp (-rate * (t - s)) * ‖f s‖) :
    (∫ t in Icc 0 T, ‖f t‖ * ‖g t‖) ≤ (c / rate) * lpNorm f 2 (volume.restrict (Icc 0 T)) ^ 2 := by
  obtain ⟨hg₂, hbound⟩ := memLp_and_lpNorm_le_of_causalExpVolterra_bound hrate hc
    (by norm_num) hf hg h
  have hf₂ : MemLp (fun t ↦ ‖f t‖) (ENNReal.ofReal 2) (volume.restrict (Icc 0 T)) := by
    simpa using hf.norm
  have hg₂' : MemLp (fun t ↦ ‖g t‖) (ENNReal.ofReal 2) (volume.restrict (Icc 0 T)) := by
    simpa using hg₂.norm
  have hpair := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf₂ hg₂'
  simp only [norm_norm] at hpair
  calc
    _ ≤ lpNorm f 2 (volume.restrict (Icc 0 T)) * lpNorm g 2 (volume.restrict (Icc 0 T)) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero
        ENNReal.ofNat_ne_top hg]
      simpa only [ENNReal.toReal_ofNat, one_div] using hpair
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbound lpNorm_nonneg).trans_eq (by ring)

end TauCeti
