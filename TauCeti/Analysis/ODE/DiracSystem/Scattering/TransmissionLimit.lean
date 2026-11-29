/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Convolution.CausalExponential
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Square-integrable Dirac transmission

The forward exponential envelope of the Riccati variable is in `L²` on the positive half-line.
The primitive of the potential times the Riccati variable therefore converges absolutely, with a
common majorant above every positive imaginary height. Its exponential is the transmission limit.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Interval Topology

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

private theorem memLp_potential_Icc (hq : MemLp q 2 (volume.restrict (Ici 0))) (t : ℝ) :
    MemLp q 2 (volume.restrict (Icc 0 t)) :=
  hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)

private theorem integrableOn_potential_Icc (hq : MemLp q 2 (volume.restrict (Ici 0))) (t : ℝ) :
    IntegrableOn q (Icc 0 t) :=
  (memLp_potential_Icc hq t).integrable (by norm_num)

private theorem continuousOn_riccati_Icc {t : ℝ} (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ContinuousOn (fun s ↦ diracScatteringRiccati q s z) (Icc 0 t) := by
  rw [← uIcc_of_le ht]
  exact (absolutelyContinuousOnInterval_diracScatteringRiccati
    (integrableOn_potential_Icc hq t) ht hz).continuousOn

/-- The finite transmission coefficient is bounded by the exponential of the potential's squared
`L²` norm divided by the imaginary part of the spectral parameter. -/
theorem norm_diracScatteringA_le_exp_lpNorm_sq_div (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) (hz : 0 < z.im) :
    ‖diracScatteringA q t z‖ ≤ Real.exp (lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / z.im) := by
  have hr := continuousOn_riccati_Icc hq ht hz.le
  have hp := integral_mul_norm_le_of_causalExpVolterra_bound (rate := 2 * z.im) (c := 2)
    (by positivity) (by norm_num) (memLp_potential_Icc hq t)
    (hr.aestronglyMeasurable measurableSet_Icc) (by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 t) measurableSet_Icc] with s hs
      simpa only [neg_mul] using norm_diracScatteringRiccati_le_integral
        (integrableOn_potential_Icc hq s) hs.1 hz.le)
  have hi : IntervalIntegrable (fun s ↦ ‖q s‖ * ‖diracScatteringRiccati q s z‖) volume 0 t := by
    have hqint := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
      (integrableOn_potential_Icc hq t)
    rw [← uIcc_of_le ht] at hr
    exact hqint.norm.mul_continuousOn hr.norm
  rw [diracScatteringA_eq_exp_integral_mul_riccati (integrableOn_potential_Icc hq t) ht hz.le,
    Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun _ _ ↦
    norm_mul _ _ |>.le) hi).trans ?_
  rw [intervalIntegral.integral_of_le ht]
  refine (integral_mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    (Eventually.of_forall fun _ ↦ by positivity)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 hi)).trans (hp.trans ?_)
  have hn := lpNorm_mono_measure hq (Measure.restrict_mono
    (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0) le_rfl)
  calc
    (2 / (2 * z.im)) * lpNorm q 2 (volume.restrict (Icc 0 t)) ^ 2 ≤
        (2 / (2 * z.im)) * lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hn 2) (by positivity)
    _ = _ := by field_simp

/-- The logarithmic transmission bound on the upper half-plane in terms of the full `L²` norm. -/
theorem log_norm_diracScatteringA_le_lpNorm_sq_div
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (ht : 0 ≤ t) (hz : 0 < z.im) :
    Real.log ‖diracScatteringA q t z‖ ≤ lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / z.im :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le
    (one_le_norm_diracScatteringA (integrableOn_potential_Icc hq t) ht hz.le))).2
      (norm_diracScatteringA_le_exp_lpNorm_sq_div hq ht hz)

private theorem norm_riccati_le_causalExpVolterra (hq : MemLp q 2 (volume.restrict (Ici 0)))
    {η : ℝ} (hη : 0 < η) (hz : η ≤ z.im) (ht : 0 ≤ t) :
    ‖diracScatteringRiccati q t z‖ ≤
      2 * causalExpVolterra (2 * η) ((Ici 0).indicator (fun s ↦ ‖q s‖)) t := by
  rw [causalExpVolterra_indicator_Ici ht]
  simp only [smul_eq_mul, neg_mul]
  refine (norm_diracScatteringRiccati_le_integral (integrableOn_potential_Icc hq t) ht
    (hη.le.trans hz)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (integrableOn_potential_Icc hq t)
  have he (u : ℝ) : Continuous (fun s : ℝ ↦ Real.exp (-2 * u * (t - s))) := by fun_prop
  have hcmp := intervalIntegral.integral_mono_on ht
    (hi.norm.continuousOn_mul (he z.im).continuousOn)
    (hi.norm.continuousOn_mul (he η).continuousOn) (by
      intro s hs
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hs.2)
      linarith)
  simpa only [← neg_mul] using hcmp

private theorem exists_diracTransmission_majorant
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ → ℝ, IntegrableOn H (Ioi 0) ∧
      ∀ z : ℂ, η ≤ z.im →
        IntegrableOn (fun s ↦ q s * diracScatteringRiccati q s z) (Ioi 0) ∧
        ∀ s ∈ Ioi (0 : ℝ), ‖q s * diracScatteringRiccati q s z‖ ≤ H s := by
  let u := (Ici (0 : ℝ)).indicator (fun s ↦ ‖q s‖)
  let v := (2 : ℝ) • causalExpVolterra (2 * η) u
  have hu : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).2 hq.norm
  have hv : MemLp v 2 volume :=
    (memLp_causalExpVolterra (by positivity : 0 < 2 * η) (by norm_num) hu).const_smul (2 : ℝ)
  have hH : IntegrableOn (fun s ↦ u s * v s) (Ioi 0) :=
    (hu.integrable_mul hv).integrableOn.congr_fun (fun s _ ↦ Pi.mul_apply _ _ s) measurableSet_Ioi
  refine ⟨fun s ↦ u s * v s, hH, fun z hz ↦ ?_⟩
  have hpoint (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      ‖q s * diracScatteringRiccati q s z‖ ≤ u s * v s := by
    have hs' : s ∈ Ici (0 : ℝ) := Ioi_subset_Ici_self hs
    rw [norm_mul]
    simp only [u, v, indicator_of_mem hs', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_riccati_le_causalExpVolterra hq hη hz (mem_Ici.mp hs'))
      (norm_nonneg _)
  refine ⟨?_, hpoint⟩
  have hr : ContinuousOn (fun s ↦ diracScatteringRiccati q s z) (Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := hs
    have hsT : s < s + 1 := lt_add_of_pos_right s zero_lt_one
    have hc := continuousOn_riccati_Icc (z := z) hq (hs0.le.trans hsT.le) (hη.le.trans hz)
    exact (hc s ⟨hs0.le, hsT.le⟩).continuousAt
      (mem_of_superset (Ioo_mem_nhds hs0 hsT) Ioo_subset_Icc_self) |>.continuousWithinAt
  have hq' := (hq.mono_measure
    (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).aestronglyMeasurable
  refine hH.mono' ?_ ?_
  · exact (hq'.mul (hr.aestronglyMeasurable measurableSet_Ioi)).congr
      (Eventually.of_forall fun s ↦ Pi.mul_apply _ _ s)
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
      with s hs
    exact hpoint s hs

/-- The product in the Riccati primitive is absolutely integrable on the positive half-line. -/
theorem integrableOn_mul_diracScatteringRiccati (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) :
    IntegrableOn (fun s ↦ q s * diracScatteringRiccati q s z) (Ioi 0) := by
  obtain ⟨_, _, h⟩ := exists_diracTransmission_majorant hq hz
  exact (h z le_rfl).1

/-- The infinite-time transmission coefficient is the exponential of the full Riccati primitive. -/
def diracScatteringALimit (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  exp (∫ s in Ioi 0, q s * diracScatteringRiccati q s z)

/-- Integral formula for transmission at infinite time. -/
theorem diracScatteringALimit_def (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringALimit q z = exp (∫ s in Ioi 0, q s * diracScatteringRiccati q s z) := by
  rw [diracScatteringALimit]

/-- Riccati primitives converge uniformly above every strictly positive imaginary height. -/
theorem tendstoUniformlyOn_diracTransmissionPrimitive
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {η : ℝ} (hη : 0 < η) :
    TendstoUniformlyOn
      (fun t z ↦ ∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z)
      (fun z ↦ ∫ s in Ioi 0, q s * diracScatteringRiccati q s z) atTop {z | η ≤ z.im} := by
  obtain ⟨H, hH, hmajor⟩ := exists_diracTransmission_majorant hq hη
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdecay : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, H s) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ), hdecay.eventually_lt_const hε] with t ht hHt z hz
  obtain ⟨hI, hdom⟩ := hmajor z hz
  have he := intervalIntegral.integral_interval_add_Ioi hI (hI.mono_set (Ioi_subset_Ioi ht))
  rw [dist_eq_norm_sub, ← he, add_sub_cancel_left]
  have hb : ‖∫ s in Ioi t, q s * diracScatteringRiccati q s z‖ ≤ ∫ s in Ioi t, H s :=
    norm_integral_le_of_norm_le (hH.mono_set (Ioi_subset_Ioi ht)) (by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi t) measurableSet_Ioi] with s hs
      exact hdom s (Ioi_subset_Ioi ht hs))
  exact hb.trans_lt hHt

/-- Transmission converges uniformly on each half-plane above a strictly positive imaginary
height. -/
theorem tendstoUniformlyOn_diracScatteringA (hq : MemLp q 2 (volume.restrict (Ici 0)))
    {η : ℝ} (hη : 0 < η) :
    TendstoUniformlyOn (fun t z ↦ diracScatteringA q t z) (diracScatteringALimit q)
      atTop {z | η ≤ z.im} := by
  let C := lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / η
  let P (t : ℝ) (z : ℂ) := ∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z
  let L (z : ℂ) := ∫ s in Ioi 0, q s * diracScatteringRiccati q s z
  have hp : TendstoUniformlyOn P L atTop {z | η ≤ z.im} :=
    tendstoUniformlyOn_diracTransmissionPrimitive hq hη
  have hbound (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : η ≤ z.im) : (P t z).re ≤ C := by
    have hz' := hη.trans_le hz
    have ha := norm_diracScatteringA_le_exp_lpNorm_sq_div hq ht hz'
    rw [diracScatteringA_eq_exp_integral_mul_riccati (integrableOn_potential_Icc hq t) ht hz'.le,
      Complex.norm_exp] at ha
    exact (Real.exp_le_exp.mp ha).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hη hz)
  have hboundL (z : ℂ) (hz : z ∈ {w : ℂ | η ≤ w.im}) : (L z).re ≤ C :=
    le_of_tendsto (continuous_re.continuousAt.tendsto.comp (hp.tendsto_at hz))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbound t ht z hz)
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), hp (ε / Real.exp C) (by positivity)]
    with t ht hPt z hz
  have hlip := (Complex.lipschitzOnWith_exp_setOf_re_le C).dist_le_mul
    (x := L z) (y := P t z) (hboundL z hz) (hbound t ht z hz)
  rw [Real.coe_toNNReal _ (Real.exp_pos C).le] at hlip
  rw [diracScatteringALimit_def, diracScatteringA_eq_exp_integral_mul_riccati
    (integrableOn_potential_Icc hq t) ht (hη.le.trans hz)]
  exact hlip.trans_lt ((mul_lt_mul_of_pos_left (hPt z hz) (Real.exp_pos C)).trans_eq
    (mul_div_cancel₀ ε (Real.exp_ne_zero C)))

/-- Transmission has a locally uniform limit on the open upper half-plane. -/
theorem tendstoLocallyUniformlyOn_diracScatteringA (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    TendstoLocallyUniformlyOn (fun t z ↦ diracScatteringA q t z) (diracScatteringALimit q)
      atTop {z | 0 < z.im} := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  let η := z.im / 2
  have hη : 0 < η := half_pos (show 0 < z.im from hz)
  have hηz : η < z.im := half_lt_self (show 0 < z.im from hz)
  refine ⟨{w | η ≤ w.im}, mem_nhdsWithin_of_mem_nhds ?_,
    tendstoUniformlyOn_diracScatteringA hq hη⟩
  exact mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hηz)
    (fun _ hw ↦ le_of_lt hw)

/-- The transmission limit is holomorphic in the open upper half-plane. -/
theorem differentiableOn_diracScatteringALimit (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    DifferentiableOn ℂ (diracScatteringALimit q) {z | 0 < z.im} := by
  refine (tendstoLocallyUniformlyOn_diracScatteringA hq).differentiableOn ?_
    (isOpen_lt continuous_const continuous_im)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (differentiable_diracScatteringA
    (uIcc_of_le ht ▸ integrableOn_potential_Icc hq t)).differentiableOn

/-- The infinite-time transmission still has norm at least one in the upper half-plane. -/
theorem one_le_norm_diracScatteringALimit (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) : 1 ≤ ‖diracScatteringALimit q z‖ := by
  have ha := (tendstoUniformlyOn_diracScatteringA hq hz).tendsto_at
    (show z ∈ {w : ℂ | z.im ≤ w.im} from by simp)
  apply ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp ha)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact one_le_norm_diracScatteringA (integrableOn_potential_Icc hq t) ht hz.le

end TauCeti
