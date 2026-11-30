/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
import TauCeti.Analysis.ODE.DiracSystem.Scattering.HighFrequency
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# High-frequency asymptotics of the infinite transmission coefficient

Cauchy–Schwarz and the global Riccati envelope control the omitted primitive after scaling by the
imaginary frequency. The finite-time high-frequency formula therefore passes to the full half-line.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology Interval

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

local notation "mass(" q ")" => lpNorm q 2 (volume.restrict (Ici 0))
local notation "product(" q ", " z ")" => (fun s : ℝ ↦ q s * diracScatteringRiccati q s z)

private theorem norm_integral_mul_le_lpNorm_mul_lpNorm
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ s, f s * g s ∂μ‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ :=
  (norm_integral_le_of_norm_le (hf.norm.integrable_mul hg.norm)
    (Eventually.of_forall fun s ↦ (norm_mul (f s) (g s)).le)).trans
    (hf.integral_norm_mul_norm_le_lpNorm_mul_lpNorm hg)

/-- A tail of the Riccati primitive is bounded by the product of the tail and full potential
norms divided by the imaginary part of the spectral parameter. -/
theorem norm_setIntegral_Ioi_mul_diracScatteringRiccati_le
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (ht : 0 ≤ t) (hz : 0 < z.im) :
    ‖∫ s in Ioi t, product(q, z) s‖ ≤
      lpNorm q 2 (volume.restrict (Ioi t)) * (mass(q) / z.im) := by
  have hq' := hq.mono_measure (Measure.restrict_mono
    (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) le_rfl)
  have hr := memLp_diracScatteringRiccati hq hz
  have hnorm := lpNorm_diracScatteringRiccati_le hq hz
  have hsub := Measure.restrict_mono
    (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) (le_rfl : volume ≤ volume)
  exact (norm_integral_mul_le_lpNorm_mul_lpNorm hq' (hr.mono_measure hsub)).trans
    (mul_le_mul_of_nonneg_left ((lpNorm_mono_measure hr hsub).trans hnorm) lpNorm_nonneg)

private theorem norm_intervalIntegral_mul_riccati_le (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) (hz : 0 < z.im) :
    ‖∫ s in (0 : ℝ)..t, product(q, z) s‖ ≤ mass(q) ^ 2 / z.im := by
  have hr := memLp_diracScatteringRiccati hq hz
  have hnorm := lpNorm_diracScatteringRiccati_le hq hz
  have hsub := Measure.restrict_mono (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0)
    (le_rfl : volume ≤ volume)
  have hqsub := hsub.trans (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  rw [intervalIntegral.integral_of_le ht]
  refine (norm_integral_mul_le_lpNorm_mul_lpNorm (hq.mono_measure hqsub)
    (hr.mono_measure hqsub)).trans ?_
  exact (mul_le_mul (lpNorm_mono_measure hq hqsub) ((lpNorm_mono_measure hr hqsub).trans hnorm)
    lpNorm_nonneg lpNorm_nonneg).trans_eq (by rw [pow_two, mul_div_assoc])

private theorem tendsto_rescaled_exp_error {P : ℝ → ℂ} {C : ℝ}
    (hP : ∀ᶠ y in atTop, ‖P y‖ ≤ C / y) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * (exp (P y) - 1 - P y)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun y : ℝ ↦ C ^ 2 / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop C, hP] with y hy hyC hPy
  have h₁ : ‖P y‖ ≤ 1 := hPy.trans ((div_le_one hy).2 hyC)
  rw [norm_mul, norm_real, Real.norm_of_nonneg hy.le]
  calc
    _ ≤ y * ‖P y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le h₁) hy.le
    _ ≤ y * (C / y) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPy 2) hy.le
    _ = _ := by field_simp

private theorem tendsto_rescaled_finite_riccatiPrimitive
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (ht : 0 ≤ t) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * ∫ s in (0 : ℝ)..t, product(q, y * I) s)
      atTop (𝓝 (Complex.ofReal ((1 / 2) * ∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2))) := by
  have hq' := hq.mono_measure (Measure.restrict_mono
    (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0) le_rfl)
  let P (y : ℝ) := ∫ s in (0 : ℝ)..t, product(q, y * I) s
  have hP : ∀ᶠ y in atTop, ‖P y‖ ≤ mass(q) ^ 2 / y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simpa using norm_intervalIntegral_mul_riccati_le (z := y * I) hq ht (by simpa using hy)
  have hfinite := tendsto_ofReal_mul_diracScatteringA_sub_one_mul_I hq' ht
  have h := hfinite.sub (tendsto_rescaled_exp_error hP)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hqint := hq'.integrable (by norm_num)
  rw [diracScatteringA_eq_exp_integral_mul_riccati (z := y * I) hqint ht (by simpa using hy.le)]
  dsimp only [P]
  ring

private theorem tendsto_lpNorm_potential_Ioi_zero (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Tendsto (fun t : ℝ ↦ lpNorm q 2 (volume.restrict (Ioi t))) atTop (𝓝 0) := by
  have htail : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, ‖q s‖ ^ 2) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp htail
  rw [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hq' := hq.mono_measure (Measure.restrict_mono
    (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) le_rfl)
  exact (lpNorm_two_eq_sqrt_integral_norm_sq hq'.aestronglyMeasurable).symm

private theorem norm_rescaled_primitive_sub_le (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) * (∫ s in Ioi 0, product(q, y * I) s) -
      (y : ℂ) * ∫ s in (0 : ℝ)..t, product(q, y * I) s‖ ≤
        lpNorm q 2 (volume.restrict (Ioi t)) * mass(q) := by
  have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
  have hi := integrableOn_mul_diracScatteringRiccati hq hz
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht))
  rw [← mul_sub, ← hsplit, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hy.le]
  have hb := norm_setIntegral_Ioi_mul_diracScatteringRiccati_le hq ht hz
  simp only [mul_I_im, ofReal_re] at hb
  exact (mul_le_mul_of_nonneg_left hb hy.le).trans_eq (by field_simp)

private theorem tendsto_rescaled_riccatiPrimitive (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * ∫ s in Ioi 0, product(q, y * I) s)
      atTop (𝓝 (Complex.ofReal ((1 / 2) * mass(q) ^ 2))) := by
  have hq' := hq.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  have hm := intervalIntegral_tendsto_integral_Ioi 0
    (hq'.integrable_norm_pow (p := 2) (by norm_num)) tendsto_id
  rw [← integral_Ici_eq_integral_Ioi,
    ← lpNorm_natCast_pow_eq_integral_norm_pow hq.aestronglyMeasurable (n := 2) (by norm_num)] at hm
  have hmass := continuous_ofReal.continuousAt.tendsto.comp (hm.const_mul (1 / 2 : ℝ))
  have htail := (tendsto_lpNorm_potential_Ioi_zero hq).mul_const mass(q)
  rw [zero_mul] at htail
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  have hclose := (Metric.tendsto_nhds.mp hmass) (ε / 3) hε'
  obtain ⟨T, hT, htailT, hmassT⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((htail.eventually_lt_const hε').and hclose)).exists
  have hfinite := (Metric.tendsto_nhds.mp (tendsto_rescaled_finite_riccatiPrimitive hq hT))
    (ε / 3) hε'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hfinite] with y hy hfin
  let P := (y : ℂ) * ∫ s in (0 : ℝ)..T, product(q, y * I) s
  let M := Complex.ofReal ((1 / 2) * ∫ s in (0 : ℝ)..T, ‖q s‖ ^ 2)
  refine (dist_triangle _ P _).trans_lt ?_
  have hdiff : dist ((y : ℂ) * ∫ s in Ioi 0, product(q, y * I) s) P < ε / 3 := by
    rw [dist_eq_norm_sub]
    exact (norm_rescaled_primitive_sub_le hq hT hy).trans_lt htailT
  have hmid := dist_triangle P M (Complex.ofReal ((1 / 2) * mass(q) ^ 2))
  dsimp only [P, M] at hdiff hmid ⊢
  dsimp only [Function.comp_apply, id_eq] at hmassT
  linarith

/-- At high imaginary frequency the scaled logarithm of transmission converges to half
the full squared `L²` norm of the potential. -/
theorem tendsto_ofReal_mul_log_diracScatteringALimit_mul_I
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.log (diracScatteringALimit q (y * I)))
      atTop (𝓝 (Complex.ofReal ((1 / 2) * mass(q) ^ 2))) := by
  have hzero : Tendsto (fun y : ℝ ↦ mass(q) * (mass(q) / y)) atTop (𝓝 0) := by
    have h : Tendsto (fun y : ℝ ↦ mass(q) / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero] using h.const_mul mass(q)
  apply (tendsto_rescaled_riccatiPrimitive hq).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hzero.eventually_lt_const Real.pi_pos]
    with y hy hsmall
  have hb := norm_setIntegral_Ioi_mul_diracScatteringRiccati_le (z := (y : ℂ) * I) hq
    le_rfl (by simpa using hy)
  rw [mul_I_im, ofReal_re] at hb
  let P := ∫ s in Ioi 0, product(q, y * I) s
  have hnorm := lpNorm_mono_measure hq
    (Measure.restrict_mono (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0) le_rfl)
  have hP := hb.trans (mul_le_mul_of_nonneg_right hnorm (div_nonneg lpNorm_nonneg hy.le))
  have him : |P.im| < Real.pi := (abs_im_le_norm P).trans_lt (hP.trans_lt hsmall)
  rw [diracScatteringALimit_def, Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]

end TauCeti
