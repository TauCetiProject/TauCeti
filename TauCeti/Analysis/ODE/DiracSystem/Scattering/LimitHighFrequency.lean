/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Analysis.ODE.DiracSystem.Scattering.HighFrequency
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# High-frequency asymptotics of the infinite transmission coefficient

For a square-integrable half-line potential, the principal logarithm of transmission at
`iy`, multiplied by `y`, tends to half the potential energy as `y → +∞`. Its real
part determines the total mass in the Poisson representation of the logarithmic modulus.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
* S. A. Denisov, *Continuous analogs of polynomials orthogonal on the unit circle and Krein
  systems*, Int. Math. Res. Surv. IMRS (2006), Art. ID 54517, eq. (199) and §13.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology Interval

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

private theorem tendsto_rescaled_riccatiPrimitive (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * ∫ s in Ioi 0, q s * diracScatteringRiccati q s (y * I))
      atTop (𝓝 (Complex.ofReal ((1 / 2) * lpNorm q 2 (volume.restrict (Ici 0)) ^ 2))) := by
  let F (t y : ℝ) := (y : ℂ) * ∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s (y * I)
  let f (y : ℝ) := (y : ℂ) * ∫ s in Ioi 0, q s * diracScatteringRiccati q s (y * I)
  let M (t : ℝ) := Complex.ofReal ((1 / 2) * ∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2)
  have htail₀ := tendsto_lpNorm_restrict_Ioi_atTop (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    hq.aestronglyMeasurable
  have htail : Tendsto (fun t : ℝ ↦ lpNorm q 2 (volume.restrict (Ioi t))) atTop (𝓝 0) := by
    apply htail₀.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))]
  have hb := htail.mul_const (lpNorm q 2 (volume.restrict (Ici 0)))
  rw [zero_mul] at hb
  have hu : TendstoUniformlyOn F f atTop (Ioi 0) := by
    refine tendstoUniformlyOn_of_dist_le hb ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht y hy
    have hy' : 0 < y := hy
    rw [dist_comm, dist_eq_norm_sub]
    simpa only [f, F, mul_I_im, ofReal_re] using
      norm_ofReal_im_mul_setIntegral_Ioi_sub_intervalIntegral_mul_diracScatteringRiccati_le hq ht
        (z := y * I) (by simpa using hy')
  have hl : ∀ᶠ t in atTop, Tendsto (F t) atTop (𝓝 (M t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact tendsto_ofReal_mul_intervalIntegral_mul_diracScatteringRiccati_mul_I
      (hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) ht
  have hq' := hq.mono_measure
    (Measure.restrict_mono (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0) le_rfl)
  have hm := intervalIntegral_tendsto_integral_Ioi 0
    (hq'.integrable_norm_pow (p := 2) (by norm_num)) tendsto_id
  rw [← integral_Ici_eq_integral_Ioi,
    ← lpNorm_natCast_pow_eq_integral_norm_pow hq.aestronglyMeasurable (n := 2) (by norm_num)] at hm
  have hmass := continuous_ofReal.continuousAt.tendsto.comp (hm.const_mul (1 / 2 : ℝ))
  exact (hu.tendstoUniformlyOnFilter.mono_right
    (le_principal_iff.mpr (eventually_gt_atTop (0 : ℝ)))).tendsto_of_eventually_tendsto hl hmass

/-- For a complex potential square-integrable on `[0, ∞)`, `y` times the principal logarithm of
the infinite-time transmission at `iy` tends to half its squared half-line `L²` norm. -/
theorem tendsto_ofReal_mul_log_diracScatteringALimit_mul_I
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.log (diracScatteringALimit q (y * I)))
      atTop (𝓝 (Complex.ofReal ((1 / 2) * lpNorm q 2 (volume.restrict (Ici 0)) ^ 2))) := by
  let m := lpNorm q 2 (volume.restrict (Ici 0))
  have hzero : Tendsto (fun y : ℝ ↦ m * (m / y)) atTop (𝓝 0) := by
    have h : Tendsto (fun y : ℝ ↦ m / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero] using h.const_mul m
  apply (tendsto_rescaled_riccatiPrimitive hq).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hzero.eventually_lt_const Real.pi_pos]
    with y hy hsmall
  have hsub : volume.restrict (Ioi (0 : ℝ)) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Ioi_subset_Ici_self le_rfl
  have hb := norm_integral_mul_diracScatteringRiccati_le (z := (y : ℂ) * I) hq
    (by simpa using hy) hsub
  rw [mul_I_im, ofReal_re] at hb
  let P := ∫ s in Ioi 0, q s * diracScatteringRiccati q s (y * I)
  have hP := hb.trans (mul_le_mul_of_nonneg_right (lpNorm_mono_measure hq hsub)
    (div_nonneg lpNorm_nonneg hy.le))
  have him : |P.im| < Real.pi := (abs_im_le_norm P).trans_lt (hP.trans_lt hsmall)
  rw [diracScatteringALimit_def, Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]

/-- The scaled real logarithmic transmission modulus tends to half the squared
half-line `L²` norm along the positive imaginary axis. -/
theorem tendsto_mul_log_norm_diracScatteringALimit_mul_I
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Tendsto (fun y : ℝ ↦ y * Real.log ‖diracScatteringALimit q (y * I)‖)
      atTop (𝓝 ((1 / 2) * lpNorm q 2 (volume.restrict (Ici 0)) ^ 2)) := by
  simpa only [Function.comp_def, re_ofReal_mul, Complex.log_re, ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_ofReal_mul_log_diracScatteringALimit_mul_I hq)

end TauCeti
