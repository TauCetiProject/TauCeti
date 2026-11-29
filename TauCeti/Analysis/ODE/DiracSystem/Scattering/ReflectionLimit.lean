/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.ReflectionTail
import TauCeti.MeasureTheory.Integral.Exp.TailL2
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The Dirac reflection limit

For a square-integrable potential on the positive half-line the limiting reflection ratio is
the absolutely convergent integral of the phased potential divided by transmission squared.
The finite reflection ratios converge uniformly when the imaginary part stays above a positive
constant. This yields a holomorphic reflection limit in the open upper half-plane.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Interval Topology

namespace TauCeti

local notation "phase(" z ", " s ")" => exp (2 * I * ((s : ℂ) * z))
local notation "integrand(" q ", " z ")" =>
  (fun s : ℝ ↦ q s * phase(z, s) / diracScatteringA q s z ^ 2)

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

private theorem integrableOn_potential_Icc (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (t : ℝ) : IntegrableOn q (Icc 0 t) :=
  (hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)).integrable (by norm_num)

private theorem memLp_potential_Ioi (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) : MemLp q 2 (volume.restrict (Ioi t)) :=
  hq.mono_measure (Measure.restrict_mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))
    le_rfl)

/-- The reflection integrand is absolutely integrable on each right tail for an (`L²`) potential. -/
theorem integrableOn_diracReflectionIntegrand (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) (hz : 0 < z.im) : IntegrableOn (integrand(q, z)) (Ioi t) := by
  have hac : ContinuousOn (fun s : ℝ ↦ diracScatteringA q s z) (Ioi t) := by
    intro s hs
    have hs0 : 0 < s := ht.trans_lt hs
    have hsT : s < s + 1 := lt_add_of_pos_right s zero_lt_one
    have hc := continuousOn_time_diracScatteringA
      (integrableOn_potential_Icc hq (s + 1)) (hs0.le.trans hsT.le) z
    exact (hc s ⟨hs0.le, hsT.le⟩).continuousAt
      (mem_of_superset (Ioo_mem_nhds hs0 hsT) Ioo_subset_Icc_self) |>.continuousWithinAt
  have hphase : Continuous (fun s : ℝ ↦ phase(z, s)) := by fun_prop
  have hw : ContinuousOn (fun s : ℝ ↦ phase(z, s) / diracScatteringA q s z ^ 2) (Ioi t) :=
    hphase.continuousOn.div (hac.pow 2) fun s hs ↦ pow_ne_zero _
      (diracScatteringA_ne_zero_of_im_nonneg (integrableOn_potential_Icc hq s)
        (ht.trans hs.le) hz.le)
  have hqt := memLp_potential_Ioi hq ht
  have hdom := (memLp_exp_neg_mul_Ioi (show 0 < 2 * z.im by positivity) t 2).integrable_mul
    hqt.norm
  refine hdom.mono' ?_ ?_
  · exact (hqt.aestronglyMeasurable.mul (hw.aestronglyMeasurable measurableSet_Ioi)).congr
      (Eventually.of_forall fun s ↦ by
        rw [Pi.mul_apply]
        exact (mul_div_assoc _ _ _).symm)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact norm_mul_cexp_div_diracScatteringA_sq_le (integrableOn_potential_Icc hq s)
      (ht.trans hs.le) hz.le

/-- The reflection ratio at infinite time, as the integral of the phased potential divided by
transmission squared. -/
def diracScatteringRhoLimit (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in Ioi 0, integrand(q, z) s

/-- Integral formula for the infinite-time reflection ratio. -/
theorem diracScatteringRhoLimit_def (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringRhoLimit q z = ∫ s in Ioi 0, integrand(q, z) s := by
  rw [diracScatteringRhoLimit]

/-- The truncation error of the infinite-time reflection ratio has the same tail bound as the
difference between finite cutoffs. -/
theorem norm_diracScatteringRhoLimit_sub_le (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) (hz : 0 < z.im) :
    ‖diracScatteringRhoLimit q z - diracScatteringRho q t z‖ ≤
      (Real.exp (-2 * z.im * t) / (2 * Real.sqrt z.im)) * lpNorm q 2 (volume.restrict (Ioi t)) := by
  have hi := integrableOn_diracReflectionIntegrand hq le_rfl hz
  have htail := integrableOn_diracReflectionIntegrand hq ht hz
  have hsplit : ∫ s in Ioi 0, integrand(q, z) s =
      (∫ s in Ioc 0 t, integrand(q, z) s) + ∫ s in Ioi t, integrand(q, z) s := by
    rw [← Ioc_union_Ioi_eq_Ioi ht]
    exact setIntegral_union (disjoint_left.mpr fun s hs hst ↦ (not_lt_of_ge hs.2 hst))
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) htail
  rw [diracScatteringRhoLimit_def, diracScatteringRho_eq_integral
    (integrableOn_potential_Icc hq t) ht hz.le, intervalIntegral.integral_of_le ht, hsplit,
    add_sub_cancel_left]
  have hb := norm_setIntegral_le_exp_div_sqrt_mul_lpNorm_Ioi
    (rate := 2 * z.im) (by positivity) (S := Ioi t) subset_rfl (memLp_potential_Ioi hq ht)
    (g := integrand(q, z)) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      exact norm_mul_cexp_div_diracScatteringA_sq_le (integrableOn_potential_Icc hq s)
        (ht.trans hs.le) hz.le)
  have hsqrt : Real.sqrt (2 * (2 * z.im)) = 2 * Real.sqrt z.im := by
    rw [← mul_assoc, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ) * 2)]
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  simpa only [hsqrt, neg_mul] using hb

/-- The finite-time reflection ratio converges uniformly above every positive height. -/
theorem tendstoUniformlyOn_diracScatteringRho (hq : MemLp q 2 (volume.restrict (Ici 0)))
    {η : ℝ} (hη : 0 < η) :
    TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z) (diracScatteringRhoLimit q)
      atTop {z | η ≤ z.im} := by
  have hdecay : Tendsto (fun t : ℝ ↦
      Real.exp (-(2 * η) * t) / (2 * Real.sqrt η) * lpNorm q 2 (volume.restrict (Ici 0)))
      atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < 2 * η by positivity))
    simpa only [Function.comp_def, id_eq, neg_mul, zero_div, zero_mul] using
      (h.div_const (2 * Real.sqrt η)).mul_const (lpNorm q 2 (volume.restrict (Ici 0)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), hdecay.eventually_lt_const hε] with t ht hεt z hz
  have hz' : 0 < z.im := hη.trans_le hz
  have hnorm := lpNorm_mono_measure hq
    (Measure.restrict_mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) le_rfl)
  have hrate : Real.exp (-2 * z.im * t) / (2 * Real.sqrt z.im) ≤
      Real.exp (-(2 * η) * t) / (2 * Real.sqrt η) := by
    have harg : -2 * z.im * t ≤ -(2 * η) * t := by
      apply mul_le_mul_of_nonneg_right _ ht
      linarith [show η ≤ z.im from hz]
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) (by positivity)).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) (by norm_num)))
  rw [dist_eq_norm_sub]
  exact (norm_diracScatteringRhoLimit_sub_le hq ht hz').trans_lt <|
    (mul_le_mul hrate hnorm (lpNorm_nonneg ..) (by positivity)).trans_lt hεt

/-- Time truncations of the reflection coefficient converge locally uniformly in the upper
half-plane. -/
theorem tendstoLocallyUniformlyOn_diracScatteringRho (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    TendstoLocallyUniformlyOn (fun t z ↦ diracScatteringRho q t z) (diracScatteringRhoLimit q)
      atTop {z | 0 < z.im} := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  let η := z.im / 2
  have hη : 0 < η := half_pos (show 0 < z.im from hz)
  have hηz : η < z.im := half_lt_self (show 0 < z.im from hz)
  refine ⟨{w | η ≤ w.im}, mem_nhdsWithin_of_mem_nhds ?_,
    tendstoUniformlyOn_diracScatteringRho hq hη⟩
  exact mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hηz)
    (fun _ hw ↦ le_of_lt hw)

/-- The infinite-time reflection coefficient is holomorphic on the open upper half-plane. -/
theorem differentiableOn_diracScatteringRhoLimit (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    DifferentiableOn ℂ (diracScatteringRhoLimit q) {z | 0 < z.im} := by
  refine (tendstoLocallyUniformlyOn_diracScatteringRho hq).differentiableOn ?_
    (isOpen_lt continuous_const continuous_im)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hqt := integrableOn_potential_Icc hq t
  have hqu : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hqt
  rw [show (fun z ↦ diracScatteringRho q t z) =
      fun z ↦ diracScatteringB q t z / diracScatteringA q t z from
    funext (diracScatteringRho_def q t)]
  exact (differentiable_diracScatteringB hqu).differentiableOn.div
    (differentiable_diracScatteringA hqu).differentiableOn
    (fun _ hz ↦ diracScatteringA_ne_zero_of_im_nonneg hqt ht hz.le)

/-- At each point in the upper half-plane, the time truncations tend to the infinite reflection
ratio. -/
theorem tendsto_diracScatteringRho (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) :
    Tendsto (fun t ↦ diracScatteringRho q t z) atTop (𝓝 (diracScatteringRhoLimit q z)) :=
  (tendstoUniformlyOn_diracScatteringRho hq hz).tendsto_at (by simp)

/-- The infinite-time reflection ratio has norm at most one on the upper half-plane. -/
theorem norm_diracScatteringRhoLimit_le_one (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) : ‖diracScatteringRhoLimit q z‖ ≤ 1 := by
  apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (tendsto_diracScatteringRho hq hz))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hqt := integrableOn_potential_Icc hq t
  have hA := zero_lt_one.trans_le (one_le_norm_diracScatteringA hqt ht hz.le)
  rw [Function.comp_apply, diracScatteringRho_def, norm_div]
  exact (div_le_one hA).2 (norm_diracScatteringB_lt_norm_diracScatteringA hqt ht hz.le).le

end TauCeti
