/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Tail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.LocallyUniform

/-!
# The Dirac reflection limit

For a square-integrable potential on the positive half-line the limiting reflection ratio is
the absolutely convergent integral of the phased potential divided by the square of the
scattering function `a(s,z)`.
The finite reflection ratios converge uniformly when the imaginary part stays above a positive
constant. This yields a holomorphic reflection limit in the open upper half-plane. For a
potential vanishing after a time `t ≥ 0`, the reflection limit is the reflection ratio at time `t`
throughout the closed upper half-plane, and so it is continuous there.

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

/-- For a square-integrable potential and `Im z > 0`, the phased potential divided by `a(s,z)^2`
is integrable on every right tail `(t, ∞)` with `t ≥ 0`. -/
theorem integrableOn_mul_cexp_div_diracScatteringA_sq (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) (hz : 0 < z.im) : IntegrableOn (integrand(q, z)) (Ioi t) := by
  have hqI (s : ℝ) : IntegrableOn q (Icc 0 s) :=
    hq.integrableOn_Icc_of_Ici one_le_two
  have hac : ContinuousOn (fun s : ℝ ↦ diracScatteringA q s z) (Ioi t) := by
    intro s hs
    have hs0 : 0 < s := ht.trans_lt hs
    have hsT : s < s + 1 := lt_add_of_pos_right s zero_lt_one
    have hc := continuousOn_time_diracScatteringA
      (hqI (s + 1)) (hs0.le.trans hsT.le) z
    exact (hc s ⟨hs0.le, hsT.le⟩).continuousAt
      (mem_of_superset (Ioo_mem_nhds hs0 hsT) Ioo_subset_Icc_self) |>.continuousWithinAt
  have hphase : Continuous (fun s : ℝ ↦ phase(z, s)) := by fun_prop
  have hw : ContinuousOn (fun s : ℝ ↦ phase(z, s) / diracScatteringA q s z ^ 2) (Ioi t) :=
    hphase.continuousOn.div (hac.pow 2) fun s hs ↦ pow_ne_zero _
      (diracScatteringA_ne_zero_of_im_nonneg (hqI s)
        (ht.trans hs.le) hz.le)
  have hqt := hq.restrict_of_subset (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))
  have hdom := (memLp_exp_neg_mul_Ioi (show 0 < 2 * z.im by positivity) t 2
    two_ne_zero).integrable_mul hqt.norm
  refine hdom.mono' ?_ ?_
  · exact (hqt.aestronglyMeasurable.mul (hw.aestronglyMeasurable measurableSet_Ioi)).congr
      (Eventually.of_forall fun s ↦ by
        rw [Pi.mul_apply]
        exact (mul_div_assoc _ _ _).symm)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact norm_mul_cexp_div_diracScatteringA_sq_le (hqI s)
      (ht.trans hs.le) hz.le

/-- The integral of `q(s) exp(2isz) / a(s,z)^2` over the positive half-line. For square-integrable
potentials and `Im z > 0` this is the limit of the finite-time reflection ratio
(`tendsto_diracScatteringRho`). The Bochner integral has its default value zero when the
integrand is not integrable. -/
def diracScatteringRhoLimit (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in Ioi 0, integrand(q, z) s

/-- Integral formula for the infinite-time reflection ratio. -/
theorem diracScatteringRhoLimit_def (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringRhoLimit q z = ∫ s in Ioi 0, integrand(q, z) s := by
  rw [diracScatteringRhoLimit]

/-- The infinite-time reflection ratio vanishes for the zero potential. -/
@[simp]
theorem diracScatteringRhoLimit_zero_potential (z : ℂ) :
    diracScatteringRhoLimit 0 z = 0 := by
  simp [diracScatteringRhoLimit_def]

/-- The infinite-time reflection ratio depends only on the almost-everywhere class of the potential
on the positive half-line. -/
theorem diracScatteringRhoLimit_congr_ae {p : ℝ → ℂ} (he : q =ᵐ[volume.restrict (Ici 0)] p)
    (z : ℂ) : diracScatteringRhoLimit q z = diracScatteringRhoLimit p z := by
  rw [diracScatteringRhoLimit_def, diracScatteringRhoLimit_def]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have he' := (ae_restrict_iff' measurableSet_Ici).1 he
  filter_upwards [he'] with t ht ht0
  have hloc : ∀ᵐ s, s ∈ Ι 0 t → q s = p s := by
    filter_upwards [he'] with s hs hst
    exact hs (uIoc_of_le (le_of_lt ht0) ▸ hst).1.le
  rw [ht (le_of_lt ht0), diracScatteringA_congr_ae hloc z]

/-- If the potential vanishes almost everywhere after time `t ≥ 0`, then in the closed upper
half-plane the infinite-time reflection ratio is the reflection ratio at time `t`. -/
theorem diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im)
    (h0 : ∀ᵐ u ∂volume.restrict (Ioi t), q u = 0) :
    diracScatteringRhoLimit q z = diracScatteringRho q t z := by
  set f : ℝ → ℂ := fun u ↦ q u * exp (2 * I * (u * z)) / diracScatteringA q u z ^ 2 with hf
  have hzero : f =ᵐ[volume.restrict (Ioi t)] 0 := by
    filter_upwards [h0] with u hu
    simp [hf, hu]
  have hIoi : IntegrableOn f (Ioi t) := (integrable_zero _ _ _).congr hzero.symm
  have hIoc : IntervalIntegrable f volume 0 t :=
    intervalIntegrable_mul_cexp_div_diracScatteringA_sq hq ht hz
  rw [diracScatteringRhoLimit_def, ← intervalIntegral.integral_interval_add_Ioi' hIoc hIoi,
    integral_eq_zero_of_ae hzero, add_zero, diracScatteringRho_eq_integral hq ht hz]

/-- If `q` is integrable on `[0, t]` and vanishes almost everywhere after `t ≥ 0`, then the
infinite-time reflection ratio is continuous on the closed upper half-plane. -/
theorem continuousOn_diracScatteringRhoLimit_of_ae_eq_zero (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (h0 : ∀ᵐ u ∂volume.restrict (Ioi t), q u = 0) :
    ContinuousOn (diracScatteringRhoLimit q) {z | 0 ≤ z.im} :=
  (continuousOn_diracScatteringRho hq ht).congr fun _ hz ↦
    diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero hq ht hz h0

/-- At each point in the upper half-plane, the time truncations tend to the infinite reflection
ratio. -/
theorem tendsto_diracScatteringRho (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) :
    Tendsto (fun t ↦ diracScatteringRho q t z) atTop (𝓝 (diracScatteringRhoLimit q z)) := by
  rw [diracScatteringRhoLimit_def]
  refine (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_mul_cexp_div_diracScatteringA_sq hq le_rfl hz) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hqT : IntegrableOn q (Icc 0 T) :=
    hq.integrableOn_Icc_of_Ici one_le_two
  exact (diracScatteringRho_eq_integral hqT hT hz.le).symm

/-- For `t ≥ 0` and `Im z > 0`, the reflection truncation error is bounded by
`exp(-2 Im z t) / (2 √(Im z))` times the `L²` norm of the potential on `(t, ∞)`. -/
theorem norm_diracScatteringRhoLimit_sub_le (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (ht : 0 ≤ t) (hz : 0 < z.im) :
    ‖diracScatteringRhoLimit q z - diracScatteringRho q t z‖ ≤
      (Real.exp (-2 * z.im * t) / (2 * Real.sqrt z.im)) * lpNorm q 2 (volume.restrict (Ioi t)) := by
  apply le_of_tendsto ((tendsto_diracScatteringRho hq hz).sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop t] with T hT
  exact norm_sub_diracScatteringRho_le hq ht hT hz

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
  refine tendstoUniformlyOn_of_dist_le hdecay ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht z hz
  have hz' : 0 < z.im := hη.trans_le hz
  have hnorm := lpNorm_mono_measure hq
    (Measure.restrict_mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) le_rfl)
  have hrate : Real.exp (-2 * z.im * t) / (2 * Real.sqrt z.im) ≤
      Real.exp (-(2 * η) * t) / (2 * Real.sqrt η) := by
    gcongr
    linarith [show η ≤ z.im from hz]
  rw [dist_comm, dist_eq_norm_sub]
  exact (norm_diracScatteringRhoLimit_sub_le hq ht hz').trans
    (mul_le_mul hrate hnorm lpNorm_nonneg (by positivity))

/-- Time truncations of the reflection coefficient converge locally uniformly in the upper
half-plane. -/
theorem tendstoLocallyUniformlyOn_diracScatteringRho (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    TendstoLocallyUniformlyOn (fun t z ↦ diracScatteringRho q t z) (diracScatteringRhoLimit q)
      atTop {z | 0 < z.im} :=
  tendstoLocallyUniformlyOn_of_forall_tendstoUniformlyOn_le_im fun _ hη ↦
    tendstoUniformlyOn_diracScatteringRho hq hη

/-- The infinite-time reflection coefficient is holomorphic on the open upper half-plane. -/
theorem differentiableOn_diracScatteringRhoLimit (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    DifferentiableOn ℂ (diracScatteringRhoLimit q) {z | 0 < z.im} := by
  refine (tendstoLocallyUniformlyOn_diracScatteringRho hq).differentiableOn ?_
    (isOpen_lt continuous_const continuous_im)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hqt : IntegrableOn q (Icc 0 t) :=
    hq.integrableOn_Icc_of_Ici one_le_two
  simp only [diracScatteringRho_def]
  obtain ⟨U, -, hsub, hd⟩ :=
    exists_isOpen_differentiableOn_diracScatteringB_div_diracScatteringA hqt ht
  apply hd.mono
  intro z hz
  apply hsub
  exact mem_ofPred_eq.mpr (show 0 < z.im from hz).le

/-- The infinite-time reflection ratio has norm at most one on the upper half-plane. -/
theorem norm_diracScatteringRhoLimit_le_one (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) : ‖diracScatteringRhoLimit q z‖ ≤ 1 := by
  apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (tendsto_diracScatteringRho hq hz))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hqt : IntegrableOn q (Icc 0 t) :=
    hq.integrableOn_Icc_of_Ici one_le_two
  exact (norm_diracScatteringRho_lt_one hqt ht hz.le).le

end TauCeti
