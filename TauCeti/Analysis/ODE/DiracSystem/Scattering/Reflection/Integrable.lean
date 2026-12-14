/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Limit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.ODE.DiracSystem.Scattering.UniformLimit
import TauCeti.Analysis.Normed.Field.Basic

/-!
# Uniform Dirac reflection limits for integrable potentials

For a potential integrable on the positive half-line, the integral formula
`diracScatteringRhoLimit q` is the limit of the finite reflection ratios on the closed upper
half-plane, including the real axis. The convergence is uniform there, the limit is continuous,
and it vanishes at closed-half-plane infinity. Uniform convergence retains the explicit tail
bound for the scattering coefficients.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

private theorem integrableOn_mul_cexp_div_diracScatteringA_sq_of_integrable
    (hq : IntegrableOn q (Ici 0)) (hz : 0 ≤ z.im) :
    IntegrableOn (fun s : ℝ ↦ q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2)
      (Ioi 0) := by
  have hqI (s : ℝ) : IntegrableOn q (Icc 0 s) := hq.mono_set Icc_subset_Ici_self
  have hac : ContinuousOn (fun s : ℝ ↦ diracScatteringA q s z) (Ioi 0) := by
    intro s hs
    have hsT : s < s + 1 := lt_add_one s
    exact (continuousOn_time_diracScatteringA (hqI (s + 1)) (hs.le.trans hsT.le) z s
      ⟨hs.le, hsT.le⟩).continuousAt (mem_of_superset (Ioo_mem_nhds hs hsT)
        Ioo_subset_Icc_self) |>.continuousWithinAt
  have hw : ContinuousOn (fun s : ℝ ↦ exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2)
      (Ioi 0) :=
    (by fun_prop : Continuous fun s : ℝ ↦ exp (2 * I * (s * z))).continuousOn.div (hac.pow 2)
      fun s hs ↦ pow_ne_zero _ (diracScatteringA_ne_zero_of_im_nonneg (hqI s) (le_of_lt hs) hz)
  have hq' : IntegrableOn q (Ioi 0) := hq.mono_set Ioi_subset_Ici_self
  refine hq'.norm.mono' ?_ ?_
  · exact (hq'.aestronglyMeasurable.mul (hw.aestronglyMeasurable measurableSet_Ioi)).congr
      (Eventually.of_forall fun s ↦ by
        rw [Pi.mul_apply]
        exact (mul_div_assoc _ _ _).symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    refine (norm_mul_cexp_div_diracScatteringA_sq_le (hqI s) (le_of_lt hs) hz).trans ?_
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hs)

/-- For a potential integrable on the positive half-line, the finite reflection ratios converge
to the integral formula `diracScatteringRhoLimit q z` at every point of the closed upper
half-plane. -/
theorem tendsto_diracScatteringRho_of_integrable (hq : IntegrableOn q (Ici 0)) (hz : 0 ≤ z.im) :
    Tendsto (fun t ↦ diracScatteringRho q t z) atTop (𝓝 (diracScatteringRhoLimit q z)) := by
  rw [diracScatteringRhoLimit_def]
  refine (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_mul_cexp_div_diracScatteringA_sq_of_integrable hq hz) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (diracScatteringRho_eq_integral (hq.mono_set Icc_subset_Ici_self) hT hz).symm

private theorem tendsto_zero_of_tendstoUniformlyOn_diracScatteringRho {R : ℂ → ℂ}
    (hq : IntegrableOn q (Ici 0))
    (hR : TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z) R atTop {z | 0 ≤ z.im}) :
    Tendsto R (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 0) := by
  apply (hR.tendstoUniformlyOnFilter.mono_right inf_le_right).tendsto_of_eventually_tendsto
    (L := fun _ ↦ 0) ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hqt : IntegrableOn q (Icc 0 t) := hq.mono_set Icc_subset_Ici_self
  have hB := (tendsto_diracScatteringA_diracScatteringB_cocompact hqt ht).snd_nhds
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hB.norm)
  have hzmem : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}, 0 ≤ z.im :=
    mem_inf_of_right (by simp)
  filter_upwards [hzmem] with z hz
  rw [diracScatteringRho_def, norm_div]
  exact div_le_self (norm_nonneg _) (one_le_norm_diracScatteringA hqt ht hz)

private theorem exists_tendstoUniformlyOn_diracScatteringRho_of_integrable
    (hq : IntegrableOn q (Ici 0)) :
    ∃ R : ℂ → ℂ, ContinuousOn R {z | 0 ≤ z.im} ∧
      TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z) R atTop {z | 0 ≤ z.im} ∧
      Tendsto R (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 0) ∧
      ∀ t : ℝ, ∀ z : ℂ, 0 ≤ t → 0 ≤ z.im →
        ‖R z - diracScatteringRho q t z‖ ≤
          Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖) - Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) := by
  obtain ⟨F, hF, herror⟩ := exists_tendstoUniformlyOn_diracScattering hq
  let R (z : ℂ) := (F z).2 / (F z).1
  have hA (z : ℂ) (hz : 0 ≤ z.im) : 1 ≤ ‖(F z).1‖ := by
    apply ge_of_tendsto (hF.tendsto_at hz |>.fst_nhds.norm)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact one_le_norm_diracScatteringA (hq.mono_set Icc_subset_Ici_self) ht hz
  have hcompare (t : ℝ) (z : ℂ) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
      ‖R z - diracScatteringRho q t z‖ ≤
        ‖(F z).2 - diracScatteringB q t z‖ + ‖(F z).1 - diracScatteringA q t z‖ := by
    have hqt : IntegrableOn q (Icc 0 t) := hq.mono_set Icc_subset_Ici_self
    rw [diracScatteringRho_def]
    exact norm_div_sub_div_le_of_one_le_norm (hA z hz)
      (norm_diracScatteringB_lt_norm_diracScatteringA hqt ht hz).le
  have hR : TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z) R atTop {z | 0 ≤ z.im} := by
    have h := Metric.tendstoUniformlyOn_iff.mp hF
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ), h (ε / 2) (half_pos hε)] with t ht hclose z hz
    have hdist := hclose z hz
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm_sub, dist_eq_norm_sub] at hdist
    rw [dist_eq_norm_sub]
    exact (hcompare t z ht hz).trans_lt (by linarith [hdist.1, hdist.2])
  refine ⟨R, hR.continuousOn (Eventually.frequently ?_), hR,
    tendsto_zero_of_tendstoUniformlyOn_diracScatteringRho hq hR, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact continuousOn_diracScatteringRho (hq.mono_set Icc_subset_Ici_self) ht
  · intro t z ht hz
    refine (hcompare t z ht hz).trans ?_
    simpa only [← norm_sub_rev (diracScatteringA q t z),
      ← norm_sub_rev (diracScatteringB q t z), add_comm] using herror t z ht hz

/-- The finite reflection ratios for a potential integrable on the positive half-line converge
uniformly to `diracScatteringRhoLimit q` on the closed upper half-plane. -/
theorem tendstoUniformlyOn_diracScatteringRho_of_integrable (hq : IntegrableOn q (Ici 0)) :
    TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z) (diracScatteringRhoLimit q) atTop
      {z | 0 ≤ z.im} := by
  obtain ⟨R, -, hR, -, -⟩ := exists_tendstoUniformlyOn_diracScatteringRho_of_integrable hq
  exact hR.congr_right fun z hz ↦
    tendsto_nhds_unique (hR.tendsto_at hz) (tendsto_diracScatteringRho_of_integrable hq hz)

/-- For a potential integrable on the positive half-line, the reflection limit is continuous on
the closed upper half-plane. -/
theorem continuousOn_diracScatteringRhoLimit_of_integrable (hq : IntegrableOn q (Ici 0)) :
    ContinuousOn (diracScatteringRhoLimit q) {z | 0 ≤ z.im} := by
  obtain ⟨R, hc, hR, -, -⟩ := exists_tendstoUniformlyOn_diracScatteringRho_of_integrable hq
  exact hc.congr fun z hz ↦
    tendsto_nhds_unique (tendsto_diracScatteringRho_of_integrable hq hz) (hR.tendsto_at hz)

/-- For a potential integrable on the positive half-line, the reflection limit vanishes at
infinity in the closed upper half-plane. -/
theorem tendsto_diracScatteringRhoLimit_cocompact_of_integrable (hq : IntegrableOn q (Ici 0)) :
    Tendsto (diracScatteringRhoLimit q) (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 0) :=
  tendsto_zero_of_tendstoUniformlyOn_diracScatteringRho hq
    (tendstoUniformlyOn_diracScatteringRho_of_integrable hq)

/-- For a potential integrable on the positive half-line, the error in approximating the
reflection limit by the finite reflection ratio is bounded by the difference of the exponential
potential masses. -/
theorem norm_diracScatteringRhoLimit_sub_le_of_integrable
    (hq : IntegrableOn q (Ici 0)) {t : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracScatteringRhoLimit q z - diracScatteringRho q t z‖ ≤
      Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖) - Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) := by
  obtain ⟨R, -, hR, -, herr⟩ := exists_tendstoUniformlyOn_diracScatteringRho_of_integrable hq
  rw [← tendsto_nhds_unique (hR.tendsto_at hz) (tendsto_diracScatteringRho_of_integrable hq hz)]
  exact herr t z ht hz

end TauCeti
