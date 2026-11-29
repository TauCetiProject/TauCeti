/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Bound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Uniform convergence of Dirac scattering truncations

For a potential integrable on the positive half-line, the transmission and reflection
coefficients of the truncations converge uniformly in the closed upper half-plane.
The norm error is bounded by the difference between the exponential of the full potential
mass and the exponential of the mass up to the truncation time.
-/

public section

open MeasureTheory Filter Set
open scoped Interval Topology

namespace TauCeti

private theorem tendsto_exp_potentialMass {q : ℝ → ℂ} (hq : IntegrableOn q (Ici 0)) :
    Tendsto (fun t : ℝ ↦ Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖)) atTop
      (𝓝 (Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖))) := by
  have hqn : IntegrableOn (fun r ↦ ‖q r‖) (Ici 0) := hq.norm
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (intervalIntegral_tendsto_integral_Ioi 0 (hqn.mono_set Ioi_subset_Ici_self) tendsto_id)

private theorem exp_potentialMass_le {q : ℝ → ℂ} (hq : IntegrableOn q (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) ≤ Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖) := by
  apply Real.exp_le_exp.mpr
  have hqn : IntegrableOn (fun r ↦ ‖q r‖) (Ici 0) := hq.norm
  rw [intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set (hqn.mono_set Ioi_subset_Ici_self)
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ hr ↦ hr.1)

private theorem uniformCauchySeqOn_diracScattering {q : ℝ → ℂ}
    (hq : IntegrableOn q (Ici 0)) :
    UniformCauchySeqOn (fun (t : ℝ) (z : ℂ) ↦ (diracScatteringA q t z, diracScatteringB q t z))
      atTop {z : ℂ | 0 ≤ z.im} := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
  let C := Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖)
  have hlim := (tendsto_exp_potentialMass hq).const_sub C
  have he := hlim.eventually (eventually_lt_nhds (show C - C < ε by simpa only [sub_self]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hordered (s t : ℝ) (hs : max N 0 ≤ s) (hst : s ≤ t) (z : ℂ) (hz : 0 ≤ z.im) :
      dist (diracScatteringA q t z, diracScatteringB q t z)
        (diracScatteringA q s z, diracScatteringB q s z) < ε := by
    have hs₀ : 0 ≤ s := (le_max_right N 0).trans hs
    have hstq := norm_diracScatteringA_sub_add_norm_diracScatteringB_sub_le
      (hq.mono_set Icc_subset_Ici_self) hs₀ hst hz
    rw [Prod.dist_eq]
    simp only [dist_eq_norm]
    refine ((max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans hstq).trans_lt ?_
    exact (sub_le_sub_right (exp_potentialMass_le hq (hs₀.trans hst)) _).trans_lt
      (hN s ((le_max_left N 0).trans hs))
  refine ⟨max N 0, fun m hm n hn z hz ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · exact hordered n m hn hnm z hz
  · rw [dist_comm]
    exact hordered m n hm hmn z hz

/-- For a potential integrable on the positive half-line, the finite-time scattering coefficients
converge uniformly on the closed upper half-plane. At every nonnegative time the sum of the
two norm errors is bounded by the difference of the exponentials of the full and truncated
potential masses. -/
theorem exists_tendstoUniformlyOn_diracScattering {q : ℝ → ℂ}
    (hq : IntegrableOn q (Ici 0)) :
    ∃ F : ℂ → ℂ × ℂ,
      TendstoUniformlyOn (fun (t : ℝ) (z : ℂ) ↦ (diracScatteringA q t z, diracScatteringB q t z))
        F atTop {z : ℂ | 0 ≤ z.im} ∧
      ∀ (t : ℝ) (z : ℂ), 0 ≤ t → 0 ≤ z.im →
        ‖diracScatteringA q t z - (F z).1‖ + ‖diracScatteringB q t z - (F z).2‖ ≤
          Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖) - Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) := by
  have hc := uniformCauchySeqOn_diracScattering hq
  have hpoint (z : ℂ) (hz : 0 ≤ z.im) :
      ∃ f : ℂ × ℂ,
        Tendsto (fun t : ℝ ↦ (diracScatteringA q t z, diracScatteringB q t z)) atTop (𝓝 f) :=
    cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map (x := z) hz)
  classical
  let F (z : ℂ) : ℂ × ℂ := if hz : 0 ≤ z.im then (hpoint z hz).choose else (0, 0)
  have hF (z : ℂ) (hz : z ∈ {w : ℂ | 0 ≤ w.im}) :
      Tendsto (fun t : ℝ ↦ (diracScatteringA q t z, diracScatteringB q t z)) atTop (𝓝 (F z)) := by
    have hz' : 0 ≤ z.im := hz
    simpa only [F, dite_eq_left hz'] using (hpoint z hz').choose_spec
  refine ⟨F, hc.tendstoUniformlyOn_of_tendsto hF, fun t z ht hz ↦ ?_⟩
  have hp := hF z hz
  have ha := (hp.fst_nhds.sub (tendsto_const_nhds (x := diracScatteringA q t z))).norm
  have hb := (hp.snd_nhds.sub (tendsto_const_nhds (x := diracScatteringB q t z))).norm
  simp only [norm_sub_rev (diracScatteringA q t z), norm_sub_rev (diracScatteringB q t z)]
  apply le_of_tendsto_of_tendsto (ha.add hb) ((tendsto_exp_potentialMass hq).sub_const _)
  filter_upwards [eventually_ge_atTop t] with T hT
  exact norm_diracScatteringA_sub_add_norm_diracScatteringB_sub_le
    (hq.mono_set Icc_subset_Ici_self) ht hT hz

end TauCeti
