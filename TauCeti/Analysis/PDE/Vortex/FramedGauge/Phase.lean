/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.FramedGauge.Chart
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Topology.Circle.Degree

/-!
# Sobolev phases of Sobolev framed gauges

For a real order `s > 1`, the Sobolev framed gauge group `G_s` of plane vortices
(`TauCeti.Vortex.SobolevTopologicalGaugeGroup`) consists of the continuous circle-valued maps `u`
on the plane with `u - 1 ∈ H^s(ℂ)`. Its Banach charts come from the exponential
`F ↦ exp (i F)` on real phases `F ∈ H^s(ℂ)` (`TauCeti.Vortex.expGauge`). This file shows when a
continuous phase `φ` of a gauge `u ∈ G_s`, `u = exp (i φ)`, gives a point of this chart.

* **Regularity.** For `s > 2` the `C¹` gauge `u` has a `C¹` phase
  (`TauCeti.exists_contDiff_eq_exp_ofReal_mul_I`), and a continuous phase differs from it by a
  constant multiple of `2π` (`Circle.exists_int_forall_eq_add_of_exp_eq`), so it is `C¹`, with
  derivative the logarithmic derivative `dφ = Im (u⁻¹ du)` of `u` (`TauCeti.Vortex.gaugeForm`),
  which lies in `H^(s-1)`. A square integrable `C¹` function whose derivatives lie in `H^(t-1)`
  lies in `H^t`, and by induction on the order a square integrable phase lies in `H^s`
  (`TauCeti.Vortex.mem_realSobolevFunctions_of_exp_eq`).
* **The chart point.** A continuous phase in `H^s` represents a real phase `F ∈ H^s(ℂ)` with
  `exp (i F) = u` (`TauCeti.Vortex.exists_expGauge_eq_and_ae_eq_of_exp_eq`).

The hypothesis `s > 2` makes the gauges `C¹`, which the argument uses to differentiate the phase.

## Main results

* `TauCeti.Vortex.mem_realSobolevFunctions_of_exp_eq`: for `s > 2` a square integrable continuous
  phase of `u ∈ G_s` lies in `H^s`.
* `TauCeti.Vortex.exists_expGauge_eq_and_ae_eq_of_exp_eq`: a continuous phase in `H^s` of
  `u ∈ G_s` is a point `F` of the domain of the exponential with `exp (i F) = u`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter MeasureTheory Set TemperedDistribution BesselPotentialSpace
open scoped Real

variable {s : ℝ} {hs : 1 < s}

/-- **Sobolev regularity of a phase of a Sobolev gauge.** Let `s > 2` and `u ∈ G_s`. A continuous
phase `φ` of `u`, `u = exp (i φ)`, which is square integrable lies in `H^s(ℂ)`. -/
theorem mem_realSobolevFunctions_of_exp_eq (h2 : 2 < s) {u : ℂ → Circle}
    (hu : u ∈ sobolevGaugeGroup hs) {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hexp : ∀ z, Circle.exp (φ z) = u z) (hL2 : MemLp φ 2 volume) :
    φ ∈ realSobolevFunctions ℂ s 2 := by
  -- `φ` differs from a `C¹` phase of the `C¹` gauge `u` by a constant, so it is `C¹`, with
  -- derivative the logarithmic derivative `Im (u⁻¹ du)`, in `H^(s - 1)`.
  obtain ⟨f, hf, hfu⟩ := exists_contDiff_eq_exp_ofReal_mul_I
    (contDiff_of_mem_sobolevGaugeGroup (k := 1) (by push_cast; linarith) hu)
    fun z ↦ Circle.norm_coe (u z)
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq hφ hf.continuous fun z ↦ by
    rw [hexp]
    exact Subtype.ext ((hfu z).trans (Circle.coe_exp (f z)).symm)
  have hφ1 : ContDiff ℝ 1 φ := by
    rw [show φ = fun z ↦ f z + m * (2 * π) from funext hm]
    exact hf.add contDiff_const
  have hdφ (z : ℂ) : fderiv ℝ φ z = gaugeForm u z := by
    rw [← gaugeForm_exp (hφ1.differentiable one_ne_zero z)]
    exact congrArg (gaugeForm · z) (funext hexp)
  have hs₁ : 1 < s - 1 := by linarith
  have hu' : u ∈ sobolevGaugeGroup (hs₁.trans (lt_add_one (s - 1))) := by
    rw [mem_sobolevGaugeGroup, sub_add_cancel]
    exact (mem_sobolevGaugeGroup hs u).1 hu
  have hd (v : ℂ) : (fun z ↦ fderiv ℝ φ z v) ∈ realSobolevFunctions ℂ (s - 1) 2 := by
    simp_rw [hdφ]
    exact gaugeForm_apply_mem_realSobolevFunctions hs₁ hu' v
  -- So `φ ∈ H^t` for every `t ≤ s`, by induction on an integer bound for `t`.
  have hmem (n : ℕ) : ∀ t : ℝ, t ≤ n → t ≤ s → φ ∈ realSobolevFunctions ℂ t 2 := by
    induction n with
    | zero =>
      intro t ht _
      exact realSobolevFunctions_mono (by norm_num) (by norm_num) (by exact_mod_cast ht)
        (mem_realSobolevFunctions_zero_iff.2 hL2)
    | succ n ih =>
      intro t htn hts
      have h := mem_realSobolevFunctions_add_one_of_fderiv_apply (by norm_num) (by norm_num) hφ1
        (ih (t - 1) (by push_cast at htn; linarith) (by linarith)) fun v ↦
          realSobolevFunctions_mono (by norm_num) (by norm_num) (by linarith) (hd v)
      rwa [sub_add_cancel] at h
  exact hmem ⌈s⌉₊ s (Nat.le_ceil s) le_rfl

/-- **A continuous Sobolev phase is a point of the chart.** If `φ` is a continuous real function in
`H^s(ℂ)` with `u = exp (i φ)` for a gauge `u ∈ G_s`, then `u = exp (i F)` for the real phase
`F ∈ H^s(ℂ)` represented by `φ`. -/
theorem exists_expGauge_eq_and_ae_eq_of_exp_eq {u : SobolevTopologicalGaugeGroup hs} {φ : ℂ → ℝ}
    (hφ : Continuous φ) (hφs : φ ∈ realSobolevFunctions ℂ s 2)
    (hexp : ∀ z, Circle.exp (φ z) = (SobolevTopologicalGaugeGroup.toSubgroup hs u : ℂ → Circle) z) :
    ∃ F : realSubmodule ℂ (zero_le_one.trans hs.le), expGauge hs F = u ∧
      inclusionLp (zero_le_one.trans hs.le) (F : H^{s}(ℂ)) =ᵐ[volume] fun z ↦ (φ z : ℂ) := by
  have h0 : (0 : ℝ) ≤ s := zero_le_one.trans hs.le
  obtain ⟨U, hU⟩ := (mem_realSobolevFunctions_iff_exists_inclusionLp_ae_eq h0).1 hφs
  have hUreal : U ∈ realSubmodule ℂ h0 := (mem_realSubmodule_iff h0).2 <| by
    filter_upwards [hU] with z hz
    rw [hz, ofReal_im]
  refine ⟨⟨U, hUreal⟩, ?_, hU⟩
  rw [expGauge_eq_iff, continuousRep_eq_of_ae_eq (finrank_real_complex_lt_two_mul hs) hφ hU]
  exact funext hexp

end TauCeti.Vortex
