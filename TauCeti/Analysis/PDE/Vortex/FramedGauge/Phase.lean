/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.Chart
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Lift
import TauCeti.Topology.Circle.Degree

/-!
# Every Sobolev framed gauge is the exponential of a phase

For a real order `s > 1`, the Sobolev framed gauge group `G_s` of plane vortices
(`TauCeti.Vortex.SobolevTopologicalGaugeGroup`) consists of the continuous circle-valued maps `u`
on the plane with `u - 1 ∈ H^s(ℂ)`. Its Banach charts come from the exponential
`F ↦ exp (i F)` on real phases `F ∈ H^s(ℂ)` (`TauCeti.Vortex.expGauge`), an injective
homomorphism and an open embedding, so its image is an open subgroup of `G_s`. This file shows
that for `s > 2` the image is all of `G_s`: every Sobolev framed gauge is `exp (i F)` for a real
phase `F ∈ H^s(ℂ)` (`TauCeti.Vortex.expGauge_surjective`). So the exponential is a homeomorphism
from the Hilbert space of real `H^s` phases onto `G_s` (`TauCeti.Vortex.expGaugeHomeomorph`), a
single global chart, and `G_s` is contractible
(`TauCeti.Vortex.SobolevTopologicalGaugeGroup.contractibleSpace`), in particular connected: the
component group of a gauge group of maps to the circle is the first integral cohomology of the
base, which vanishes for the plane.

The proof constructs the phase directly.

* **A continuous phase.** Since `u → 1` at infinity, `u = exp (i φ)` for a continuous
  `φ : ℂ → ℝ` which is `arg u` outside a disc (`Circle.exists_continuous_exp_eq_and_eq_arg`).
  There `|φ| ≤ (π / 2) |u - 1|`, and `φ` is bounded on the disc, so it is square integrable
  (`TauCeti.Vortex.exists_continuous_exp_eq_and_memLp_of_mem_sobolevGaugeGroup`).
* **Its regularity.** The `C¹` gauge `u` has a `C¹` phase
  (`TauCeti.exists_contDiff_eq_exp_ofReal_mul_I`), and a continuous phase differs from it by a
  constant multiple of `2π` (`Circle.exists_int_forall_eq_add_of_exp_eq`), so it is `C¹`, with
  derivative the logarithmic derivative `dφ = Im (u⁻¹ du)` of `u` (`TauCeti.Vortex.gaugeForm`),
  which lies in `H^(s-1)`. A square integrable `C¹` function whose derivatives lie in `H^(t-1)`
  lies in `H^t`, and by induction on the order a square integrable phase lies in `H^s`
  (`TauCeti.Vortex.mem_realSobolevFunctions_of_exp_eq`).

The hypothesis `s > 2` makes the gauges `C¹`, which the argument uses to differentiate the phase.

## Main results

* `TauCeti.Vortex.exists_continuous_exp_eq_and_memLp_of_mem_sobolevGaugeGroup`: every
  `u ∈ G_s` has a square integrable continuous phase.
* `TauCeti.Vortex.mem_realSobolevFunctions_of_exp_eq`: for `s > 2` a square integrable continuous
  phase of `u ∈ G_s` lies in `H^s`.
* `TauCeti.Vortex.exists_expGauge_eq_and_ae_eq_of_exp_eq`: a continuous phase in `H^s` of
  `u ∈ G_s` is a point `F` of the domain of the exponential with `exp (i F) = u`.
* `TauCeti.Vortex.expGauge_surjective`: for `s > 2` every `u ∈ G_s` is `exp (i F)` for a real
  phase `F ∈ H^s(ℂ)`.
* `TauCeti.Vortex.expGaugeHomeomorph`: the exponential is a homeomorphism from the real phases
  onto `G_s`.
* `TauCeti.Vortex.SobolevTopologicalGaugeGroup.contractibleSpace`: `G_s` is contractible for
  `s > 2`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter MeasureTheory Metric Set Topology TemperedDistribution BesselPotentialSpace
open scoped Real

variable {s : ℝ} {hs : 1 < s}

/-- **A square integrable continuous phase of a Sobolev gauge.** For `s > 1`, every `u ∈ G_s` is
`exp (i φ)` for a continuous real function `φ` on the plane which is square integrable. -/
theorem exists_continuous_exp_eq_and_memLp_of_mem_sobolevGaugeGroup {u : ℂ → Circle}
    (hu : u ∈ sobolevGaugeGroup hs) :
    ∃ φ : ℂ → ℝ, Continuous φ ∧ (∀ z, Circle.exp (φ z) = u z) ∧ MemLp φ 2 volume := by
  obtain ⟨φ, hφc, hφu, R, hφR⟩ := Circle.exists_continuous_exp_eq_and_eq_arg
    (by simp [Complex.rank_real_complex]) ((mem_sobolevGaugeGroup hs u).1 hu).1
    (tendsto_cocompact_of_mem_sobolevGaugeGroup hu)
  refine ⟨φ, hφc, hφu, ?_⟩
  -- `φ` is bounded on a closed ball and at most `(π / 2) |u - 1|` outside it.
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hφc.continuousOn
  obtain ⟨g, hg, -⟩ := exists_memSobolev_ae_eq_of_mem_sobolevGaugeGroup hu
  set b : ℂ → ℝ := fun z ↦ (closedBall (0 : ℂ) R).indicator (fun _ ↦ max M 0) z +
    π / 2 * ‖(u z : ℂ) - 1‖
  have hb : MemLp b 2 volume :=
    (memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
      (Or.inr measure_closedBall_lt_top.ne)).add (((Lp.memLp g).ae_eq hg).norm.const_mul (π / 2))
  refine hb.of_le hφc.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hb0 : 0 ≤ b z :=
    add_nonneg (indicator_nonneg (fun _ _ ↦ le_max_right M 0) z) (by positivity)
  rw [Real.norm_of_nonneg hb0]
  by_cases hz : z ∈ closedBall (0 : ℂ) R
  · simp only [b, indicator_of_mem hz]
    exact ((hM z hz).trans (le_max_left M 0)).trans (le_add_of_nonneg_right (by positivity))
  · simp only [b, indicator_of_notMem hz, zero_add]
    rw [hφR z (by simpa using hz), Real.norm_eq_abs]
    exact abs_arg_le_pi_div_two_mul_norm_sub_one (Circle.norm_coe _)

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

/-! ### The exponential is onto -/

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

/-- **Every Sobolev framed gauge is the exponential of a phase.** For `s > 2`, every `u ∈ G_s` is
`exp (i F)` for a real phase `F ∈ H^s(ℂ)`: the exponential of `G_s` is onto. -/
theorem expGauge_surjective (hs : 1 < s) (h2 : 2 < s) : Function.Surjective (expGauge hs) := by
  intro u
  have hu := (SobolevTopologicalGaugeGroup.toSubgroup hs u).property
  obtain ⟨φ, hφ, hexp, hL2⟩ := exists_continuous_exp_eq_and_memLp_of_mem_sobolevGaugeGroup hu
  obtain ⟨F, hF, -⟩ := exists_expGauge_eq_and_ae_eq_of_exp_eq hφ
    (mem_realSobolevFunctions_of_exp_eq h2 hu hφ hexp hL2) hexp
  exact ⟨F, hF⟩

/-- **The exponential is a global chart of `G_s`.** For `s > 2`, the exponential `F ↦ exp (i F)`
is a homeomorphism from the real phases `F ∈ H^s(ℂ)` onto the Sobolev framed gauge group. -/
def expGaugeHomeomorph (hs : 1 < s) (h2 : 2 < s) :
    realSubmodule ℂ (zero_le_one.trans hs.le) ≃ₜ SobolevTopologicalGaugeGroup hs :=
  (Equiv.ofBijective _ ⟨expGauge_injective hs, expGauge_surjective hs h2⟩)
    |>.toHomeomorphOfContinuousOpen (continuous_expGauge hs) (isOpenMap_expGauge hs)

/-- The global chart is the exponential. -/
@[simp]
theorem expGaugeHomeomorph_apply (hs : 1 < s) (h2 : 2 < s)
    (F : realSubmodule ℂ (zero_le_one.trans hs.le)) :
    expGaugeHomeomorph hs h2 F = expGauge hs F :=
  (rfl)

/-- The inverse of the global chart is a logarithm: its exponential is the gauge itself. -/
@[simp]
theorem expGauge_expGaugeHomeomorph_symm_apply (hs : 1 < s) (h2 : 2 < s)
    (u : SobolevTopologicalGaugeGroup hs) : expGauge hs ((expGaugeHomeomorph hs h2).symm u) = u :=
  (expGaugeHomeomorph hs h2).apply_symm_apply u

/-- The inverse of the global chart takes the exponential of a phase back to the phase. -/
@[simp]
theorem expGaugeHomeomorph_symm_expGauge (hs : 1 < s) (h2 : 2 < s)
    (F : realSubmodule ℂ (zero_le_one.trans hs.le)) :
    (expGaugeHomeomorph hs h2).symm (expGauge hs F) = F :=
  (expGaugeHomeomorph hs h2).symm_apply_apply F

/-- **`G_s` is contractible** for `s > 2`, being homeomorphic to the real vector space of its
phases. In particular it is path connected. -/
theorem SobolevTopologicalGaugeGroup.contractibleSpace (hs : 1 < s) (h2 : 2 < s) :
    ContractibleSpace (SobolevTopologicalGaugeGroup hs) :=
  (expGaugeHomeomorph hs h2).symm.contractibleSpace

end TauCeti.Vortex
