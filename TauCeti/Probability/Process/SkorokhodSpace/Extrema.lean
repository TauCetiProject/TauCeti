/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
public import TauCeti.Probability.Process.SkorokhodSpace.MaxJump

import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence
import TauCeti.Topology.Order.Cadlag
import Mathlib.Order.Interval.Set.OrderIso

/-!
# J1 continuity of running suprema and largest jumps

The running-supremum operator on real càdlàg paths is continuous for the J1 topology. At a path
continuous at a fixed time, evaluation of its running supremum and its largest jump up to that
time are continuous functionals. With the continuous mapping theorem, these results transfer J1
convergence in law to the running supremum and the largest jump up to a time at which the limit
almost surely does not jump.

The pathwise definitions and horizon-continuity results are in `MaxJump`, while the pathwise
continuity of the running supremum is in `RunningSup`.

## Main declarations

* `TauCeti.Cadlag.continuous_runningSup`: J1-continuity of the running supremum.
* `TauCeti.Cadlag.continuousAt_runningSup_apply`: continuity of the running supremum at a fixed
  time.
* `TauCeti.Cadlag.continuousAt_maxJump_apply`: continuity of the largest jump at a fixed time as
  a functional on paths.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Example 12.1,
  p. 125: the largest jump on `[0, 1]`, its invariance under time changes and its bound by twice
  the uniform distance, adapted here to the half-line.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*}

/-- The extended distance between running suprema is bounded by the uniform extended path
distance on the same initial segment. -/
private theorem edist_runningSup_le (x y : Cadlag ℝ) (t : ℝ≥0) :
    edist (x.runningSup t) (y.runningSup t) ≤ ⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s) := by
  by_cases htop : (⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s)) = ∞
  · rw [htop]
    exact le_top
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal htop]
  apply dist_runningSup_le
  intro s hs
  apply (ENNReal.ofReal_le_iff_le_toReal htop).1
  simpa only [edist_dist] using
    (le_iSup₂_of_le s hs le_rfl : edist (x s) (y s) ≤ ⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s))

section TimeChange

variable [TopologicalSpace E]

/-- The càdlàg path obtained by precomposing `x` with a time order isomorphism `c`. -/
private noncomputable def timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) : Cadlag E :=
  ⟨fun t ↦ x (c t), x.isCadlag.comp_strictMono c.strictMono c.continuous⟩

@[simp] private theorem timeChange_apply (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    timeChange x c t = x (c t) := rfl

end TimeChange

section LeftLimit

variable [TopologicalSpace E] [R1Space E]

/-- The left limits of a path and its time change correspond up to inseparability. -/
private theorem inseparable_leftLim_timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0)
    (t : ℝ≥0) : Inseparable (leftLim (timeChange x c) t) (leftLim x (c t)) := by
  rcases eq_or_neBot (𝓝[<] t) with ht | ht
  · have ht0 : t = 0 := by
      rcases nhdsLT_eq_bot_iff.1 ht with hbot | ⟨b, hb⟩
      · exact isBot_iff_eq_bot.1 hbot
      · exact (not_covBy_of_denselyOrdered hb).elim
    subst t
    have hc0 : c 0 = 0 := by simpa [bot_eq_zero'] using c.map_bot
    rw [leftLim_eq_of_isBot isBot_zero, timeChange_apply, hc0,
      leftLim_eq_of_isBot isBot_zero]
  · apply tendsto_nhds_unique_inseparable
      ((timeChange x c).isCadlag.tendsto_nhdsLT_leftLim t)
    have hcomp := (x.isCadlag.tendsto_nhdsLT_leftLim (c t)).comp
      (c.continuous.continuousWithinAt.tendsto_nhdsWithin c.strictMono.mapsTo_Iio)
    exact hcomp.congr fun s ↦ (timeChange_apply x c s).symm

end LeftLimit

section Jump

variable [PseudoMetricSpace E]

/-- Time change transports the jump at `t` to the jump at `c t`. -/
private theorem jumpSize_timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    (timeChange x c).jumpSize t = x.jumpSize (c t) := by
  rw [jumpSize_eq_dist, jumpSize_eq_dist, timeChange_apply]
  exact ((inseparable_leftLim_timeChange x c t).map
    (continuous_id.dist continuous_const)).eq

/-- The largest jump of a time-changed path up to `c⁻¹ T` is the largest jump up to `T`. -/
private theorem maxJump_timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) :
    (timeChange x c).maxJump (c.symm T) = x.maxJump T := by
  have hfun : (timeChange x c).jumpSize = x.jumpSize ∘ c :=
    funext (jumpSize_timeChange x c)
  calc
    (timeChange x c).maxJump (c.symm T) =
        sSup ((timeChange x c).jumpSize '' Iic (c.symm T)) := by
      rw [maxJump_def, sSup_image']
    _ = sSup ((x.jumpSize ∘ c) '' Iic (c.symm T)) := by rw [← hfun]
    _ = sSup (x.jumpSize '' (c '' Iic (c.symm T))) := by rw [Set.image_comp]
    _ = sSup (x.jumpSize '' Iic T) := by rw [c.image_Iic, c.apply_symm_apply]
    _ = x.maxJump T := by rw [maxJump_def, sSup_image']

end Jump

/-- Running suprema commute with evaluation after a time order isomorphism. -/
private theorem runningSup_timeChange_apply (x : Cadlag ℝ) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    (timeChange x c).runningSup t = x.runningSup (c t) := by
  have hfun : (timeChange x c : ℝ≥0 → ℝ) = x ∘ c := funext (timeChange_apply x c)
  simp only [runningSup_apply, hfun, Set.image_comp, c.image_Iic]

/-- The running-supremum operator is continuous for the J1 topology. -/
theorem continuous_runningSup : Continuous (runningSup : Cadlag ℝ → Cadlag ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt]
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1
    (tendsto_id : Tendsto (id : Cadlag ℝ → Cadlag ℝ) (𝓝 x) (𝓝 x))
  apply tendsto_iff_exists_logSlope.2
  refine ⟨clocks, hlog, fun T ↦ ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hstate T)
    (Eventually.of_forall fun _ ↦ bot_le)
  apply Eventually.of_forall
  intro y
  apply iSup₂_le
  intro t ht
  rw [← runningSup_timeChange_apply]
  exact (edist_runningSup_le (timeChange y (clocks y)) x t).trans
    (iSup₂_le fun s (hs : s ≤ t) ↦ le_iSup₂_of_le s (hs.trans ht) le_rfl)

/-- Evaluation of the running supremum at `t` is J1-continuous at every path continuous at
`t`. -/
theorem continuousAt_runningSup_apply {x : Cadlag ℝ} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag ℝ ↦ y.runningSup t) x := by
  have heval : ContinuousAt (fun z : Cadlag ℝ ↦ z t) x.runningSup :=
    continuousAt_eval_iff.2 (continuousAt_runningSup hx)
  simpa only [Function.comp_def] using heval.comp continuous_runningSup.continuousAt

/-- The largest jump up to `t` is J1-continuous at every path continuous at `t`. -/
theorem continuousAt_maxJump_apply {E : Type*} [PseudoMetricSpace E]
    {x : Cadlag E} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag E ↦ y.maxJump t) x := by
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1
    (tendsto_id : Tendsto (id : Cadlag E → Cadlag E) (𝓝 x) (𝓝 x))
  have hclock : Tendsto (fun y : Cadlag E ↦ (clocks y).symm t) (𝓝 x) (𝓝 t) := by
    rw [tendsto_iff_forall_eventually_mem]
    intro U hU
    obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem t hU
    filter_upwards [hlog.eventually_lt_const hc] with y hy
    exact hcU (clocks y).symm (by simpa only [OrderIso.logSlope_symm] using hy)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 (by positivity)
  have hhorizon : Tendsto (fun y : Cadlag E ↦ x.maxJump ((clocks y).symm t))
      (𝓝 x) (𝓝 (x.maxJump t)) :=
    (continuousAt_maxJump hx).tendsto.comp hclock
  have hhor : ∀ᶠ y in 𝓝 x, dist (x.maxJump ((clocks y).symm t)) (x.maxJump t) < ε / 2 :=
    hhorizon.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hclockBound : ∀ᶠ y in 𝓝 x, (clocks y).symm t ∈ Iic (t + 1) :=
    hclock.eventually (Iic_mem_nhds (lt_add_one t))
  filter_upwards [hhor, hclockBound, (hstate (t + 1)).eventually_lt_const hε4]
    with y hy hyT hyS
  have hpoint : ∀ s ≤ (clocks y).symm t,
      dist (timeChange y (clocks y) s) (x s) ≤ ε / 4 := by
    intro s hs
    have hsT : s ≤ t + 1 := hs.trans (Set.mem_Iic.1 hyT)
    have hd := (le_iSup₂_of_le s hsT le_rfl).trans_lt hyS
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hd
    exact hd.le
  have hfirst := dist_maxJump_le hpoint
  rw [maxJump_timeChange] at hfirst
  calc dist (y.maxJump t) (x.maxJump t)
      ≤ dist (y.maxJump t) (x.maxJump ((clocks y).symm t)) +
        dist (x.maxJump ((clocks y).symm t)) (x.maxJump t) := dist_triangle _ _ _
    _ < 2 * (ε / 4) + ε / 2 := add_lt_add_of_le_of_lt hfirst hy
    _ = ε := by ring

end TauCeti.Cadlag
