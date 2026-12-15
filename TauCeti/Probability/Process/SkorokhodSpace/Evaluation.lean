/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence
import TauCeti.Topology.Order.Cadlag

/-!
# Continuity of evaluations on the Skorokhod space

Evaluation at a time is continuous at a half-line càdlàg path exactly when the path is
continuous at that time. In particular, evaluation at time zero is continuous everywhere. The
results hold for paths valued in an arbitrary extended pseudometric space.

Consequently, J1 convergence of paths gives convergence of their values at every time where the
limit is continuous, that is, at all but countably many times
(`TauCeti.Cadlag.countable_setOf_not_continuousAt`).

## Main declarations

* `TauCeti.Cadlag.continuousAt_eval_iff`: the characterization of continuity of an evaluation.
* `TauCeti.Cadlag.continuous_eval_zero`: continuity of evaluation at the initial time.
* `TauCeti.Cadlag.continuousAt_eval`: continuity of fixed-time and initial-time evaluations.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Proposition 5.2, p. 118.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 16.6(i), p. 172.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [PseudoEMetricSpace E] {x : Cadlag E} {t : ℝ≥0}

/-- If a path is continuous at `t`, evaluation at `t` is J1-continuous at it. -/
private theorem continuousAt_eval_of_continuousAt (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag E ↦ y t) x := by
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1
    (tendsto_id : Tendsto (id : Cadlag E → Cadlag E) (𝓝 x) (𝓝 x))
  rw [ContinuousAt]
  have hclock : Tendsto (fun y : Cadlag E ↦ (clocks y).symm t) (𝓝 x) (𝓝 t) := by
    rw [tendsto_iff_forall_eventually_mem]
    intro U hU
    obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem t hU
    filter_upwards [hlog.eventually_lt_const hc] with y hy
    exact hcU (clocks y).symm (by simpa only [OrderIso.logSlope_symm] using hy)
  have hclockWithin : Tendsto (fun y : Cadlag E ↦ (clocks y).symm t)
      (𝓝 x) (𝓝[Iic (t + 1)] t) := tendsto_nhdsWithin_iff.mpr
    ⟨hclock, hclock.eventually (Iic_mem_nhds (lt_add_one t))⟩
  have hunif : TendstoUniformlyOn (fun y : Cadlag E ↦ fun s ↦ y (clocks y s))
      x (𝓝 x) (Iic (t + 1)) := by
    rw [EMetric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(hstate (t + 1)).eventually_lt_const hε] with y hy s hs
    rw [edist_comm]
    exact (le_iSup₂_of_le s hs le_rfl).trans_lt hy
  simpa only [(clocks _).apply_symm_apply] using
    hunif.tendsto_comp hx.continuousWithinAt hclockWithin

/-- The dilation with ratio `max s (t / 2) / t`, which is multiplication by `s / t`
when `t / 2 ≤ s`. -/
private noncomputable def dilation (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  OrderIso.mulLeft₀ (max s (t / 2) / t)
    (div_pos ((div_pos ht (by norm_num)).trans_le (le_max_right _ _)) ht)

/-- Near `t` from the left, the dilation ratio is `s / t`. -/
private theorem eventually_dilation_ratio (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[<] t, max s (t / 2) / t = s / t := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [div_zero]
  have ht : 0 < t := pos_of_ne_zero ht
  filter_upwards [Ioo_mem_nhdsLT (div_lt_self ht (b := (2 : ℝ≥0)) (by norm_num))] with s hs
  exact congrArg (fun r : ℝ≥0 ↦ r / t) (max_eq_left hs.1.le)

/-- The log-slopes of the dilations tend to zero as `s` approaches `t` from the left. -/
private theorem tendsto_logSlope_dilation (ht : 0 < t) :
    Tendsto (fun s ↦ (dilation t ht s).logSlope) (𝓝[<] t) (𝓝 0) := by
  have hratio : Tendsto (fun s : ℝ≥0 ↦ s / t) (𝓝[<] t) (𝓝 1) := by
    simpa only [id_eq, div_self ht.ne'] using
      (continuousWithinAt_id.tendsto (s := Iio t) (x := t)).div_const t
  have hlog : Tendsto (fun s : ℝ≥0 ↦ ENNReal.ofReal |Real.log ((s / t : ℝ≥0) : ℝ)|)
      (𝓝[<] t) (𝓝 0) := by
    have hreal := ((NNReal.tendsto_coe.2 hratio).log (by simp)).abs
    simpa only [NNReal.coe_one, Real.log_one, abs_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hreal
  apply hlog.congr'
  filter_upwards [eventually_dilation_ratio t] with s hs
  simp only [dilation, OrderIso.logSlope_mulLeft₀, hs]

/-- There are paths `p s` tending to `x` as `s` tends to `t` from the left such that,
eventually, `p s t = x s`. -/
private theorem exists_dilated_tendsto (x : Cadlag E) (t : ℝ≥0) :
    ∃ p : ℝ≥0 → Cadlag E, Tendsto p (𝓝[<] t) (𝓝 x) ∧
      ∀ᶠ s in 𝓝[<] t, p s t = x s := by
  by_cases ht0 : t = 0
  · subst t
    exact ⟨fun _ ↦ x, by simp⟩
  have ht : 0 < t := pos_of_ne_zero ht0
  have hc (s : ℝ≥0) : IsCadlag (x ∘ dilation t ht s) :=
    x.isCadlag.comp_strictMono (dilation t ht s).strictMono (dilation t ht s).continuous
  let p : ℝ≥0 → Cadlag E := fun s ↦ ⟨x ∘ dilation t ht s, hc s⟩
  have hp : Tendsto p (𝓝[<] t) (𝓝 x) := by
    apply tendsto_iff_exists_logSlope.2
    refine ⟨fun s ↦ (dilation t ht s).symm, ?_, fun T ↦ ?_⟩
    · simpa only [OrderIso.logSlope_symm] using tendsto_logSlope_dilation ht
    · have hcancel (s u : ℝ≥0) : p s ((dilation t ht s).symm u) = x u := by
        simp only [p, Cadlag.coe_mk, Function.comp_apply, OrderIso.apply_symm_apply]
      simpa only [hcancel, edist_self, ENNReal.iSup_zero] using (tendsto_const_nhds :
        Tendsto (fun _ : ℝ≥0 ↦ (0 : ℝ≥0∞)) (𝓝[<] t) (𝓝 0))
  refine ⟨p, hp, ?_⟩
  filter_upwards [eventually_dilation_ratio t] with s hs
  have heval : p s t = x (s / t * t) := by
    simp only [p, dilation, Cadlag.coe_mk, Function.comp_apply, OrderIso.mulLeft₀_apply, hs]
  rw [heval, div_mul_cancel₀ _ ht.ne']

/-- Continuity of evaluation at any time forces the reference path to be continuous there. -/
private theorem continuousAt_of_continuousAt_eval
    (heval : ContinuousAt (fun y : Cadlag E ↦ y t) x) : ContinuousAt x t := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, x.isCadlag.isRightContinuous t⟩
  obtain ⟨p, hp, hval⟩ := exists_dilated_tendsto x t
  exact (heval.tendsto.comp hp).congr' hval

/-- Evaluation at a time `t` is J1-continuous at a path exactly when the path is continuous at
`t`. -/
@[simp] theorem continuousAt_eval_iff :
    ContinuousAt (fun y : Cadlag E ↦ y t) x ↔ ContinuousAt x t :=
  ⟨continuousAt_of_continuousAt_eval, continuousAt_eval_of_continuousAt⟩

/-- Evaluation at time `0` is J1-continuous. -/
theorem continuous_eval_zero : Continuous fun y : Cadlag E ↦ y 0 := by
  rw [continuous_iff_continuousAt]
  intro x
  exact continuousAt_eval_of_continuousAt
    (x.isCadlag.isRightContinuous 0 |>.continuousAt_of_isBot isBot_zero)

/-- Evaluation at `t` is continuous at every path continuous at `t`, and evaluation at `0` is
continuous. -/
theorem continuousAt_eval (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag E ↦ y t) x ∧ Continuous fun y : Cadlag E ↦ y 0 :=
  ⟨continuousAt_eval_iff.2 hx, continuous_eval_zero⟩

end TauCeti.Cadlag
