/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.TimeChange
import TauCeti.Topology.Order.Cadlag

/-!
# Continuity of evaluations on the Skorokhod space

Evaluation at a time `t` is continuous at a half-line càdlàg path exactly when the path is
continuous at `t`, and evaluation at time `0` is continuous everywhere. Together, these give
continuity of evaluation at `t` at every path continuous at `t`. Evaluation is also jointly
continuous in the path and the time at such pairs. The results hold for paths valued in an arbitrary
extended pseudometric space.

Consequently, J1 convergence of paths gives convergence of their values at every time where the
limit is continuous, that is, at all but countably many times
(`TauCeti.Cadlag.countable_setOf_not_continuousAt`).

## Main declarations

* `TauCeti.Cadlag.continuousAt_eval₂_iff`: the characterization of joint continuity of evaluation
  in the path and the time.
* `TauCeti.Cadlag.continuousAt_eval_iff`: the characterization of continuity of an evaluation.
* `TauCeti.Cadlag.continuous_eval_zero`: continuity of evaluation at the initial time.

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

/-- **Joint continuity of evaluation.** Evaluation of a path at a time is jointly continuous, for
the J1 topology on paths, at `(x, t)` exactly when `x` is continuous at `t`. -/
@[simp] theorem continuousAt_eval₂_iff :
    ContinuousAt (fun p : Cadlag E × ℝ≥0 ↦ p.1 p.2) (x, t) ↔ ContinuousAt x t := by
  refine ⟨fun h ↦ h.comp (f := fun s ↦ (x, s)) (by fun_prop), fun hx ↦ ?_⟩
  obtain ⟨clocks, hclocks, hstate⟩ := tendsto_iff_exists_orderIso.1
    (tendsto_id : Tendsto (id : Cadlag E → Cadlag E) (𝓝 x) (𝓝 x))
  rw [ContinuousAt, nhds_prod_eq]
  have hclock : Tendsto (fun p : Cadlag E × ℝ≥0 ↦ (clocks p.1).symm p.2) (𝓝 x ×ˢ 𝓝 t) (𝓝 t) := by
    have hedist : Tendsto (fun p : Cadlag E × ℝ≥0 ↦ edist p.2 ((clocks p.1).symm p.2))
        (𝓝 x ×ˢ 𝓝 t) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hclocks.comp tendsto_fst) (fun _ ↦ zero_le) fun p ↦ ?_
      simpa using le_iSup (fun s ↦ edist (clocks p.1 s) s) ((clocks p.1).symm p.2)
    refine tendsto_snd.congr_dist ?_
    simpa only [dist_edist, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hedist
  have hclockWithin : Tendsto (fun p : Cadlag E × ℝ≥0 ↦ (clocks p.1).symm p.2)
      (𝓝 x ×ˢ 𝓝 t) (𝓝[Iic (t + 1)] t) := tendsto_nhdsWithin_iff.mpr
    ⟨hclock, hclock.eventually (Iic_mem_nhds (lt_add_one t))⟩
  have hunif : TendstoUniformlyOn (fun p : Cadlag E × ℝ≥0 ↦ fun s ↦ p.1 (clocks p.1 s))
      x (𝓝 x ×ˢ 𝓝 t) (Iic (t + 1)) := by
    rw [EMetric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [tendsto_fst.eventually ((hstate (t + 1)).eventually_lt_const hε)]
      with p hp s hs
    rw [edist_comm]
    exact (le_iSup₂_of_le s hs le_rfl).trans_lt hp
  simpa only [(clocks _).apply_symm_apply] using
    hunif.tendsto_comp hx.continuousWithinAt hclockWithin

/-- If a path is continuous at `t`, evaluation at `t` is J1-continuous at it. -/
private theorem continuousAt_eval_of_continuousAt (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag E ↦ y t) x :=
  (continuousAt_eval₂_iff.2 hx).comp (f := fun y : Cadlag E ↦ (y, t)) (by fun_prop)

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
  let p : ℝ≥0 → Cadlag E := fun s ↦ x.timeChange (dilation t ht s)
  have hp : Tendsto p (𝓝[<] t) (𝓝 x) := by
    apply tendsto_iff_exists_logSlope.2
    refine ⟨fun s ↦ (dilation t ht s).symm, ?_, fun T ↦ ?_⟩
    · simpa only [OrderIso.logSlope_symm] using tendsto_logSlope_dilation ht
    · have hcancel (s u : ℝ≥0) : p s ((dilation t ht s).symm u) = x u := by
        simp only [p, timeChange_apply, OrderIso.apply_symm_apply]
      simpa only [hcancel, edist_self, ENNReal.iSup_zero] using (tendsto_const_nhds :
        Tendsto (fun _ : ℝ≥0 ↦ (0 : ℝ≥0∞)) (𝓝[<] t) (𝓝 0))
  refine ⟨p, hp, ?_⟩
  filter_upwards [eventually_dilation_ratio t] with s hs
  have heval : p s t = x (s / t * t) := by
    simp only [p, timeChange_apply, dilation, OrderIso.mulLeft₀_apply, hs]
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

end TauCeti.Cadlag
