/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.TimeChange
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Continuity of evaluations on the Skorokhod space

Evaluation at a time `t` is continuous at a half-line càdlàg path exactly when the path is
continuous at `t`, and evaluation at time `0` is continuous everywhere. Together, these give
continuity of evaluation at `t` at every path continuous at `t`. Evaluation is also jointly
continuous in the path and the time at such pairs. The results hold for paths valued in an arbitrary
extended pseudometric space. At a time `t` where the path `x` may jump, `x` and a path close to `x`
differ, at times close to `t`, by asymptotically at most the jump of `x` at `t`.

Consequently, J1 convergence of paths gives convergence of their values at every time where the
limit is continuous, that is, at all but countably many times
(`TauCeti.Cadlag.countable_setOf_not_continuousAt`).

## Main declarations

* `TauCeti.Cadlag.continuousAt_eval₂_iff`: the characterization of joint continuity of evaluation
  in the path and the time.
* `TauCeti.Cadlag.continuousAt_eval_iff`: the characterization of continuity of an evaluation.
* `TauCeti.Cadlag.continuous_eval_zero`: continuity of evaluation at the initial time.
* `TauCeti.Cadlag.eventually_nhds_edist_apply_lt`: near any time `t`, paths close to `x`
  differ from `x` by less than any bound exceeding the jump of `x` at `t`.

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
  rw [ContinuousAt, nhds_prod_eq]
  obtain ⟨r, hr, hx'⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto
    (tendsto_fst : Tendsto Prod.fst (𝓝 x ×ˢ 𝓝 t) (𝓝 x))
  simpa only [OrderIso.apply_symm_apply] using
    hx'.tendsto_comp hx (hr.tendsto_comp continuousAt_id tendsto_snd)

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

/-- If the jump of `x` at `t` is less than `c`, then for every path `y` close enough to `x` in the
J1 topology and every time `s` close enough to `t`, the values `y s` and `x s` are at distance less
than `c`. -/
theorem eventually_nhds_edist_apply_lt {c : ℝ≥0∞} (hc : edist (leftLim x t) (x t) < c) :
    ∀ᶠ p : Cadlag E × ℝ≥0 in 𝓝 (x, t), edist (p.1 p.2) (x p.2) < c := by
  obtain ⟨r, hr, hx⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto
    (tendsto_fst : Tendsto Prod.fst (𝓝 x ×ˢ 𝓝 t) (𝓝 x))
  -- The aligned time `(r p).symm p.2` tends to `t`, and `p.1 p.2` is close to `x` at that time.
  have hs : Tendsto (fun p : Cadlag E × ℝ≥0 ↦ (r p).symm p.2) (𝓝 x ×ˢ 𝓝 t) (𝓝 t) :=
    hr.tendsto_comp continuousAt_id tendsto_snd
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  have hclose : ∀ᶠ p : Cadlag E × ℝ≥0 in 𝓝 x ×ˢ 𝓝 t,
      edist (p.1 p.2) (x ((r p).symm p.2)) < c - d := by
    have h := (tendstoLocallyUniformly_iff_forall_tendsto.1 hx t).comp (tendsto_id.prodMk hs)
    filter_upwards [h.eventually (edist_mem_uniformity (tsub_pos_of_lt hdc))] with p hp
    simpa only [comp_apply, id_eq, OrderIso.apply_symm_apply, edist_comm] using hp
  have hosc : ∀ᶠ p : Cadlag E × ℝ≥0 in 𝓝 x ×ˢ 𝓝 t,
      edist (x ((r p).symm p.2)) (x p.2) < d :=
    (hs.prodMk_nhds tendsto_snd).eventually (x.isCadlag.eventually_edist_lt hd)
  rw [nhds_prod_eq]
  filter_upwards [hclose, hosc] with p hp hq
  calc edist (p.1 p.2) (x p.2)
      ≤ edist (p.1 p.2) (x ((r p).symm p.2)) + edist (x ((r p).symm p.2)) (x p.2) :=
        edist_triangle _ _ _
    _ < c - d + d := ENNReal.add_lt_add hp hq
    _ = c := tsub_add_cancel_of_le hdc.le

end TauCeti.Cadlag
