/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Limit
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
(`TauCeti.Cadlag.countable_setOf_not_continuousAt`). At every time before `T`, a limit of paths
takes a value in the closure of the values that these paths take on `[0, T]`.

A family of paths can have a cluster point without converging. If its values converge at the times
of a set `S`, then every cluster point is the right limit along `S` of the limiting values. So, if
`E` is separated, the limiting values at the times of a dense set determine the cluster point.

## Main declarations

* `TauCeti.Cadlag.continuousAt_eval₂_iff`: the characterization of joint continuity of evaluation
  in the path and the time.
* `TauCeti.Cadlag.continuousAt_eval_iff`: the characterization of continuity of an evaluation.
* `TauCeti.Cadlag.continuous_eval_zero`: continuity of evaluation at the initial time.
* `TauCeti.Cadlag.eventually_nhds_edist_apply_lt`: near any time `t`, paths close to `x`
  differ from `x` by less than any bound exceeding the jump of `x` at `t`.
* `TauCeti.Cadlag.apply_mem_closure_biUnion_image_Iic_of_mem_closure`: the values before `T` of a
  path in the closure of `A` are limits of values on `[0, T]` of paths of `A`.
* `MapClusterPt.edist_cadlag_apply_le`: where the values of a family of paths converge at `t`, their
  limit differs from the value at `t` of a cluster point by at most its jump at `t`.
* `MapClusterPt.tendsto_cadlag_nhdsWithin`: the values of a cluster point are the right limits of
  the limiting values.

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

/-- The values before `T` of a path in the J1 closure of `A` lie in the closure of the values of
the paths of `A` on `[0, T]`. The value at `T` itself need not: `1_{[1, ∞)}` is the limit of
`1_{[1 + 1/n, ∞)}`. -/
theorem apply_mem_closure_biUnion_image_Iic_of_mem_closure {A : Set (Cadlag E)}
    {y : Cadlag E} (hy : y ∈ closure A) {t T : ℝ≥0} (ht : t < T) :
    y t ∈ closure (⋃ x ∈ A, x '' Iic T) := by
  have : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (id : Cadlag E → Cadlag E) (𝓝[A] y) (𝓝 y))
  have hlim : Tendsto (fun x : Cadlag E ↦ x (clocks x t)) (𝓝[A] y) (𝓝 (y t)) :=
    tendsto_iff_edist_tendsto_0.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hstate t) (fun _ ↦ zero_le) fun x ↦ le_iSup₂_of_le t (mem_Iic.2 le_rfl) le_rfl
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin,
    (OrderIso.tendsto_apply_of_tendsto_logSlope hlog t).eventually_lt_const ht] with x hx hxt
  exact mem_biUnion hx (mem_image_of_mem x hxt.le)

variable {ι : Type*} {l : Filter ι} {Z : ι → Cadlag E}

/-- If `x` is a cluster point of the paths `Z i` and the values `Z i t` converge to `a`, then `a` is
at distance at most the jump of `x` at `t` from `x t`. So `a` and `x t` are at distance `0` if `x`
is continuous at `t`. -/
theorem _root_.MapClusterPt.edist_cadlag_apply_le (hx : MapClusterPt x l Z) {t : ℝ≥0} {a : E}
    (ha : Tendsto (fun i ↦ Z i t) l (𝓝 a)) : edist a (x t) ≤ edist (leftLim x t) (x t) := by
  by_contra! hlt
  obtain ⟨c, hc, hca⟩ := exists_between hlt
  have hnear : ∀ᶠ y : Cadlag E in 𝓝 x, edist (y t) (x t) < c :=
    (Continuous.prodMk_left t).continuousAt.eventually (eventually_nhds_edist_apply_lt hc)
  obtain ⟨i, hi, hi'⟩ := ((hx.frequently hnear).and_eventually
    ((ha.edist tendsto_const_nhds).eventually_const_lt hca)).exists
  exact lt_asymm hi hi'

/-- **Cluster points are right limits of the limiting values.** If `x` is a cluster point of the
paths `Z i` and the values `Z i s` converge to `f s` for every `s ∈ S`, then `f s` tends to `x t` as
`s` decreases to `t` in `S`. If `t` is not a limit from the right of points of `S`, this says
nothing. -/
theorem _root_.MapClusterPt.tendsto_cadlag_nhdsWithin (hx : MapClusterPt x l Z) {S : Set ℝ≥0}
    {f : ℝ≥0 → E} (hf : ∀ s ∈ S, Tendsto (fun i ↦ Z i s) l (𝓝 (f s))) (t : ℝ≥0) :
    Tendsto f (𝓝[S ∩ Ioi t] t) (𝓝 (x t)) := by
  have hr : 𝓝[S ∩ Ioi t] t ≤ 𝓝[>] t := nhdsWithin_mono t inter_subset_right
  have hxt : Tendsto x (𝓝[S ∩ Ioi t] t) (𝓝 (x t)) :=
    (x.isCadlag.isRightContinuous t).tendsto.mono_left hr
  have hjump := ((x.isCadlag.tendsto_nhdsGT_leftLim t).mono_left hr).edist hxt
  have hlim := hjump.add (tendsto_iff_edist_tendsto_0.1 hxt)
  simp only [edist_self, add_zero] at hlim
  refine tendsto_iff_edist_tendsto_0.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (edist_triangle _ (x s) _).trans (by gcongr; exact hx.edist_cadlag_apply_le (hf s hs.1))

end TauCeti.Cadlag
