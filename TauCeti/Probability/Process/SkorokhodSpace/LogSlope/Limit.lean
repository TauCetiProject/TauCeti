/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.LogSlope

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.EMetricSpace.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order


/-!
# Limits of time changes with bounded log-slope

The main declarations are `OrderIso.logSlope_le_of_tendsto`, `OrderIso.exists_coe_eq_of_tendsto`,
and `OrderIso.exists_eq_trans_of_tsum_logSlope_ne_top`. They pass frequent log-slope bounds to
pointwise limits. The final theorem constructs time changes `μ k` satisfying
`μ k = (l k).trans (μ (k + 1))`, bounds the log-slope of `μ k` by the corresponding tail sum, and
proves that these log-slopes tend to zero.
`OrderIso.tendsto_apply_of_tendsto_logSlope` and
`OrderIso.tendsto_symm_apply_of_tendsto_logSlope` show that time changes whose log-slopes tend
to `0`, and their inverses, converge at every fixed time.
`OrderIso.tendsto_iSup_Iic_edist_of_tendsto_logSlope` gives uniform convergence to the identity
on each bounded interval, and `OrderIso.tendstoLocallyUniformly_of_tendsto_logSlope` states it as
locally uniform convergence.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 5.6, (5.25)–(5.26), pp. 121–122.
* I. Kortchemski, *random-trees-lean* v1.0.1,
  github.com/igor-kortchemski/random-trees-lean,
  `BGW/Skorokhod/CompleteMetricLimits.lean` (`TimeChange.secant_bounds_of_logSlope_le`,
  `TimeChange.logSlope_le_of_tendsto`, and `exists_timeChange_of_tendsto_bounded_logSlope`);
  `BGW/Skorokhod/CompleteMetricInterpolation.lean` (`TimeChange.logSlope_le_of_secant_bounds`);
  `BGW/Skorokhod/CompleteMetricCompleteness.lean` (`controlled_sequence_converges`).
-/
public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace OrderIso

/-- Time changes whose log-slopes tend to `0` converge at every fixed time. -/
theorem tendsto_apply_of_tendsto_logSlope {ι : Type*} {l : Filter ι}
    {clocks : ι → ℝ≥0 ≃o ℝ≥0} (hlog : Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0)) (s : ℝ≥0) :
    Tendsto (fun i ↦ clocks i s) l (𝓝 s) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem s hU
  filter_upwards [hlog.eventually_lt_const hc] with i hi
  exact hcU (clocks i) hi

/-- The inverses of time changes whose log-slopes tend to `0` converge at every fixed time. -/
theorem tendsto_symm_apply_of_tendsto_logSlope {ι : Type*} {l : Filter ι}
    {clocks : ι → ℝ≥0 ≃o ℝ≥0} (hlog : Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0)) (s : ℝ≥0) :
    Tendsto (fun i ↦ (clocks i).symm s) l (𝓝 s) := by
  have hsymm : Tendsto (fun i ↦ ((clocks i).symm).logSlope) l (𝓝 0) := by
    simpa only [OrderIso.logSlope_symm] using hlog
  exact OrderIso.tendsto_apply_of_tendsto_logSlope hsymm s

/-- Time changes of vanishing log-slope approach the identity uniformly on bounded intervals. -/
theorem tendsto_iSup_Iic_edist_of_tendsto_logSlope {ι : Type*} {l : Filter ι}
    {r : ι → ℝ≥0 ≃o ℝ≥0} (hr : Tendsto (fun i ↦ (r i).logSlope) l (𝓝 0)) (T : ℝ≥0) :
    Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (r i t) t) l (𝓝 0) := by
  have h : Tendsto (fun i ↦ ENNReal.ofReal (T * (Real.exp (r i).logSlope.toReal - 1)))
      l (𝓝 0) := by
    have hγ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hr
    simpa using ENNReal.tendsto_ofReal ((hγ.rexp.sub_const 1).const_mul (T : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hr.eventually_lt_const ENNReal.zero_lt_top] with i hi
  refine iSup₂_le fun t ht ↦ ?_
  rw [edist_dist, NNReal.dist_eq]
  exact ENNReal.ofReal_le_ofReal (((r i).abs_sub_le_mul_exp_logSlope hi.ne t).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ht)
      (sub_nonneg.2 (Real.one_le_exp ENNReal.toReal_nonneg))))

/-- Time changes whose log-slopes tend to `0` converge to the identity locally uniformly. -/
theorem tendstoLocallyUniformly_of_tendsto_logSlope {ι : Type*} {l : Filter ι}
    {r : ι → ℝ≥0 ≃o ℝ≥0} (hr : Tendsto (fun i ↦ (r i).logSlope) l (𝓝 0)) :
    TendstoLocallyUniformly (fun i ↦ ⇑(r i)) id l :=
  TauCeti.tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic fun T ↦
    TauCeti.tendstoUniformlyOn_iff_tendsto_iSup_edist.2
      (tendsto_iSup_Iic_edist_of_tendsto_logSlope hr T)

private theorem secant_bounds_of_logSlope_le_toReal {l : ℝ≥0 ≃o ℝ≥0} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hl : l.logSlope ≤ c) {s t : ℝ≥0} (hst : s < t) :
    Real.exp (-c.toReal) * ((t : ℝ) - s) ≤ (l t : ℝ) - l s ∧
      (l t : ℝ) - l s ≤ Real.exp c.toReal * ((t : ℝ) - s) := by
  have h := (logSlope_le_coe_iff (l := l) (r := c.toNNReal)).1 (by simpa [ENNReal.coe_toNNReal hc]
    using hl) s t hst
  simpa only [ENNReal.coe_toNNReal_eq_toReal] using h

private theorem secant_bounds_of_tendsto {ι : Type*} {F : Filter ι}
    {l : ι → ℝ≥0 ≃o ℝ≥0} {f : ℝ≥0 → ℝ≥0} (hlim : ∀ t, Tendsto (fun i ↦ l i t) F (𝓝 (f t)))
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hlog : ∃ᶠ i in F, (l i).logSlope ≤ c)
    {s t : ℝ≥0} (hst : s < t) :
    Real.exp (-c.toReal) * ((t : ℝ) - s) ≤ (f t : ℝ) - f s ∧
      (f t : ℝ) - f s ≤ Real.exp c.toReal * ((t : ℝ) - s) := by
  have hd := (NNReal.tendsto_coe.2 (hlim t)).sub (NNReal.tendsto_coe.2 (hlim s))
  have hb : ∃ᶠ i in F, Real.exp (-c.toReal) * ((t : ℝ) - s) ≤ (l i t : ℝ) - l i s ∧
      (l i t : ℝ) - l i s ≤ Real.exp c.toReal * ((t : ℝ) - s) :=
    hlog.mono fun i hi ↦ secant_bounds_of_logSlope_le_toReal hc hi hst
  exact ⟨ge_of_tendsto_of_frequently hd (hb.mono fun _ h ↦ h.1),
    le_of_tendsto_of_frequently hd (hb.mono fun _ h ↦ h.2)⟩

/-- If time changes converge pointwise and their log-slopes are frequently at most `c`, then the
limit time change also has log-slope at most `c`. -/
theorem logSlope_le_of_tendsto {ι : Type*} {F : Filter ι}
    {l : ι → ℝ≥0 ≃o ℝ≥0} {m : ℝ≥0 ≃o ℝ≥0} (hlim : ∀ t, Tendsto (fun i ↦ l i t) F (𝓝 (m t)))
    {c : ℝ≥0∞} (hlog : ∃ᶠ i in F, (l i).logSlope ≤ c) : m.logSlope ≤ c := by
  by_cases hc : c = ∞
  · simp [hc]
  rw [← ENNReal.coe_toNNReal hc, logSlope_le_coe_iff]
  intro s t hst
  simpa only [ENNReal.coe_toNNReal_eq_toReal] using
    (secant_bounds_of_tendsto (f := ⇑m) hlim hc hlog hst)

/-- A pointwise limit of time changes whose log-slopes are frequently bounded by a finite `c` is
itself a time change with log-slope at most `c`. -/
theorem exists_coe_eq_of_tendsto {ι : Type*} {F : Filter ι}
    {l : ι → ℝ≥0 ≃o ℝ≥0} {f : ℝ≥0 → ℝ≥0} (hlim : ∀ t, Tendsto (fun i ↦ l i t) F (𝓝 (f t)))
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hlog : ∃ᶠ i in F, (l i).logSlope ≤ c) :
    ∃ m : ℝ≥0 ≃o ℝ≥0, ⇑m = f ∧ m.logSlope ≤ c := by
  let : F.NeBot := (frequently_true_iff_neBot F).1 (hlog.mono fun _ _ ↦ trivial)
  have hsec (s t : ℝ≥0) (hst : s < t) := secant_bounds_of_tendsto hlim hc hlog hst
  have hfstrict : StrictMono f := fun s t hst ↦ by
    have h := (hsec s t hst).1
    have hp : 0 < Real.exp (-c.toReal) * ((t : ℝ) - s) :=
      mul_pos (Real.exp_pos _) (sub_pos.2 (by exact_mod_cast hst))
    exact NNReal.coe_lt_coe.1 (sub_pos.1 (hp.trans_le h))
  have hfcont : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul
      (K := Real.toNNReal (Real.exp c.toReal)) fun s t ↦ ?_).continuous
    wlog hst : s ≤ t generalizing s t with H
    · rw [dist_comm (f s) (f t), dist_comm s t]
      exact H t s (le_of_not_ge hst)
    rcases hst.eq_or_lt with rfl | hst
    · simp
    rw [NNReal.dist_eq, NNReal.dist_eq, Real.coe_toNNReal _ (Real.exp_pos _).le,
      abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast (hfstrict.monotone hst.le : f s ≤ f t))),
      abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast hst.le))]
    simp only [neg_sub]
    exact (hsec s t hst).2
  have hl0 (i : ι) : l i 0 = 0 := by simpa only [bot_eq_zero'] using (l i).map_bot
  have hf0 : f 0 = 0 := tendsto_nhds_unique (hlim 0) (by simpa only [hl0] using
    (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ≥0)) F (𝓝 0)))
  have hfsurj : Function.Surjective f := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, hf0⟩
    let a : ℝ≥0 := Real.toNNReal (Real.exp c.toReal * y)
    have haR : (0 : ℝ) < a := by
      simpa only [a, Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le y.coe_nonneg)] using
        mul_pos (Real.exp_pos c.toReal) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hy))
    have ha : 0 < a := NNReal.coe_pos.1 haR
    have hya : y ≤ f a := by
      have h := (hsec 0 a ha).1
      apply NNReal.coe_le_coe.1
      simpa only [hf0, NNReal.coe_zero, sub_zero, a,
        Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le y.coe_nonneg), Real.exp_neg,
        inv_mul_cancel_left₀ (Real.exp_ne_zero _)] using h
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 a hfcont ⟨by simp [hf0], hya⟩
    exact ⟨t, ht⟩
  let m := StrictMono.orderIsoOfSurjective f hfstrict hfsurj
  refine ⟨m, StrictMono.coe_orderIsoOfSurjective f hfstrict hfsurj, ?_⟩
  exact logSlope_le_of_tendsto (l := l) (m := m) (c := c) (fun t ↦ by
    simpa only [m, StrictMono.coe_orderIsoOfSurjective] using hlim t) hlog

private noncomputable def compFrom (l : ℕ → ℝ≥0 ≃o ℝ≥0) (k : ℕ) : ℕ → ℝ≥0 ≃o ℝ≥0
  | 0 => OrderIso.refl _
  | n + 1 => (compFrom l k n).trans (l (k + n))

private theorem compFrom_succ_eq_trans (l : ℕ → ℝ≥0 ≃o ℝ≥0) (k n : ℕ) :
    compFrom l k (n + 1) = (l k).trans (compFrom l (k + 1) n) := by
  induction n generalizing k with
  | zero => simp only [compFrom, OrderIso.refl_trans, OrderIso.trans_refl, Nat.add_zero]
  | succ n ih =>
    rw [compFrom, ih, compFrom]
    simp only [OrderIso.trans_assoc, Nat.add_assoc, Nat.add_comm 1 n]

private theorem tsum_tail_ne_top (l : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hl : ∑' n, (l n).logSlope ≠ ∞) (k : ℕ) : ∑' n, (l (k + n)).logSlope ≠ ∞ := by
  exact ne_top_of_le_ne_top hl
    (tsum_comp_le_tsum_of_injective (add_right_injective k) fun n ↦ (l n).logSlope)

private theorem logSlope_compFrom_le (l : ℕ → ℝ≥0 ≃o ℝ≥0) (k n : ℕ) :
    (compFrom l k n).logSlope ≤ ∑' j, (l (k + j)).logSlope := by
  suffices (compFrom l k n).logSlope ≤ ∑ j ∈ Finset.range n, (l (k + j)).logSlope from
    this.trans (sum_le_tsum _)
  induction n with
  | zero => simp [compFrom]
  | succ n ih =>
    calc
      (compFrom l k (n + 1)).logSlope ≤ (compFrom l k n).logSlope + (l (k + n)).logSlope :=
        logSlope_trans_le _ _
      _ ≤ ∑ j ∈ Finset.range n, (l (k + j)).logSlope + (l (k + n)).logSlope :=
        add_le_add_left ih (l (k + n)).logSlope
      _ = _ := by rw [Finset.sum_range_succ]

private theorem dist_compFrom_succ_le (l : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hl : ∑' n, (l n).logSlope ≠ ∞) (k n : ℕ) (t : ℝ≥0) :
    dist (compFrom l k n t : ℝ) (compFrom l k (n + 1) t : ℝ) ≤
      (t : ℝ) * Real.exp (∑' j, (l (k + j)).logSlope).toReal *
        (Real.exp (l (k + n)).logSlope.toReal - 1) := by
  have hn : (l (k + n)).logSlope ≠ ∞ := ne_top_of_tsum_ne_top hl _
  have hd := abs_sub_le_mul_exp_logSlope hn (compFrom l k n t)
  rw [Real.dist_eq, abs_sub_comm]
  calc
    |(compFrom l k (n + 1) t : ℝ) - compFrom l k n t| =
        |(l (k + n) (compFrom l k n t) : ℝ) - compFrom l k n t| := by
      rw [compFrom, OrderIso.trans_apply]
    _ ≤ (compFrom l k n t : ℝ) * (Real.exp (l (k + n)).logSlope.toReal - 1) := hd
    _ ≤ (Real.exp (∑' j, (l (k + j)).logSlope).toReal * t) *
        (Real.exp (l (k + n)).logSlope.toReal - 1) := mul_le_mul_of_nonneg_right
      (coe_le_exp_mul_of_logSlope_le (tsum_tail_ne_top l hl k) (logSlope_compFrom_le l k n) t)
      (sub_nonneg.2 (Real.one_le_exp_iff.2 ENNReal.toReal_nonneg))
    _ = (t : ℝ) * Real.exp (∑' j, (l (k + j)).logSlope).toReal *
        (Real.exp (l (k + n)).logSlope.toReal - 1) := by ring

private theorem exists_compFrom_limit (l : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hl : ∑' n, (l n).logSlope ≠ ∞) (k : ℕ) :
    ∃ f : ℝ≥0 → ℝ≥0, ∀ t, Tendsto (fun n ↦ compFrom l k n t) atTop (𝓝 (f t)) := by
  have hsummable : Summable fun n ↦ Real.exp (l (k + n)).logSlope.toReal - 1 := by
    have hs := ENNReal.summable_toReal (tsum_tail_ne_top l hl k)
    apply summable_of_isBigO_nat hs
    simpa only [Function.comp_def, Real.exp_zero, sub_zero] using
      (Real.hasDerivAt_exp 0).isBigO_sub.comp_tendsto hs.tendsto_atTop_zero
  choose f hf using fun t : ℝ≥0 ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (fun n ↦ dist_compFrom_succ_le l hl k n t)
      (hsummable.mul_left _))
  choose hnonneg hf using fun t ↦ NNReal.tendsto_coe'.1 (hf t)
  exact ⟨fun t ↦ ⟨f t, hnonneg t⟩, hf⟩

/-- A sequence of time changes with summable log-slopes has time changes `μ k` satisfying the
forward recurrence `μ k = (l k).trans (μ (k + 1))`. Each `(μ k).logSlope` is at most the
corresponding tail sum, and the log-slopes tend to zero. -/
theorem exists_eq_trans_of_tsum_logSlope_ne_top (l : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hl : ∑' n, (l n).logSlope ≠ ∞) :
    ∃ μ : ℕ → ℝ≥0 ≃o ℝ≥0, (∀ k, μ k = (l k).trans (μ (k + 1))) ∧
      (∀ k, (μ k).logSlope ≤ ∑' n, (l (k + n)).logSlope) ∧
      Tendsto (fun k ↦ (μ k).logSlope) atTop (𝓝 0) := by
  choose f hf using fun k ↦ exists_compFrom_limit l hl k
  choose μ hμ hμlog using fun k ↦ exists_coe_eq_of_tendsto (hf k)
    (tsum_tail_ne_top l hl k)
    (Eventually.of_forall fun n ↦ logSlope_compFrom_le l k n).frequently
  refine ⟨μ, ?_, hμlog, ?_⟩
  · intro k
    ext t
    rw [congrFun (hμ k) t, OrderIso.trans_apply, congrFun (hμ (k + 1)) (l k t)]
    apply tendsto_nhds_unique ((NNReal.tendsto_coe.2 (hf k t)).comp (tendsto_add_atTop_nat 1))
    have hlim := NNReal.tendsto_coe.2 (hf (k + 1) (l k t))
    simpa only [Function.comp_def, compFrom_succ_eq_trans, OrderIso.trans_apply] using hlim
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add (fun n ↦ (l n).logSlope) hl)
      (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall fun k ↦ by simpa only [Nat.add_comm] using hμlog k)

end OrderIso
