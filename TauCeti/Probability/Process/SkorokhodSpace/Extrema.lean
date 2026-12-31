/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
public import TauCeti.Probability.Process.SkorokhodSpace.MaxJump

import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Limit
import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# J1 continuity of running suprema and largest jumps

The running-supremum operator on real càdlàg paths is continuous for the J1 topology, so the
continuous mapping theorem transfers J1 convergence in law to running suprema. The fixed-time
functionals are continuous at every path continuous at that time, the hypothesis of the
almost-everywhere form of the continuous mapping theorem.

The largest jump of a path also bounds how far J1 convergence to it is from uniform convergence:
on `[0, T]`, the uniform distance to the limit is asymptotically at most the largest jump of the
limit.

The largest jump and its continuity in the horizon are in `MaxJump`; the running supremum and the
continuity of the path `x.runningSup` are in `RunningSup`.

## Main declarations

* `TauCeti.Cadlag.continuous_runningSup`: J1-continuity of the running supremum.
* `TauCeti.Cadlag.measurable_runningSup₂`: joint measurability of the running supremum in the path
  and the time.
* `TauCeti.Cadlag.continuousAt_runningSup_apply`: continuity of the running supremum at a fixed
  time.
* `MeasureTheory.TendstoInDistribution.cadlag_eval_prodMk_runningSup`: joint convergence in law of
  the values and of the running suprema at finitely many times at which the limit is almost surely
  continuous.
* `MeasureTheory.TendstoInDistribution.cadlag_runningSup_apply`: convergence in law of the running
  supremum at a time at which the limit is almost surely continuous.
* `TauCeti.Cadlag.continuousAt_maxJump_apply`: continuity of the largest jump at a fixed time as
  a functional on paths.
* `MeasureTheory.TendstoInDistribution.cadlag_maxJump_apply`: convergence in law of the largest jump
  up to a time at which the limit is almost surely continuous.
* `TauCeti.Cadlag.eventually_nhds_forall_edist_lt`,
  `Filter.Tendsto.limsup_iSup_edist_le_maxJump`: the bound on the uniform distance, near a path and
  along a J1-convergent family.
* `TauCeti.Cadlag.upperSemicontinuous_maxJump_apply`, `TauCeti.Cadlag.measurable_maxJump`: at every
  path, the largest jump up to a fixed time is upper semicontinuous, so it is Borel.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Example 12.1,
  p. 125, whose route to J1-continuity of the largest jump is followed here.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Lemma 10.1, p. 148, for the bound on the uniform distance.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag


/-- The running-supremum operator is continuous for the J1 topology. -/
theorem continuous_runningSup : Continuous (runningSup : Cadlag ℝ → Cadlag ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt]
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1
    (tendsto_id : Tendsto (id : Cadlag ℝ → Cadlag ℝ) (𝓝 x) (𝓝 x))
  apply tendsto_iff_exists_logSlope.2
  refine ⟨clocks, hlog, fun T ↦ ?_⟩
  refine tendsto_nhds_bot_mono' (hstate T) fun y ↦ ?_
  apply iSup₂_le
  intro t ht
  rw [← runningSup_timeChange_apply]
  exact (edist_runningSup_le (timeChange y (clocks y)) x t).trans
    (iSup₂_le fun s (hs : s ≤ t) ↦ le_iSup₂_of_le s (hs.trans ht)
      (by rw [timeChange_apply, id_eq]))

/-- The running supremum is jointly Borel in the path and the time. -/
theorem measurable_runningSup₂ : Measurable fun p : Cadlag ℝ × ℝ≥0 ↦ p.1.runningSup p.2 :=
  measurable_eval₂.comp ((continuous_runningSup.measurable.comp measurable_fst).prodMk
    measurable_snd)

/-- Evaluation of the running supremum at `t` is J1-continuous at every path continuous at
`t`. -/
theorem continuousAt_runningSup_apply {x : Cadlag ℝ} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag ℝ ↦ y.runningSup t) x := by
  have heval : ContinuousAt (fun z : Cadlag ℝ ↦ z t) x.runningSup :=
    continuousAt_eval_iff.2 (continuousAt_runningSup hx)
  simpa only [Function.comp_def] using heval.comp continuous_runningSup.continuousAt

/-- If random càdlàg paths converge in law for the J1 topology, then so do their values jointly with
the values of their running suprema, at any finite set of times at which the limit is almost surely
continuous. -/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlag_eval_prodMk_runningSup {ι Ω' : Type*}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {l : Filter ι} {X : ∀ i, Ω i → Cadlag ℝ}
    {Z : Ω' → Cadlag ℝ} (h : TendstoInDistribution X l Z μ μ') {J : Finset ℝ≥0}
    (hJ : ∀ t ∈ J, ∀ᵐ ω ∂μ', ContinuousAt (Z ω) t) :
    TendstoInDistribution (fun i ω (t : J) ↦ (X i ω t, (X i ω).runningSup t)) l
      (fun ω (t : J) ↦ (Z ω t, (Z ω).runningSup t)) μ μ' := by
  refine h.comp_of_ae_continuousAt (g := fun x (t : J) ↦ (x t, x.runningSup t))
    (fun _ ↦ (Measurable.of_eval fun t ↦ (measurable_eval _).prodMk
      ((measurable_eval _).comp continuous_runningSup.measurable)).aemeasurable) ?_
  have hZ : ∀ᵐ x : Cadlag ℝ ∂μ'.map Z, ∀ t : J, ContinuousAt x (t : ℝ≥0) := ae_all_iff.2 fun t ↦
    (ae_map_iff h.aemeasurable_limit (measurableSet_setOf_continuousAt _)).2 (hJ t t.property)
  exact hZ.mono fun x hx ↦ continuousAt_pi.2 fun t ↦
    (continuousAt_eval_iff.2 (hx t)).prodMk (continuousAt_runningSup_apply (hx t))

/-- If random càdlàg paths converge in law for the J1 topology, their running suprema at time `t`
converge in law, provided that the limit is almost surely continuous at `t`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlag_runningSup_apply {ι Ω' : Type*}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {l : Filter ι} {X : ∀ i, Ω i → Cadlag ℝ}
    {Z : Ω' → Cadlag ℝ} (h : TendstoInDistribution X l Z μ μ') {t : ℝ≥0}
    (hZ : ∀ᵐ ω ∂μ', ContinuousAt (Z ω) t) :
    TendstoInDistribution (fun i ω ↦ (X i ω).runningSup t) l (fun ω ↦ (Z ω).runningSup t)
      μ μ' := by
  simpa only [Function.comp_def] using
    (h.cadlag_eval_prodMk_runningSup (J := {t}) (by simpa using hZ)).continuous_comp
      (g := fun p ↦ (p ⟨t, Finset.mem_singleton_self t⟩).2) (by fun_prop)

/-- The largest jump up to `t` is J1-continuous at every path continuous at `t`. -/
theorem continuousAt_maxJump_apply {E : Type*} [PseudoMetricSpace E]
    {x : Cadlag E} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag E ↦ y.maxJump t) x := by
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1
    (tendsto_id : Tendsto (id : Cadlag E → Cadlag E) (𝓝 x) (𝓝 x))
  have hclock : Tendsto (fun y : Cadlag E ↦ (clocks y).symm t) (𝓝 x) (𝓝 t) :=
    OrderIso.tendsto_symm_apply_of_tendsto_logSlope hlog t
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
    rw [timeChange_apply]
    exact (edist_lt_ofReal.mp hd).le
  have hfirst := dist_maxJump_le hpoint
  rw [maxJump_timeChange, OrderIso.apply_symm_apply] at hfirst
  calc dist (y.maxJump t) (x.maxJump t)
      ≤ dist (y.maxJump t) (x.maxJump ((clocks y).symm t)) +
        dist (x.maxJump ((clocks y).symm t)) (x.maxJump t) := dist_triangle _ _ _
    _ < 2 * (ε / 4) + ε / 2 := add_lt_add_of_le_of_lt hfirst hy
    _ = ε := by ring

/-- If `c` exceeds the largest jump of `y` on `[0, T]`, then every path close enough to `y` in the
J1 topology is within `c` of `y` uniformly on `[0, T]`. -/
theorem eventually_nhds_forall_edist_lt {E : Type*} [PseudoMetricSpace E]
    {y : Cadlag E} {T : ℝ≥0} {c : ℝ≥0∞} (hc : ENNReal.ofReal (y.maxJump T) < c) :
    ∀ᶠ x : Cadlag E in 𝓝 y, ∀ t ≤ T, edist (x t) (y t) < c :=
  (Icc_bot (a := T) ▸ isCompact_Icc : IsCompact (Iic T)).eventually_forall_of_forall_eventually
    fun t ht ↦ eventually_nhds_edist_apply_lt <| by
      rw [edist_dist, ← jumpSize_eq_dist]
      exact (ENNReal.ofReal_le_ofReal (y.le_maxJump ht)).trans_lt hc

/-- **Uniform distance along a J1-convergent family** (Ethier–Kurtz, Lemma 10.1). If `x i → y` in
the J1 topology, the uniform distance between `x i` and `y` on `[0, T]` is asymptotically at most
the largest jump of `y` on `[0, T]`. -/
theorem _root_.Filter.Tendsto.limsup_iSup_edist_le_maxJump {E ι : Type*}
    [PseudoMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}
    (hx : Tendsto x l (𝓝 y)) (T : ℝ≥0) :
    limsup (fun i ↦ ⨆ t ∈ Iic T, edist (x i t) (y t)) l ≤ ENNReal.ofReal (y.maxJump T) :=
  le_of_forall_gt_imp_ge_of_dense fun _ hc ↦ limsup_le_of_le (h :=
    (hx.eventually (eventually_nhds_forall_edist_lt hc)).mono fun _ hi ↦
      iSup₂_le fun t ht ↦ (hi t ht).le)

/-- The largest jump up to `T` is an upper semicontinuous function of the path for the J1 topology,
even at paths that jump at `T`. -/
theorem upperSemicontinuous_maxJump_apply {E : Type*} [PseudoMetricSpace E] (T : ℝ≥0) :
    UpperSemicontinuous fun x : Cadlag E ↦ x.maxJump T := by
  intro x a ha
  -- Right-continuity in the horizon gives a continuity time `s > T` of `x` with
  -- `x.maxJump s < a`, and the largest jump up to `s` is continuous at `x`.
  obtain ⟨b, hTb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((x.isRightContinuous_maxJump T).tendsto.eventually_lt_const ha)
  obtain ⟨s, hs, hTs, hsb⟩ := x.dense_setOf_continuousAt.exists_between hTb
  filter_upwards [(continuousAt_maxJump_apply hs).eventually_lt_const (hb ⟨hTs, hsb⟩)] with y hy
  exact (y.monotone_maxJump hTs.le).trans_lt hy

/-- The largest jump up to a fixed time is Borel measurable for the J1 topology. -/
theorem measurable_maxJump {E : Type*} [PseudoMetricSpace E] (T : ℝ≥0) :
    Measurable fun x : Cadlag E ↦ x.maxJump T :=
  (upperSemicontinuous_maxJump_apply T).measurable

/-- If random càdlàg paths converge in law for the J1 topology, their largest jumps up to time `t`
converge in law, provided that the limit is almost surely continuous at `t`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlag_maxJump_apply {E ι Ω' : Type*}
    [PseudoMetricSpace E] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'}
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι} {X : ∀ i, Ω i → Cadlag E}
    {Z : Ω' → Cadlag E} (h : TendstoInDistribution X l Z μ μ') {t : ℝ≥0}
    (hZ : ∀ᵐ ω ∂μ', ContinuousAt (Z ω) t) :
    TendstoInDistribution (fun i ω ↦ (X i ω).maxJump t) l (fun ω ↦ (Z ω).maxJump t) μ μ' := by
  refine h.comp_of_ae_continuousAt (g := fun x ↦ x.maxJump t)
    (fun _ ↦ (measurable_maxJump t).aemeasurable) ?_
  exact (ae_map_iff h.aemeasurable_limit (measurableSet_of_continuousAt _)).2
    (hZ.mono fun _ ↦ continuousAt_maxJump_apply)

end TauCeti.Cadlag
