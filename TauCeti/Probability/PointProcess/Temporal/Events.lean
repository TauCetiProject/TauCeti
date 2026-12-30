/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
public import TauCeti.Probability.PointProcess.Temporal.Basic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.ZeroOne
import TauCeti.Probability.PointProcess.OccurrenceTime.Count
import TauCeti.Probability.PointProcess.OccurrenceTime.Stopping

/-!
# The events of a temporal point measure

The event times of a temporal point measure `N` on `ℝ≥0 × E` are the occurrence times
`T 0 ≤ T 1 ≤ ⋯` of its ground measure on `ℝ≥0`, with `T n = ∞` when there are at most `n` events.
They are positive, and only finitely many of them lie in a bounded interval. When `N` is
time-simple, that is, when no two events occur at the same time, the finite event times are
strictly increasing, the event at time `T n` has one mark `Z n`, and `N` is the sum of its events:

  `N = ∑ₙ δ_{(Tₙ, Zₙ)}`, over the indices with `T n < ∞`.

The marks may take values in any countably separated measurable space, in particular in a standard
Borel space. For such a space an integer-valued measure of mass one is a Dirac measure, which gives
the mark of each event.

The event times are stopping times of the internal history of the canonical process: `T n ≤ t`
says that the past up to time `t` has at least `n + 1` events.

## Main definitions

* `TauCeti.TemporalPointMeasure.eventTime N n`: the time `T n` of the event with index `n`,
  counted from `0` with multiplicity; it is `∞` if there is no such event.
* `TauCeti.TemporalPointMeasure.eventMark N n`: the mark of an event at time `T n`.

## Main results

* `TauCeti.TemporalPointMeasure.eventTime_le_iff`,
  `TauCeti.TemporalPointMeasure.eventTime_eq_top_iff`: `T n ≤ t` exactly when there are at least
  `n + 1` events up to time `t`, and `T n = ∞` exactly when there are at most `n` events.
* `TauCeti.TemporalPointMeasure.measurable_eventTime`: event times are measurable.
* `TauCeti.TemporalPointMeasure.monotone_eventTime`,
  `TauCeti.TemporalPointMeasure.eventTime_pos`,
  `TauCeti.TemporalPointMeasure.tendsto_eventTime_nhds_top`,
  `TauCeti.TemporalPointMeasure.finite_setOf_eventTime_le`: event times are nondecreasing and
  positive, tend to infinity, and are finite in number on every bounded interval.
* `TauCeti.TemporalPointMeasure.apply_singleton_prod_univ_ne_zero_iff_exists_eventTime`:
  the mass at time `t` is nonzero exactly when `t` is an event time.
* `TauCeti.TemporalPointMeasure.ae_exists_eq_eventTime`: almost every point of the temporal
  point measure has an event time as its first coordinate.
* `TauCeti.TemporalPointMeasure.IsTimeSimple.eventTime_lt`: the finite event times of a
  time-simple path are strictly increasing.
* `TauCeti.TemporalPointMeasure.IsTimeSimple.apply_eventTime_prod_univ`,
  `TauCeti.TemporalPointMeasure.IsTimeSimple.apply_singleton_eventTime_eventMark`: a time-simple
  path has mass one at each finite event time, and this mass sits at the mark of the event.
* `TauCeti.TemporalPointMeasure.apply_singleton_eventMark_ne_zero`,
  `TauCeti.TemporalPointMeasure.IsTimeSimple.eventMark_eq`: `eventMark N n` has positive mass at
  the event time if some mark has, and for a time-simple path it is the only such mark.
* `TauCeti.TemporalPointMeasure.IsTimeSimple.apply_eventTime_prod`: the mass of a time-simple path
  on `{T n} × B` is `1` or `0` according as `Z n ∈ B`.
* `TauCeti.TemporalPointMeasure.IsTimeSimple.eq_sum_dirac`: a time-simple path is the sum of its
  events.
* `TauCeti.TemporalPointMeasure.measurable_eventMark`: marks are measurable on all time-simple
  paths, including those with `T n = ∞`.
* `TauCeti.IsInternalHistory.isStoppingTime_eventTime`: event times are stopping times of the
  internal history.

## References

* P. Brémaud, *Point Process Calculus in Time and Space: An Introduction with Applications*,
  Springer, 2020, Theorem A.4.1, p. 535.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [MeasurableSpace E]

namespace TemporalPointMeasure

/-! ### Event times -/

/-- The **event time** `T n` of a temporal point measure: the time of the event with index `n`,
counted from `0` in the order of time and with multiplicity. It is `∞` if there are at most `n`
events. -/
def eventTime (N : TemporalPointMeasure E) (n : ℕ) : ℝ≥0∞ :=
  (N.toMarkedPointMeasure.ground : Measure ℝ≥0).occurrenceTime n

/-- Event times are the occurrence times of the ground measure. -/
theorem eventTime_def (N : TemporalPointMeasure E) (n : ℕ) :
    N.eventTime n = (N.toMarkedPointMeasure.ground : Measure ℝ≥0).occurrenceTime n :=
  (rfl)

/-- The event with index `n` has occurred by time `t` exactly when there are at least `n + 1`
events up to time `t`. -/
@[simp]
theorem eventTime_le_iff {N : TemporalPointMeasure E} {n : ℕ} {t : ℝ≥0} :
    N.eventTime n ≤ t ↔ (n + 1 : ℝ≥0∞) ≤ (N : Measure (ℝ≥0 × E)) (Iic t ×ˢ univ) := by
  rw [eventTime_def, Measure.occurrenceTime_le_iff,
    MarkedPointMeasure.ground_apply _ measurableSet_Iic, toMeasure_toMarkedPointMeasure]

/-- The event time `T n` is `∞` exactly when there are at most `n` events up to every time. -/
theorem eventTime_eq_top_iff {N : TemporalPointMeasure E} {n : ℕ} :
    N.eventTime n = ∞ ↔ ∀ t : ℝ≥0, (N : Measure (ℝ≥0 × E)) (Iic t ×ˢ univ) < n + 1 := by
  simp only [eventTime_def, Measure.occurrenceTime_eq_top_iff,
    MarkedPointMeasure.ground_apply _ measurableSet_Iic, toMeasure_toMarkedPointMeasure]

/-- Event times are measurable functions of the temporal point measure. -/
@[fun_prop]
theorem measurable_eventTime (n : ℕ) :
    Measurable fun N : TemporalPointMeasure E ↦ N.eventTime n := by
  simp only [eventTime_def, MarkedPointMeasure.toMeasure_ground, toMeasure_toMarkedPointMeasure,
    Measure.fst]
  exact (Measure.measurable_occurrenceTime n).comp
    ((Measure.measurable_map _ measurable_fst).comp measurable_toMeasure)

/-- Event times are nondecreasing. Events at the same time have equal event times. -/
theorem monotone_eventTime (N : TemporalPointMeasure E) : Monotone N.eventTime :=
  Measure.monotone_occurrenceTime _

/-- Event times are positive, since a temporal point measure has no event at time `0`. -/
theorem eventTime_pos (N : TemporalPointMeasure E) (n : ℕ) : 0 < N.eventTime n := by
  by_contra! h
  have h0 := eventTime_le_iff.1 (h.trans_eq ENNReal.coe_zero.symm)
  have hIic : Iic (0 : ℝ≥0) = {0} := Iic_bot
  rw [hIic, N.measure_zero_prod_univ] at h0
  simp at h0

/-- Event times do not accumulate at a finite time. For finitely many events the event times are
eventually `∞`. -/
theorem tendsto_eventTime_nhds_top (N : TemporalPointMeasure E) :
    Tendsto N.eventTime atTop (𝓝 ∞) :=
  Measure.tendsto_occurrenceTime_nhds_top _

/-- A temporal point measure has finitely many events up to any time `t`. -/
theorem finite_setOf_eventTime_le (N : TemporalPointMeasure E) (t : ℝ≥0) :
    {n | N.eventTime n ≤ t}.Finite := by
  have h := N.tendsto_eventTime_nhds_top.eventually (lt_mem_nhds (ENNReal.coe_lt_top (r := t)))
  rw [← Nat.cofinite_eq_atTop] at h
  simpa only [eventually_cofinite, not_lt] using h

/-- A temporal point measure has nonzero mass at time `t` exactly when `t` is an event time. -/
theorem apply_singleton_prod_univ_ne_zero_iff_exists_eventTime (N : TemporalPointMeasure E)
    {t : ℝ≥0} : (N : Measure (ℝ≥0 × E)) ({t} ×ˢ univ) ≠ 0 ↔ ∃ n, N.eventTime n = t := by
  simpa only [eventTime_def, MarkedPointMeasure.ground_apply _ (measurableSet_singleton t),
    toMeasure_toMarkedPointMeasure] using
    N.toMarkedPointMeasure.ground.isIntegerValued.apply_singleton_ne_zero_iff_exists_occurrenceTime
      (s := t)

/-- Almost every point has a finite event time as its first coordinate. -/
theorem ae_exists_eq_eventTime (N : TemporalPointMeasure E) :
    ∀ᵐ p ∂(N : Measure (ℝ≥0 × E)), ∃ n, (p.1 : ℝ≥0∞) = N.eventTime n := by
  have h : ∀ᵐ (t : ℝ≥0) ∂(N.toMarkedPointMeasure.ground : Measure ℝ≥0),
      ∃ n, (t : ℝ≥0∞) = N.eventTime n :=
    N.toMarkedPointMeasure.ground.isIntegerValued.ae_exists_eq_occurrenceTime
  rw [MarkedPointMeasure.toMeasure_ground, toMeasure_toMarkedPointMeasure, Measure.fst] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-! ### Marks -/

section Mark

variable [Nonempty E]

/-- The **mark** of the event with index `n`: a point `z` with positive mass at `(T n, z)`. A
time-simple path has at most one such point when singletons are measurable. In a countably
separated mark space, such a point exists for every finite event time of a time-simple path.
If there is no such point, in particular if `T n = ∞`, the value is a fixed default independent
of the path and index. -/
def eventMark (N : TemporalPointMeasure E) (n : ℕ) : E :=
  Classical.epsilon fun z ↦ (N : Measure (ℝ≥0 × E)) {((N.eventTime n).toNNReal, z)} ≠ 0

/-- The mark is chosen among the points with positive mass at the event time. -/
theorem eventMark_def (N : TemporalPointMeasure E) (n : ℕ) :
    N.eventMark n =
      Classical.epsilon fun z ↦ (N : Measure (ℝ≥0 × E)) {((N.eventTime n).toNNReal, z)} ≠ 0 :=
  (rfl)

/-- At an infinite event time the mark takes the fixed default value. -/
theorem eventMark_of_eventTime_eq_top {N : TemporalPointMeasure E} {n : ℕ}
    (hn : N.eventTime n = ∞) : N.eventMark n = Classical.epsilon fun _ : E ↦ False := by
  have hz (z : E) : (N : Measure (ℝ≥0 × E)) {((N.eventTime n).toNNReal, z)} = 0 :=
    measure_mono_null (by simp [hn]) N.measure_zero_prod_univ
  simp only [eventMark_def, hz, ne_eq, not_true_eq_false]

/-- Any two missing events have the same mark, even on different paths. -/
theorem eventMark_eq_of_eventTime_eq_top {N N' : TemporalPointMeasure E} {n m : ℕ}
    (hn : N.eventTime n = ∞) (hm : N'.eventTime m = ∞) : N.eventMark n = N'.eventMark m :=
  (eventMark_of_eventTime_eq_top hn).trans (eventMark_of_eventTime_eq_top hm).symm

/-- If some mark has positive mass at the event time `T n`, then so has `eventMark N n`. -/
theorem apply_singleton_eventMark_ne_zero {N : TemporalPointMeasure E} {n : ℕ} {z : E}
    (hz : (N : Measure (ℝ≥0 × E)) {((N.eventTime n).toNNReal, z)} ≠ 0) :
    (N : Measure (ℝ≥0 × E)) {((N.eventTime n).toNNReal, N.eventMark n)} ≠ 0 :=
  Classical.epsilon_spec (p := fun z ↦
    (N : Measure (ℝ≥0 × E)) {((N.eventTime n).toNNReal, z)} ≠ 0) ⟨z, hz⟩

end Mark

/-! ### Time-simple paths -/

namespace IsTimeSimple

variable {N : TemporalPointMeasure E} {m n : ℕ}

/-- The finite event times of a time-simple path are strictly increasing. -/
theorem eventTime_lt (hN : N.IsTimeSimple) (hmn : m < n) (hm : N.eventTime m ≠ ∞) :
    N.eventTime m < N.eventTime n := by
  have hs := isTimeSimple_iff_isSimple_ground.1 hN
  refine lt_of_lt_of_le ?_ (N.monotone_eventTime (Nat.succ_le_of_lt hmn))
  exact (PointMeasure.isIntegerValued _).occurrenceTime_lt_succ hm
    (PointMeasure.isSimple_def.1 hs _)

/-- A time-simple path has exactly one event at each finite event time. -/
theorem apply_eventTime_prod_univ (hN : N.IsTimeSimple) (hn : N.eventTime n ≠ ∞) :
    (N : Measure (ℝ≥0 × E)) ({(N.eventTime n).toNNReal} ×ˢ univ) = 1 := by
  refine le_antisymm (isTimeSimple_iff.1 hN _) ?_
  rw [← toMeasure_toMarkedPointMeasure, ← MarkedPointMeasure.ground_apply _
    (measurableSet_singleton _)]
  exact (PointMeasure.isIntegerValued _).one_le_apply_singleton_toNNReal_occurrenceTime hn

/-- The mark of an event of a time-simple path is the only point with positive mass at its time. -/
theorem eventMark_eq [MeasurableSingletonClass E] [Nonempty E] (hN : N.IsTimeSimple) {z : E}
    (hz : (N : Measure (ℝ≥0 × E)) {((N.eventTime n).toNNReal, z)} ≠ 0) : N.eventMark n = z := by
  by_contra hne
  set t := (N.eventTime n).toNNReal
  have hd : Disjoint ({(t, N.eventMark n)} : Set (ℝ≥0 × E)) {(t, z)} := by simp [hne]
  have h : (1 : ℝ≥0∞) + 1 ≤ 1 := calc
    _ ≤ (N : Measure (ℝ≥0 × E)) {(t, N.eventMark n)} + (N : Measure (ℝ≥0 × E)) {(t, z)} :=
      add_le_add (N.isIntegerValued.one_le_apply (apply_singleton_eventMark_ne_zero hz))
        (N.isIntegerValued.one_le_apply hz)
    _ = (N : Measure (ℝ≥0 × E)) ({(t, N.eventMark n)} ∪ {(t, z)}) :=
      (measure_union hd (measurableSet_singleton _)).symm
    _ ≤ 1 := (measure_mono (union_subset (by simp) (by simp))).trans (isTimeSimple_iff.1 hN t)
  norm_num at h

variable [MeasurableSpace.CountablySeparated E] [Nonempty E]

/-- The restriction of a time-simple path to a finite event time is the Dirac measure at the
event. -/
private theorem restrict_eventTime (hN : N.IsTimeSimple) (hn : N.eventTime n ≠ ∞) :
    (N : Measure (ℝ≥0 × E)).restrict ({(N.eventTime n).toNNReal} ×ˢ univ) =
      Measure.dirac ((N.eventTime n).toNNReal, N.eventMark n) := by
  set t := (N.eventTime n).toNNReal
  set μ := (N : Measure (ℝ≥0 × E)).restrict ({t} ×ˢ univ) with hμ
  have hcyl : MeasurableSet ({t} ×ˢ (univ : Set E)) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  have huniv : μ univ = 1 := by
    rw [hμ, Measure.restrict_apply_univ, hN.apply_eventTime_prod_univ hn]
  have : IsProbabilityMeasure μ := ⟨huniv⟩
  have : IsZeroOneMeasure μ := N.isIntegerValued.restrict.isZeroOneMeasure huniv.le
  -- the mark is almost surely constant, so the whole mass sits at one point
  obtain ⟨z, hz⟩ := MeasureTheory.IsZeroOneMeasure.exists_ae_eq_const
    (π := μ) measurable_snd.aemeasurable
  have : MeasurableSingletonClass E :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have hsub (w : E) : ({(t, w)} : Set (ℝ≥0 × E)) ⊆ {t} ×ˢ univ := by simp
  have hz1 : μ {(t, z)} = 1 := by
    refine (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).1 ?_
    filter_upwards [hz, ae_restrict_mem hcyl] with p hp hpt
    exact Prod.ext hpt.1 hp
  have hne : (N : Measure (ℝ≥0 × E)) {(t, z)} ≠ 0 := by
    rw [← Measure.restrict_eq_self _ (hsub z), ← hμ, hz1]
    exact one_ne_zero
  refine Measure.eq_dirac_of_measure_singleton_eq_one (le_antisymm prob_le_one ?_)
  refine N.isIntegerValued.restrict.one_le_apply ?_
  rw [Measure.restrict_eq_self _ (hsub _)]
  exact apply_singleton_eventMark_ne_zero hne

/-- A time-simple path has mass one at each of its events `(T n, Z n)` with `T n < ∞`. -/
theorem apply_singleton_eventTime_eventMark (hN : N.IsTimeSimple) (hn : N.eventTime n ≠ ∞) :
    (N : Measure (ℝ≥0 × E)) {((N.eventTime n).toNNReal, N.eventMark n)} = 1 := by
  have h := congrArg (· {((N.eventTime n).toNNReal, N.eventMark n)}) (hN.restrict_eventTime hn)
  simpa [Measure.restrict_eq_self] using h

/-- The mass of a time-simple path on `{T n} × B`, for `T n < ∞`, is `1` if the mark `Z n` lies in
`B` and `0` otherwise. -/
theorem apply_eventTime_prod (hN : N.IsTimeSimple) (hn : N.eventTime n ≠ ∞) (B : Set E) :
    (N : Measure (ℝ≥0 × E)) ({(N.eventTime n).toNNReal} ×ˢ B) = B.indicator 1 (N.eventMark n) := by
  have : MeasurableSingletonClass E :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have h := congrArg (· ({(N.eventTime n).toNNReal} ×ˢ B)) (hN.restrict_eventTime hn)
  simp only [Measure.restrict_apply' ((measurableSet_singleton _).prod MeasurableSet.univ),
    prod_inter_prod, inter_self, inter_univ, Measure.dirac_apply] at h
  rw [h]
  by_cases hz : N.eventMark n ∈ B <;> simp [hz]

/-- **A time-simple path is the sum of its events**: `N = ∑ₙ δ_{(Tₙ, Zₙ)}`, over the indices with
`T n < ∞`. -/
theorem eq_sum_dirac (hN : N.IsTimeSimple) :
    (N : Measure (ℝ≥0 × E)) = Measure.sum fun n ↦
      if N.eventTime n = ∞ then 0 else Measure.dirac ((N.eventTime n).toNNReal, N.eventMark n) := by
  -- the slices at the event times are disjoint and carry `N`
  let S (n : ℕ) : Set (ℝ≥0 × E) := {p | (p.1 : ℝ≥0∞) = N.eventTime n}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_eq_fun measurable_fst.coe_nnreal_ennreal measurable_const
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    refine (pairwise_disjoint_on S).2 fun m n hmn ↦ Set.disjoint_left.2 fun p hm hn ↦ ?_
    simp only [S, mem_ofPred_eq] at hm hn
    exact (hN.eventTime_lt hmn (hm ▸ ENNReal.coe_ne_top)).ne (hm.symm.trans hn)
  have hSN : (N : Measure (ℝ≥0 × E)).restrict (⋃ n, S n) = N :=
    Measure.restrict_eq_self_of_ae_mem (N.ae_exists_eq_eventTime.mono fun _ hp ↦ mem_iUnion.2 hp)
  rw [Measure.restrict_iUnion hSd hSm] at hSN
  refine hSN.symm.trans (congrArg Measure.sum ?_)
  funext n
  split_ifs with hn
  · have : S n = ∅ := by simp [S, hn, ofPred_false]
    rw [this, Measure.restrict_empty]
  · have : S n = {(N.eventTime n).toNNReal} ×ˢ univ := by
      ext p
      simp [S, ← ENNReal.coe_inj, ENNReal.coe_toNNReal hn]
    rw [this, hN.restrict_eventTime hn]

end IsTimeSimple

/-! ### Measurability of the marks -/

/-- The ground measure `A ↦ N (A ×ˢ B)` of the events with marks in `B`. -/
private def markGround (B : Set E) (N : TemporalPointMeasure E) : Measure ℝ≥0 :=
  ((N : Measure (ℝ≥0 × E)).restrict (univ ×ˢ B)).map Prod.fst

private theorem measurable_markGround {B : Set E} (hB : MeasurableSet B) :
    Measurable (markGround (E := E) B) :=
  (Measure.measurable_map _ measurable_fst).comp
    ((Measure.measurable_restrict (MeasurableSet.univ.prod hB)).comp measurable_toMeasure)

/-- The marked ground measure is a locally finite counting measure, below the ground measure. -/
private theorem isIntegerValued_markGround (B : Set E) (N : TemporalPointMeasure E) :
    (markGround B N).IsIntegerValued ∧ IsLocallyFiniteMeasure (markGround B N) := by
  refine ⟨N.isIntegerValued.restrict.map, Measure.isLocallyFiniteMeasure_of_le
    (μ := (N.toMarkedPointMeasure.ground : Measure ℝ≥0)) ?_⟩
  rw [MarkedPointMeasure.toMeasure_ground, toMeasure_toMarkedPointMeasure]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

variable [MeasurableSpace.CountablySeparated E] [Nonempty E]

/-- For measurable `B`, some measurable set of paths agrees with `{N | N.eventMark n ∈ B}`
on all time-simple paths, including those with `N.eventTime n = ∞`. -/
theorem exists_measurableSet_eventMark_mem (n : ℕ) {B : Set E} (hB : MeasurableSet B) :
    ∃ M : Set (TemporalPointMeasure E), MeasurableSet M ∧ ∀ N : TemporalPointMeasure E,
      N.IsTimeSimple → (N.eventMark n ∈ B ↔ N ∈ M) := by
  -- Test the default mark at infinity and look for an occurrence marked in B at finite times.
  let A := {N : TemporalPointMeasure E | N.eventTime n = ∞}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_eventTime n) measurable_const
  let z := Classical.epsilon fun _ : E ↦ False
  refine ⟨(A ∩ (fun _ ↦ z) ⁻¹' B) ∪
    (Aᶜ ∩ ⋃ m, {N | (markGround B N).occurrenceTime m = N.eventTime n}),
    (hA.inter (measurable_const hB)).union (hA.compl.inter (MeasurableSet.iUnion fun m ↦
      measurableSet_eq_fun ((Measure.measurable_occurrenceTime m).comp (measurable_markGround hB))
        (measurable_eventTime n))), fun N hN ↦ ?_⟩
  by_cases hn : N.eventTime n = ∞
  · simp [A, hn, eventMark_of_eventTime_eq_top hn, z]
  obtain ⟨hint, hloc⟩ := isIntegerValued_markGround B N
  have ht := hint.apply_singleton_ne_zero_iff_exists_occurrenceTime
    (s := (N.eventTime n).toNNReal)
  rw [markGround, Measure.map_fst_restrict_prod_apply _ _ _ (measurableSet_singleton _),
    inter_univ, hN.apply_eventTime_prod hn B,
    ENNReal.coe_toNNReal hn] at ht
  simpa [A, hn, markGround] using ht

/-- Each mark is measurable on the subtype of time-simple paths. -/
@[fun_prop]
theorem measurable_eventMark (n : ℕ) :
    Measurable fun N : {N : TemporalPointMeasure E // N.IsTimeSimple} ↦ N.val.eventMark n := by
  intro B hB
  obtain ⟨M, hM, h⟩ := exists_measurableSet_eventMark_mem n hB
  exact MeasurableSpace.measurableSet_comap.2 ⟨M, hM, Set.ext fun N ↦ (h N.val N.property).symm⟩

end TemporalPointMeasure

/-! ### Event times and the internal history -/

/-- **Event times are stopping times of the internal history.** Time-simplicity is not needed. -/
theorem IsInternalHistory.isStoppingTime_eventTime
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (TemporalPointMeasure E))}
    (h : IsInternalHistory 𝓕) (n : ℕ) :
    IsStoppingTime 𝓕 fun N : TemporalPointMeasure E ↦ N.eventTime n := by
  simp only [TemporalPointMeasure.eventTime_def]
  refine Adapted.isStoppingTime_occurrenceTime
    (N := fun N : TemporalPointMeasure E ↦ (N.toMarkedPointMeasure.ground : Measure ℝ≥0))
    (fun t ↦ ?_) (fun _ ↦ inferInstance) n
  simp only [MarkedPointMeasure.ground_apply _ measurableSet_Iic,
    TemporalPointMeasure.toMeasure_toMarkedPointMeasure]
  exact h.measurable_apply (measurableSet_Iic.prod MeasurableSet.univ) subset_rfl

end TauCeti
