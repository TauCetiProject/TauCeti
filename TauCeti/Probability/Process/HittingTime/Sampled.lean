/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.LeftRight

/-!
# Hits of a set along finitely many sampling times

`TauCeti.sampledHit X s F` is the first time of the finite set `F` at which the process `X` lies in
`s`. Whatever the filtration and the paths, it is a stopping time with finite range as soon as `X`
is adapted and `s` is measurable. The time index is any linear order.

If a left-continuous path lies at time `t` in an open set, then sampling along sufficiently many
points of a dense sequence of times detects the open set no later than time `t`, provided that the
sequence contains the times isolated on the left: those are the least element, if there is one, and
the times covering another time, at which left continuity gives no information. In a
second-countable order with the order topology there are countably many of them. Consequently, for a
process with almost surely left-continuous paths which almost surely lies in the open set at every
finite value of a random time `σ`, the probability that the sampled hit comes after `σ` tends to
zero. One can then select a finite sampling set for each of countably many open sets so that these
probabilities are summable. The time `σ` need not be a stopping time. This is useful for
constructing localizing sequences on a raw filtration, for processes whose paths are regular only
almost surely.

On a densely ordered index, a continuous path starting at or below a level stays at or below it when
stopped at the sampled hit of a lower level, for sufficiently many sampling times.

## Main declarations

* `TauCeti.sampledHit`: the first hit of a set along a finite set of times.
* `TauCeti.sampledHit_eq_coe_iff`: its finite values are the least sampling times at which the
  process lies in the set.
* `MeasureTheory.Adapted.isStoppingTime_sampledHit`: it is a stopping time.
* `DenseRange.eventually_forall_stoppedProcess_sampledHit_le`: for `b < c`, a continuous path
  starting at or below `c` and stopped at the sampled hit of `(b, ∞)` stays at or below `c`, along
  sufficiently many terms of a dense sequence containing the times isolated on the left.
* `MeasureTheory.Adapted.exists_isStoppingTime_rightCont_ae_eq_hittingAfter`: for an adapted process
  on a second-countable, conditionally complete time axis with a least element, for which membership
  in a measurable set `s` is almost surely right-continuous in time, the first hit of `s` after a
  time `a` agrees almost surely with a stopping time for the right-continuous hull of the
  filtration.
* `TauCeti.exists_tsum_measure_lt_sampledHit_ne_top`: finite sampling sets for which the
  probabilities of hitting later than a given random time have a finite sum.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §§2 and 5.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] {X : ι → Ω → E} {s : Set E} {F : Finset ι} {t : ι} {ω : Ω}

open scoped Classical in
/-- The first time of the finite set `F` at which the process `X` lies in `s`, with value `⊤` if
there is none. -/
def sampledHit (X : ι → Ω → E) (s : Set E) (F : Finset ι) (ω : Ω) : WithTop ι :=
  ({u ∈ F | X u ω ∈ s} : Finset ι).min

open scoped Classical in
theorem sampledHit_def (X : ι → Ω → E) (s : Set E) (F : Finset ι) (ω : Ω) :
    sampledHit X s F ω = ({u ∈ F | X u ω ∈ s} : Finset ι).min :=
  (rfl)

/-- The sampled hit occurs by `t` exactly when the process lies in the set at some sampling time
which is at most `t`. -/
theorem sampledHit_le_iff : sampledHit X s F ω ≤ t ↔ ∃ u ∈ F, u ≤ t ∧ X u ω ∈ s := by
  simp [sampledHit_def, Finset.min_eq_inf_withTop, Finset.inf_le_iff (WithTop.coe_lt_top t),
    and_assoc, and_comm (a := X _ ω ∈ s)]

/-- The sampled hit comes after `t` exactly when the process avoids the set at every sampling time
which is at most `t`. -/
theorem lt_sampledHit_iff : t < sampledHit X s F ω ↔ ∀ u ∈ F, u ≤ t → X u ω ∉ s := by
  simp [← not_le, sampledHit_le_iff]

/-- There is no sampled hit exactly when the process avoids the set at every sampling time. -/
@[simp]
theorem sampledHit_eq_top_iff : sampledHit X s F ω = ⊤ ↔ ∀ u ∈ F, X u ω ∉ s := by
  classical
  rw [sampledHit_def, Finset.min_eq_top, Finset.filter_eq_empty_iff]

/-- The sampled hit is the time `t` exactly when `t` is the least sampling time at which the process
lies in the set. -/
theorem sampledHit_eq_coe_iff :
    sampledHit X s F ω = t ↔ t ∈ F ∧ X t ω ∈ s ∧ ∀ u ∈ F, X u ω ∈ s → t ≤ u := by
  classical
  rw [sampledHit_def]
  refine ⟨fun h ↦ ?_, fun ⟨htF, hts, hmin⟩ ↦ ?_⟩
  · obtain ⟨htF, hts⟩ := Finset.mem_filter.1 (Finset.mem_of_min h)
    exact ⟨htF, hts, fun u hu hus ↦ Finset.min_le_of_eq (Finset.mem_filter.2 ⟨hu, hus⟩) h⟩
  · refine (Finset.min_le (Finset.mem_filter.2 ⟨htF, hts⟩)).antisymm (Finset.le_min fun u hu ↦ ?_)
    obtain ⟨huF, hus⟩ := Finset.mem_filter.1 hu
    exact WithTop.coe_le_coe.2 (hmin u huF hus)

/-- The sampled hit of a larger set comes no later. -/
theorem sampledHit_set_antitone (X : ι → Ω → E) (F : Finset ι) (ω : Ω) :
    Antitone fun s ↦ sampledHit X s F ω := fun s s' hs ↦ by
  classical
  simp only [sampledHit_def]
  exact Finset.min_mono (Finset.monotone_filter_right F fun _ _ hu ↦ hs hu)

/-- The sampled hit along more sampling times comes no later. -/
theorem sampledHit_finset_antitone (X : ι → Ω → E) (s : Set E) (ω : Ω) :
    Antitone fun F ↦ sampledHit X s F ω := fun F F' hF ↦ by
  classical
  simp only [sampledHit_def]
  exact Finset.min_mono (Finset.filter_subset_filter _ hF)

/-- If all the sampling times are at least `a`, then the first hit after `a` precedes the sampled
hit. No path regularity or measurability is needed. -/
theorem hittingAfter_le_sampledHit {ι : Type*} [ConditionallyCompleteLinearOrder ι]
    {X : ι → Ω → E} {F : Finset ι} {a : ι} (ha : ∀ u ∈ F, a ≤ u) :
    Function.hittingAfter (X · ω) s a ≤ sampledHit X s F ω := by
  classical
  rw [sampledHit_def]
  refine Finset.le_min fun u hu ↦ ?_
  obtain ⟨huF, hus⟩ := Finset.mem_filter.1 hu
  exact Function.hittingAfter_le_of_mem (ha u huF) hus

/-- The sampled hit takes finitely many values. -/
theorem finite_range_sampledHit (X : ι → Ω → E) (s : Set E) (F : Finset ι) :
    (range (sampledHit X s F)).Finite := by
  classical
  refine (F.powerset.finite_toSet.image Finset.min).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), (sampledHit_def X s F ω).symm⟩

section Measurable

variable [MeasurableSpace E]

/-- The first hit of a measurable set by an adapted process along finitely many times is a stopping
time, without path regularity and without assumptions on the filtration. -/
theorem _root_.MeasureTheory.Adapted.isStoppingTime_sampledHit {m : MeasurableSpace Ω}
    {ℱ : Filtration ι m} (hX : Adapted ℱ X) (hs : MeasurableSet s) (F : Finset ι) :
    IsStoppingTime ℱ (sampledHit X s F) := by
  classical
  rw [funext (sampledHit_def X s F)]
  exact F.isStoppingTime_min_filter (S := fun u ↦ X u ⁻¹' s) fun u _ ↦ hX u hs

/-- The first hit of a measurable set along finitely many times is measurable when the process is
measurable at each time. -/
theorem measurable_sampledHit {m : MeasurableSpace Ω} [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hX : ∀ t, Measurable (X t)) (hs : MeasurableSet s)
    (F : Finset ι) : Measurable (sampledHit X s F) :=
  (Adapted.isStoppingTime_sampledHit (ℱ := Filtration.const ι m le_rfl) hX hs F).measurable'

end Measurable

section Detection

variable [TopologicalSpace ι] [TopologicalSpace E] {d : ℕ → ι}

/-- If a path is left-continuous at a time `t` at which it lies in an open set, then sampling along
sufficiently many terms of a dense sequence detects the open set no later than time `t`. The
sequence has to contain `t` if `t` is isolated on the left. The topology of the time index only
needs to have closed upper rays. -/
theorem _root_.DenseRange.eventually_sampledHit_image_range_le [ClosedIciTopology ι] [DecidableEq ι]
    (hd : DenseRange d) (hiso : 𝓝[<] t = ⊥ → t ∈ range d)
    (hc : ContinuousWithinAt (X · ω) (Iio t) t) (hs : s ∈ 𝓝 (X t ω)) :
    ∀ᶠ n in atTop, sampledHit X s ((Finset.range n).image d) ω ≤ t := by
  obtain ⟨_, ⟨k, rfl⟩, hkt, hk⟩ : ∃ u ∈ range d, u ≤ t ∧ X u ω ∈ s :=
    Dense.exists_mem_Ici_apply_mem (ι := ιᵒᵈ) hd hiso hc hs
  filter_upwards [eventually_gt_atTop k] with n hn
  exact sampledHit_le_iff.2
    ⟨d k, Finset.mem_image_of_mem d (Finset.mem_range.2 hn), hkt, hk⟩

/-- **Overshoot of sampled detection.** Let `b < c`, and consider a continuous path starting at or
below `c`. Stopped at the first of finitely many sampling times at which it exceeds `b`, it stays at
or below `c` at all times simultaneously, if the sampling times are sufficiently many terms of a
dense sequence containing the times isolated on the left. -/
theorem _root_.DenseRange.eventually_forall_stoppedProcess_sampledHit_le {ι β : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [DenselyOrdered ι] [TopologicalSpace ι]
    [OrderTopology ι] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    {X : ι → Ω → β} {d : ℕ → ι} {b c : β} (hd : DenseRange d)
    (hiso : ∀ t, 𝓝[<] t = ⊥ → t ∈ range d) (hX : Continuous (X · ω)) (h0 : X ⊥ ω ≤ c)
    (hbc : b < c) :
    ∀ᶠ n in atTop, ∀ t,
      stoppedProcess X (sampledHit X (Ioi b) ((Finset.range n).image d)) t ω ≤ c := by
  -- the level `b` is detected no later than the first time at which the path is at least `c`
  have hτ : ∀ᶠ n in atTop, sampledHit X (Ioi b) ((Finset.range n).image d) ω ≤
      Function.hittingAfter (X · ω) (Ici c) ⊥ := by
    by_cases hfin : Function.hittingAfter (X · ω) (Ici c) ⊥ = ⊤
    · simp [hfin]
    · obtain ⟨s, hs, -, hcs⟩ :=
        isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous hX.isRightContinuous hfin
      rw [hs]
      exact hd.eventually_sampledHit_image_range_le (hiso s) hX.continuousWithinAt
        (Ioi_mem_nhds (hbc.trans_le hcs))
  filter_upwards [hτ] with n hn
  exact stoppedProcess_mem (s := Iic c) fun t ht ↦
    hX.le_of_le_hittingAfter_Ici bot_le h0 (ht.trans hn)

omit [TopologicalSpace E] in
/-- **Hitting times of open sets are almost surely stopping times.** Let `X` be an adapted process
on a second-countable, conditionally complete time axis with a least element, and `s` a measurable
set such that, for almost every path, membership of `X t` in `s` is a right-continuous function of
`t`: a path which lies in `s` at time `t` stays there for a while. This holds if `s` is open and
almost every path is right-continuous. Then the first hit of `s` after a time `a` agrees almost
surely with a stopping time for the right-continuous hull of the filtration. No null sets have to be
added to the filtration. -/
theorem _root_.MeasureTheory.Adapted.exists_isStoppingTime_rightCont_ae_eq_hittingAfter
    {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] {X : ι → Ω → E} [MeasurableSpace E] {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ι m} (hX : Adapted ℱ X) (hs : MeasurableSet s)
    (h : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω ∈ s) (a : ι) :
    ∃ τ : Ω → WithTop ι, IsStoppingTime ℱ.rightCont τ ∧
      ∀ᵐ ω ∂P, τ ω = Function.hittingAfter (X · ω) s a := by
  classical
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have : Countable D := hDc.to_subtype
  refine ⟨_, .iInf' fun k : D ↦ (hX.isStoppingTime_sampledHit hs
    (if a ≤ k then {(k : ι)} else ∅)).mono_filtration ℱ.le_rightCont, h.mono fun ω hω ↦ ?_⟩
  -- membership in `s` is a right-continuous path of propositions, which hits the open set `{True}`
  have key := hω.hittingAfter_eq_iInf_of_isOpen isOpen_singleton_true hD.denseRange_subtypeVal
    (by simpa only [Subtype.range_coe] using hiso) a
  simp only [Function.hittingAfter_def, Set.mem_singleton_iff, eq_iff_iff, iff_true] at key ⊢
  rw [key]
  refine iInf_congr fun k ↦ ?_
  by_cases ha : a ≤ (k : ι) <;> by_cases hk : X k ω ∈ s <;>
    simp [sampledHit_def, ha, hk, Finset.filter_singleton]

variable [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace E]
  [OpensMeasurableSpace E] {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {σ : Ω → WithTop ι}

/-- Let `X` be a process with almost surely left-continuous paths which almost surely lies in the
open set `s` at time `σ` whenever `σ` is finite. Then the probability that the first hit of `s`
along the first `n` terms of a dense sequence of times containing the times isolated on the left
comes after `σ` tends to zero. An infinite value of `σ` never counts as a miss. -/
theorem tendsto_measure_lt_sampledHit_image_range [DecidableEq ι] (hX : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, IsLeftContinuous (X · ω)) (hσ : Measurable σ) (hs : IsOpen s)
    (hσs : ∀ᵐ ω ∂P, ∀ t : ι, σ ω = t → X t ω ∈ s) (hd : DenseRange d)
    (hiso : ∀ t, 𝓝[<] t = ⊥ → t ∈ range d) :
    Tendsto (fun n ↦ P {ω | σ ω < sampledHit X s ((Finset.range n).image d) ω}) atTop (𝓝 0) := by
  have h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ω ∈ {ω | σ ω < sampledHit X s ((Finset.range n).image d) ω} ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [hc, hσs] with ω hω hωs
    cases ht : σ ω with
    | top => simp
    | coe t =>
      filter_upwards [hd.eventually_sampledHit_image_range_le (hiso t) (hω t)
        (hs.mem_nhds (hωs t ht))] with n hn
      simpa [ht] using hn
  simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty
    (fun n ↦ measurableSet_lt hσ (measurable_sampledHit hX hs.measurableSet _)) h

/-- Let `X` be a process with almost surely left-continuous paths which almost surely lies in each
of the open sets `U j` at time `σ` whenever `σ` is finite. Then there are finite sets `F j` of times
such that the probabilities that the first hit of `U j` along `F j` comes after `σ` have a finite
sum. In particular, the Borel–Cantelli lemma applies to these events. -/
theorem exists_tsum_measure_lt_sampledHit_ne_top (hX : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, IsLeftContinuous (X · ω)) (hσ : Measurable σ) {U : ℕ → Set E}
    (hU : ∀ j, IsOpen (U j)) (hσU : ∀ j, ∀ᵐ ω ∂P, ∀ t : ι, σ ω = t → X t ω ∈ U j) :
    ∃ F : ℕ → Finset ι, ∑' j, P {ω | σ ω < sampledHit X (U j) (F j) ω} ≠ ∞ := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨fun _ ↦ ∅, ?_⟩
    have h (ω : Ω) : σ ω = ⊤ := by
      cases h : σ ω with
      | top => rfl
      | coe t => exact isEmptyElim t
    simp [h]
  obtain ⟨D, hDc, hD, hiso⟩ :=
    TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ιᵒᵈ
  obtain ⟨d, rfl⟩ := hDc.exists_eq_range hD.nonempty
  have hmiss (j : ℕ) : ∃ n, P {ω | σ ω < sampledHit X (U j) ((Finset.range n).image d) ω} ≤
      (2⁻¹ : ℝ≥0∞) ^ j :=
    ((tendsto_measure_lt_sampledHit_image_range hX hc hσ (hU j) (hσU j) hD
      hiso).eventually_le_const (by simp [pos_iff_ne_zero])).exists
  choose n hn using hmiss
  refine ⟨fun j ↦ (Finset.range (n j)).image d, ne_top_of_le_ne_top ?_ (tsum_le_tsum hn)⟩
  simp

end Detection

end TauCeti
