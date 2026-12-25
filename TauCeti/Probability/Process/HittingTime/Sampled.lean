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

## Main declarations

* `TauCeti.sampledHit`: the first hit of a set along a finite set of times.
* `TauCeti.sampledHit_eq_coe_iff`: its finite values are the least sampling times at which the
  process lies in the set.
* `MeasureTheory.Adapted.isStoppingTime_sampledHit`: it is a stopping time.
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
  F.inf fun u ↦ if X u ω ∈ s then (u : WithTop ι) else ⊤

open scoped Classical in
theorem sampledHit_def (X : ι → Ω → E) (s : Set E) (F : Finset ι) (ω : Ω) :
    sampledHit X s F ω = F.inf fun u ↦ if X u ω ∈ s then (u : WithTop ι) else ⊤ :=
  (rfl)

/-- The sampled hit occurs by `t` exactly when the process lies in the set at some sampling time
which is at most `t`. -/
theorem sampledHit_le_iff : sampledHit X s F ω ≤ t ↔ ∃ u ∈ F, u ≤ t ∧ X u ω ∈ s := by
  rw [sampledHit_def, Finset.inf_le_iff (WithTop.coe_lt_top t)]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  split_ifs with hu <;> simp [hu]

/-- There is no sampled hit exactly when the process avoids the set at every sampling time. -/
@[simp]
theorem sampledHit_eq_top_iff : sampledHit X s F ω = ⊤ ↔ ∀ u ∈ F, X u ω ∉ s := by
  rw [sampledHit_def, Finset.inf_eq_top_iff]
  refine forall₂_congr fun u _ ↦ ?_
  split_ifs with hu <;> simp [hu]

/-- The sampled hit is the time `t` exactly when `t` is the least sampling time at which the process
lies in the set. -/
theorem sampledHit_eq_coe_iff :
    sampledHit X s F ω = t ↔ t ∈ F ∧ X t ω ∈ s ∧ ∀ u ∈ F, X u ω ∈ s → t ≤ u := by
  refine ⟨fun h ↦ ?_, fun ⟨htF, hts, hmin⟩ ↦
    le_antisymm (sampledHit_le_iff.2 ⟨t, htF, le_rfl, hts⟩) ?_⟩
  · have hmin (u : ι) (hu : u ∈ F) (hus : X u ω ∈ s) : t ≤ u :=
      WithTop.coe_le_coe.1 (h ▸ sampledHit_le_iff.2 ⟨u, hu, le_rfl, hus⟩)
    obtain ⟨u, hu, hut, hus⟩ := sampledHit_le_iff.1 h.le
    obtain rfl := hut.antisymm (hmin u hu hus)
    exact ⟨hu, hus, hmin⟩
  · refine le_of_not_gt fun h ↦ ?_
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    obtain ⟨u, hu, huv, hus⟩ := sampledHit_le_iff.1 hv.ge
    exact ((hmin u hu hus).trans huv).not_gt (WithTop.coe_lt_coe.1 (hv ▸ h))

/-- The sampled hit of a larger set comes no later. -/
theorem sampledHit_set_antitone (X : ι → Ω → E) (F : Finset ι) (ω : Ω) :
    Antitone fun s ↦ sampledHit X s F ω := fun s s' hs ↦ by
  simp only [sampledHit_def]
  refine Finset.inf_mono_fun fun u _ ↦ ?_
  split_ifs with hu' hu hu
  exacts [le_rfl, le_top, (hu' (hs hu)).elim, le_rfl]

/-- The sampled hit along more sampling times comes no later. -/
theorem sampledHit_finset_antitone (X : ι → Ω → E) (s : Set E) (ω : Ω) :
    Antitone fun F ↦ sampledHit X s F ω := fun F F' hF ↦ by
  simp only [sampledHit_def]
  exact Finset.inf_mono hF

/-- If all the sampling times are at least `a`, then the first hit after `a` precedes the sampled
hit. No path regularity or measurability is needed. -/
theorem hittingAfter_le_sampledHit {ι : Type*} [ConditionallyCompleteLinearOrder ι]
    {X : ι → Ω → E} {F : Finset ι} {a : ι} (ha : ∀ u ∈ F, a ≤ u) :
    Function.hittingAfter (X · ω) s a ≤ sampledHit X s F ω := by
  rw [sampledHit_def]
  refine Finset.le_inf fun u hu ↦ ?_
  split_ifs with hus
  · exact Function.hittingAfter_le_of_mem (ha u hu) hus
  · exact le_top

/-- The sampled hit takes finitely many values. -/
theorem finite_range_sampledHit (X : ι → Ω → E) (s : Set E) (F : Finset ι) :
    (range (sampledHit X s F)).Finite := by
  refine ((F.finite_toSet.image (WithTop.some : ι → WithTop ι)).insert ⊤).subset ?_
  rintro _ ⟨ω, rfl⟩
  cases h : sampledHit X s F ω with
  | top => exact mem_insert _ _
  | coe t => exact mem_insert_of_mem _ ⟨t, (sampledHit_eq_coe_iff.1 h).1, rfl⟩

section Measurable

variable [MeasurableSpace E]

/-- The first hit of a measurable set by an adapted process along finitely many times is a stopping
time, without path regularity and without assumptions on the filtration. -/
theorem _root_.MeasureTheory.Adapted.isStoppingTime_sampledHit {m : MeasurableSpace Ω}
    {ℱ : Filtration ι m} (hX : Adapted ℱ X) (hs : MeasurableSet s) (F : Finset ι) :
    IsStoppingTime ℱ (sampledHit X s F) := by
  intro t
  have h : {ω | sampledHit X s F ω ≤ t} = ⋃ u ∈ F, ⋃ (_ : u ≤ t), X u ⁻¹' s := by
    ext ω
    simp [sampledHit_le_iff, and_left_comm]
  rw [h]
  exact F.measurableSet_biUnion fun u _ ↦ .iUnion fun hut ↦ ℱ.mono hut _ (hX u hs)

/-- The first hit of a measurable set along finitely many times is measurable when the process is
measurable at each time. -/
theorem measurable_sampledHit {m : MeasurableSpace Ω} [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hX : ∀ t, Measurable (X t)) (hs : MeasurableSet s)
    (F : Finset ι) : Measurable (sampledHit X s F) :=
  (Adapted.isStoppingTime_sampledHit (ℱ := Filtration.const ι m le_rfl) hX hs F).measurable'

end Measurable

section Detection

variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E] {d : ℕ → ι}

/-- If a path is left-continuous at a time `t` at which it lies in an open set, then sampling along
sufficiently many terms of a dense sequence detects the open set no later than time `t`. The
sequence has to contain `t` if `t` is isolated on the left. -/
theorem _root_.DenseRange.eventually_sampledHit_image_range_le [DecidableEq ι]
    (hd : DenseRange d) (hiso : 𝓝[<] t = ⊥ → t ∈ range d)
    (hc : ContinuousWithinAt (X · ω) (Iio t) t) (hs : s ∈ 𝓝 (X t ω)) :
    ∀ᶠ n in atTop, sampledHit X s ((Finset.range n).image d) ω ≤ t := by
  obtain ⟨_, ⟨k, rfl⟩, hkt, hk⟩ : ∃ u ∈ range d, u ≤ t ∧ X u ω ∈ s :=
    Dense.exists_mem_Ici_apply_mem (ι := ιᵒᵈ) hd hiso hc hs
  filter_upwards [eventually_gt_atTop k] with n hn
  exact sampledHit_le_iff.2
    ⟨d k, Finset.mem_image_of_mem d (Finset.mem_range.2 hn), hkt, hk⟩

variable [SecondCountableTopology ι] [MeasurableSpace E] [OpensMeasurableSpace E]
  {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {σ : Ω → WithTop ι}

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
