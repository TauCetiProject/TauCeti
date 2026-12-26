/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping

import TauCeti.Topology.Order.WithTop

/-!
# The filtration of the events known at stopping times

For stopping times `τ k` of a filtration `ℱ` that are nondecreasing in `k`, the σ-algebras of the
events known at `τ k` form a filtration indexed by `k`. In a time change of stochastic processes,
`τ k` is the time at which a clock exceeds the level `k`, and this is the filtration of the
time-changed process.

If `ℱ` is right-continuous and the times `τ k` are right-continuous in `k`, then the new filtration
is right-continuous.

## Main definitions

* `MeasureTheory.Filtration.ofStoppingTimes`: the filtration of the events known at the times `τ k`.

## Main results

* `MeasureTheory.Filtration.isRightContinuous_ofStoppingTimes`: its right continuity.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter V, §1.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {Ω ι κ : Type*} {m : MeasurableSpace Ω}

namespace Filtration

section Preorder

variable [Preorder ι] [Preorder κ]

/-- The filtration of the events known at the stopping times `τ k`, which are nondecreasing
in `k`. -/
def ofStoppingTimes (ℱ : Filtration ι m) (τ : κ → Ω → WithTop ι)
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hmono : Monotone τ) : Filtration κ m where
  seq k := (hτ k).measurableSpace
  mono' _ _ h := (hτ _).measurableSpace_mono (hτ _) (hmono h)
  le' k := (hτ k).measurableSpace_le

/-- The events of `ofStoppingTimes` at the index `k` are those known at the time `τ k`. -/
@[simp]
theorem ofStoppingTimes_apply (ℱ : Filtration ι m) (τ : κ → Ω → WithTop ι)
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hmono : Monotone τ) (k : κ) :
    ℱ.ofStoppingTimes τ hτ hmono k = (hτ k).measurableSpace := (rfl)

/-- The events of `ofStoppingTimes` at the index `k` are those known at the time `τ k`. -/
@[simp]
theorem measurableSet_ofStoppingTimes_iff (ℱ : Filtration ι m) (τ : κ → Ω → WithTop ι)
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hmono : Monotone τ) {k : κ} {s : Set Ω} :
    MeasurableSet[ℱ.ofStoppingTimes τ hτ hmono k] s ↔ MeasurableSet[(hτ k).measurableSpace] s :=
  (Iff.rfl)

/-- Measurability for `ofStoppingTimes` at the index `k` is measurability with respect to the
events known at the time `τ k`. -/
@[simp]
theorem measurable_ofStoppingTimes_iff {E : Type*} [MeasurableSpace E] (ℱ : Filtration ι m)
    (τ : κ → Ω → WithTop ι) (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hmono : Monotone τ) {k : κ}
    {f : Ω → E} :
    Measurable[ℱ.ofStoppingTimes τ hτ hmono k] f ↔ Measurable[(hτ k).measurableSpace] f :=
  (Iff.rfl)

/-- Strong measurability for `ofStoppingTimes` at the index `k` is strong measurability with respect
to the events known at the time `τ k`. -/
@[simp]
theorem stronglyMeasurable_ofStoppingTimes_iff {E : Type*} [TopologicalSpace E]
    (ℱ : Filtration ι m) (τ : κ → Ω → WithTop ι) (hτ : ∀ k, IsStoppingTime ℱ (τ k))
    (hmono : Monotone τ) {k : κ} {f : Ω → E} :
    StronglyMeasurable[ℱ.ofStoppingTimes τ hτ hmono k] f ↔
      StronglyMeasurable[(hτ k).measurableSpace] f :=
  (Iff.rfl)

end Preorder

/-- **The events known at right-continuous stopping times form a right-continuous filtration.** If
`ℱ` is right-continuous and `k ↦ τ k ω` is right-continuous for every `ω`, then the filtration of
the events known at the times `τ k` is right-continuous. -/
theorem isRightContinuous_ofStoppingTimes [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [PartialOrder κ] [TopologicalSpace κ] [OrderTopology κ] [FirstCountableTopology κ]
    (ℱ : Filtration ι m) [hℱ : ℱ.IsRightContinuous] (τ : κ → Ω → WithTop ι)
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hmono : Monotone τ)
    (hrc : ∀ ω, _root_.IsRightContinuous (τ · ω)) :
    (ℱ.ofStoppingTimes τ hτ hmono).IsRightContinuous := by
  refine ⟨fun k s hs ↦ ?_⟩
  rcases eq_or_neBot (𝓝[>] k) with hk | hk
  · rwa [rightCont_eq_of_nhdsGT_eq_bot _ hk] at hs
  rw [rightCont_eq_of_neBot_nhdsGT] at hs
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] k)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually self_mem_nhdsWithin)
  replace hs (n : ℕ) (hn : N ≤ n) : MeasurableSet[(hτ (u n)).measurableSpace] s :=
    (iInf₂_le (u n) (hN n hn) : _ ≤ ℱ.ofStoppingTimes τ hτ hmono (u n)) s hs
  refine ⟨(hs N le_rfl).1, fun i ↦ ?_⟩
  -- If `[-∞, j]` is a neighbourhood of every time up to `i`, then by right continuity one of the
  -- times `τ (u n)` is at most `j` where `τ k` is at most `i`.
  have key (j : ι) (hij : i ≤ j) (hj : ∀ x : WithTop ι, x ≤ i → Iic (j : WithTop ι) ∈ 𝓝 x) :
      MeasurableSet[ℱ j] (s ∩ {ω | τ k ω ≤ i}) := by
    have : s ∩ {ω | τ k ω ≤ i} = {ω | τ k ω ≤ i} ∩ ⋃ n ≥ N, s ∩ {ω | τ (u n) ω ≤ j} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      refine ⟨fun ⟨hω, h⟩ ↦ ⟨h, ?_⟩, fun ⟨h, _, _, hω, _⟩ ↦ ⟨hω, h⟩⟩
      obtain ⟨n, hn, hnN⟩ := ((((hrc ω k).tendsto.comp hu).eventually (hj _ h)).and
        (eventually_ge_atTop N)).exists
      exact ⟨n, hnN, hω, hn⟩
    rw [this]
    exact (ℱ.mono hij _ (hτ k i)).inter (.biUnion (to_countable _) fun n hn ↦ (hs n hn).2 j)
  rcases eq_or_neBot (𝓝[>] i) with hi | hi
  · obtain ⟨c, hc⟩ := WithTop.exists_coe_covBy_of_nhdsGT_eq_bot hi
    exact key i le_rfl fun x hx ↦
      mem_of_superset (Iio_mem_nhds (hc.le_iff_lt_left.1 hx)) fun y hy ↦ hc.le_iff_lt_left.2 hy
  · rw [← hℱ.eq, rightCont_eq_of_neBot_nhdsGT]
    simp only [MeasurableSpace.measurableSet_iInf]
    exact fun j hj ↦ key j hj.le fun x hx ↦ Iic_mem_nhds (hx.trans_lt (WithTop.coe_lt_coe.2 hj))

end Filtration

end MeasureTheory
