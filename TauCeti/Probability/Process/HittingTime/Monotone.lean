/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag

/-!
# Hitting times of nondecreasing right-continuous processes

A nondecreasing path stays in an upper set once it has entered it, and a right-continuous path
that enters a closed set at times arbitrarily close to `t` from the right is in it at `t`. Hence
the first time `τ` after `n` at which a nondecreasing right-continuous path `f` is in a closed
upper set `s` satisfies `τ ≤ t ↔ n ≤ t ∧ f t ∈ s` (`Monotone.hittingAfter_le_iff`): whether the
hitting time has occurred by time `t` is read off the value at time `t` alone.

For an adapted process with such paths, the hitting time is therefore a stopping time for the raw
filtration, with no countability of the time index and no right-continuity or completeness of the
filtration (`MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_monotone`). The main instance is
the first time at which a nondecreasing right-continuous `[0, ∞]`-valued process reaches a level
`[c, ∞]`, as for the localizing times of a control process in Métivier's construction of the
stochastic integral.

## Main statements

* `Monotone.hittingAfter_le_iff`: for a nondecreasing right-continuous path and a closed upper
  set `s`, `hittingAfter f s n ≤ t ↔ n ≤ t ∧ f t ∈ s`.
* `Monotone.eventually_lt_hittingAfter_Ici`: for a nondecreasing right-continuous `[0, ∞]`-valued
  path finite at `t`, the first time it reaches the level `k` is after `t` for all large `k`.
* `MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_monotone`: the hitting time of a closed
  upper set by an adapted process with nondecreasing right-continuous paths is a stopping time.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1.

## Provenance

The case of the level sets `[c, ∞]` of `[0, ∞]`-valued paths started at `⊥` follows
brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne):
file `BrownianMotion/Integral/ControlMeasure.lean` by Rémy Degenne, declaration
`hittingAfter_Ici_le_iff`. Here the statement is generalized to closed upper sets and any starting
time, and the proof goes through the infimum of the hitting set instead.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal

namespace Monotone

variable {ι β : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [Preorder β] [TopologicalSpace β] {f : ι → β} {s : Set β} {n t : ι}

/-- The first time after `n` at which a nondecreasing right-continuous path `f` is in a closed
upper set `s` is at most `t` if and only if `n ≤ t` and `f t ∈ s`. -/
theorem hittingAfter_le_iff (hf : Monotone f) (hf_rc : IsRightContinuous f) (hs : IsClosed s)
    (hs_up : IsUpperSet s) : Function.hittingAfter f s n ≤ t ↔ n ≤ t ∧ f t ∈ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ Function.hittingAfter_le_of_mem h.1 h.2⟩
  have hne : {u | n ≤ u ∧ f u ∈ s}.Nonempty := by
    by_contra hne
    rw [Function.hittingAfter_eq_top_iff.2 fun u hu hus ↦ hne ⟨u, hu, hus⟩] at h
    exact WithTop.top_ne_coe (le_antisymm h le_top)
  -- The infimum `m` of the hitting set is in it: `f m` is a limit of values in `s` from the right.
  have hglb := isGLB_csInf hne ⟨n, fun u hu ↦ hu.1⟩
  set m := sInf {u | n ≤ u ∧ f u ∈ s}
  have hm : f m ∈ s := by
    refine closure_minimal ?_ hs (((continuousWithinAt_Ioi_iff_Ici.1 (hf_rc m)).mono
      fun u hu ↦ hglb.1 hu).mem_closure_image (hglb.mem_closure hne))
    rintro _ ⟨u, hu, rfl⟩
    exact hu.2
  obtain ⟨u, hu⟩ := hne
  rw [Function.hittingAfter_eq_sInf_of_mem hu.1 hu.2, WithTop.coe_le_coe] at h
  exact ⟨(hglb.2 fun _ hv ↦ hv.1).trans h, hs_up (hf h) hm⟩

/-- For a nondecreasing right-continuous `[0, ∞]`-valued path that is finite at `t`, the first
time after `n` at which the path reaches the level `k` is strictly after `t` for all large `k`. -/
theorem eventually_lt_hittingAfter_Ici {Y : ι → ℝ≥0∞} (hY : Monotone Y)
    (hY_rc : IsRightContinuous Y) (ht : Y t ≠ ∞) :
    ∀ᶠ k : ℕ in atTop, (t : WithTop ι) < Function.hittingAfter Y (Ici (k : ℝ≥0∞)) n := by
  obtain ⟨k₀, hk₀⟩ := ENNReal.exists_nat_gt ht
  filter_upwards [eventually_ge_atTop k₀] with k hk
  rw [← not_le, hY.hittingAfter_le_iff hY_rc isClosed_Ici (IsUpperSet.Ici _)]
  exact fun h ↦ (hk₀.trans_le (Nat.cast_le.2 hk)).not_ge h.2

end Monotone

namespace MeasureTheory.Adapted

variable {ι β Ω : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [Preorder β] [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {X : ι → Ω → β} {s : Set β}

/-- The first time after `n` at which an adapted process with nondecreasing right-continuous paths
is in a closed upper set `s` is a stopping time. For `s = [c, ∞]` this is the first time at which a
nondecreasing right-continuous process reaches the level `c`. -/
theorem isStoppingTime_hittingAfter_of_monotone (hX : Adapted 𝓕 X)
    (hX_mono : ∀ ω, Monotone (X · ω)) (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hs : IsClosed s)
    (hs_up : IsUpperSet s) (n : ι) :
    IsStoppingTime 𝓕 (fun ω ↦ Function.hittingAfter (X · ω) s n) := by
  intro t
  have h_eq : {ω | Function.hittingAfter (X · ω) s n ≤ t} = {ω | n ≤ t ∧ X t ω ∈ s} := by
    ext ω
    exact (hX_mono ω).hittingAfter_le_iff (hX_rc ω) hs hs_up
  rw [h_eq]
  by_cases hnt : n ≤ t
  · simp only [hnt, true_and]
    exact hX t hs.measurableSet
  · simp only [hnt, false_and, ofPred_false, MeasurableSet.empty]

end MeasureTheory.Adapted
