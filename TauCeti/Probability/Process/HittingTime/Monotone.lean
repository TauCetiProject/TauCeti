/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Process.Predictable.Time
import TauCeti.Probability.Process.HittingTime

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
stochastic integral. For a process which is predictable, jointly in time and `ω`, the hitting time
from a time `n` which is predictable as a deterministic time, for instance from the least time `⊥`,
is a predictable time (`MeasureTheory.isPredictableTime_hittingAfter_of_monotone`).

## Main statements

* `Monotone.hittingAfter_le_iff`: for a nondecreasing right-continuous path and a closed upper
  set `s`, `hittingAfter f s n ≤ t ↔ n ≤ t ∧ f t ∈ s`.
* `MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_monotone`: the hitting time of a closed
  upper set by an adapted process with nondecreasing right-continuous paths is a stopping time.
* `MeasureTheory.isPredictableTime_hittingAfter_of_monotone`: the hitting time from a predictable
  deterministic time of a closed upper set by a predictable process with nondecreasing
  right-continuous paths is a predictable time.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1.

## Provenance

The case of the level sets `[c, ∞]` of `[0, ∞]`-valued paths started at `⊥` follows
brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne):
file `BrownianMotion/Integral/ControlMeasure.lean` by Rémy Degenne, declaration
`hittingAfter_Ici_le_iff`. Here the statement is generalized to closed upper sets and any starting
time, and the proof goes through the attainment of closed-set hitting times instead.

That the first time at which a predictable, nondecreasing, right-continuous real process reaches a
level is a predictable time is also formalized there, under the usual conditions, as
`isPredictableTime_debut_setOf_le` in
`BrownianMotion/Compensator/PredictableLocallyIntegrable.lean`, Copyright (c) 2026 Rémy Degenne, by
Rémy Degenne. No code was copied.
-/

public section

open Set MeasureTheory

namespace Monotone

variable {ι β : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [Preorder β] [TopologicalSpace β] {f : ι → β} {s : Set β} {n t : ι}

/-- The first time after `n` at which a nondecreasing right-continuous path `f` is in a closed
upper set `s` is at most `t` if and only if `n ≤ t` and `f t ∈ s`. -/
theorem hittingAfter_le_iff (hf : Monotone f) (hf_rc : IsRightContinuous f) (hs : IsClosed s)
    (hs_up : IsUpperSet s) : Function.hittingAfter f s n ≤ t ↔ n ≤ t ∧ f t ∈ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ Function.hittingAfter_le_of_mem h.1 h.2⟩
  obtain ⟨u, hu, hus⟩ :=
    (hs.hittingAfter_le_iff_of_isRightContinuous (X := fun u (_ : Unit) ↦ f u) (ω := ()) hf_rc).1 h
  exact ⟨hu.1.trans hu.2, hs_up (hf hu.2) hus⟩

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

namespace MeasureTheory

variable {ι β Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [Preorder β] [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {X : ι → Ω → β} {s : Set β}

/-- The first time after `n` at which a predictable process with nondecreasing right-continuous
paths is in a closed upper set `s` is a predictable time, if the deterministic time `n` is
predictable, as `⊥` is (`MeasureTheory.IsPredictableTime.bot`). -/
theorem isPredictableTime_hittingAfter_of_monotone {n : ι}
    (hX : Measurable[𝓕.predictable] (Function.uncurry X)) (hX_mono : ∀ ω, Monotone (X · ω))
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hs : IsClosed s) (hs_up : IsUpperSet s)
    (hn : IsPredictableTime 𝓕 fun _ ↦ (n : WithTop ι)) :
    IsPredictableTime 𝓕 fun ω ↦ Function.hittingAfter (X · ω) s n := by
  have h_eq : {p : ι × Ω | Function.hittingAfter (X · p.2) s n ≤ p.1} =
      {p : ι × Ω | (n : WithTop ι) ≤ p.1} ∩ Function.uncurry X ⁻¹' s := by
    ext p
    exact ((hX_mono p.2).hittingAfter_le_iff (hX_rc p.2) hs hs_up).trans
      (and_congr_left' WithTop.coe_le_coe.symm)
  rw [isPredictableTime_iff, h_eq]
  exact hn.measurableSet_predictable_le.inter (hX hs.measurableSet)

end MeasureTheory
