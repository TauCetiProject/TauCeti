/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.ClosedRelation
import TauCeti.Topology.Order.LeftRight

/-!
# Simultaneous almost-sure properties of right-continuous processes

If a process `X : ι → Ω → β` on a second countable linear order is almost surely nondecreasing
between each fixed pair of times `s ≤ t` and has almost surely right-continuous paths into a
topological preorder `β` with closed rays `Iic x` and `Ici x`, then almost surely the entire sample
path `X · ω` is monotone simultaneously across all times. The time order may have gaps and a
greatest element: the path is compared along a countable dense set of times containing the times
isolated on the right, at which right-continuity gives no information.

Similarly, if at each fixed time `X` is almost surely in a closed set, for example nonnegative, then
almost surely it is in this set at all times.

At a single time `s` that is not isolated on the right and whose right neighbourhoods are countably
generated, almost sure right-continuity at `s` gives one sequence of times `u n > s` tending to `s`,
the same for all paths, along which almost surely `X (u n)` tends to `X s`
(`Filter.Eventually.exists_seq_ae_tendsto_eval`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Probability

/-- On a second countable linear order with the order topology, pairwise almost-sure monotonicity
together with almost-sure right-continuity implies almost-sure pathwise monotonicity into any
topological preorder whose rays `Iic x` and `Ici x` are closed. -/
theorem ae_monotone_of_ae_le_of_isRightContinuous {Ω ι β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι]
    [Preorder β] [TopologicalSpace β] [ClosedIicTopology β] [ClosedIciTopology β]
    {X : ι → Ω → β} (hle : ∀ ⦃s t : ι⦄, s ≤ t → ∀ᵐ ω ∂P, X s ω ≤ X t ω)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂P, Monotone (X · ω) := by
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have hmono : ∀ᵐ ω ∂P, ∀ s ∈ D, ∀ t ∈ D, s ≤ t → X s ω ≤ X t ω :=
    (ae_ball_iff hDc).2 fun s _ ↦ (ae_ball_iff hDc).2 fun t _ ↦
      eventually_imp_distrib_left.2 fun h ↦ hle h
  filter_upwards [hrc, hmono] with ω hrcω hm
  exact hD.monotone_of_isRightContinuous hiso hrcω hm

/-- On a second countable linear order with the order topology, a process with almost surely
right-continuous paths which at each fixed time is almost surely in a closed set `C` is almost
surely in `C` at all times simultaneously. -/
theorem ae_forall_mem_of_isClosed_of_isRightContinuous {Ω ι β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [TopologicalSpace β] {C : Set β} (hC : IsClosed C)
    {X : ι → Ω → β} (hX : ∀ t, ∀ᵐ ω ∂P, X t ω ∈ C)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ C := by
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set ι)
  filter_upwards [hrc, (ae_ball_iff hDc).2 fun t _ ↦ hX t] with ω hrcω h t
  exact hrcω.mk_mem_of_isClosed (fun s ↦ hD s (mem_univ s)) (hC.preimage continuous_fst)
    (fun s hs _ _ _ ↦ h s hs) (le_refl t)

/-- **A common sequence of times.** If almost every path of `X` is continuous from the right at the
time `s`, then there are times `u n > s` tending to `s`, not depending on the path, such that almost
surely `X (u n)` tends to `X s`. The time `s` must not be isolated on the right, since otherwise
there are no such times, and the filter `𝓝[>] s` must be countably generated, as it is in a
first-countable time order. -/
theorem _root_.Filter.Eventually.exists_seq_ae_tendsto_eval {Ω ι β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Preorder ι] [TopologicalSpace ι] [TopologicalSpace β] {X : ι → Ω → β} {s : ι}
    [(𝓝[>] s).NeBot] [(𝓝[>] s).IsCountablyGenerated]
    (hX : ∀ᵐ ω ∂P, ContinuousWithinAt (X · ω) (Ioi s) s) :
    ∃ u : ℕ → ι, (∀ n, s < u n) ∧ Tendsto u atTop (𝓝 s) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X s ω)) := by
  obtain ⟨u, hu, hsu⟩ := exists_seq_forall_of_frequently
    (eventually_mem_nhdsWithin (a := s) (s := Ioi s)).frequently
  exact ⟨u, hsu, hu.mono_right nhdsWithin_le_nhds, hX.mono fun _ hω ↦ hω.tendsto.comp hu⟩

end TauCeti.Probability
