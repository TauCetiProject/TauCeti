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

The paths are also almost surely monotone when they are, at each time of a dense set containing the
times isolated on the right, almost surely limits of nondecreasing paths. The exceptional null set
may depend on the time, because the dense set can be replaced by a countable one.

At a single time `s` that is not isolated on the right and whose right neighbourhoods are countably
generated, almost sure right-continuity at `s` gives one sequence of times `u n > s` tending to `s`,
the same for all paths, along which almost surely `X (u n)` tends to `X s`
(`Filter.Eventually.exists_seq_ae_tendsto_eval`).

## Main results

* `TauCeti.Probability.ae_monotone_of_ae_le_of_isRightContinuous`: pairwise almost sure
  monotonicity gives almost surely monotone paths.
* `TauCeti.Probability.ae_forall_mem_of_isClosed_of_isRightContinuous`: a process which is at each
  time almost surely in a closed set is almost surely in it at all times.
* `Dense.exists_dense_subset_ae_forall_mem`: a property which holds almost surely at each time of a
  dense set containing the times isolated on the right holds almost surely at all times of a smaller
  such set.
* `Dense.ae_monotone_of_tendsto_of_isRightContinuous`: a right-continuous limit of processes with
  nondecreasing paths has almost surely nondecreasing paths.
* `Filter.Eventually.exists_seq_ae_tendsto_eval`: almost sure right-continuity at a time gives a
  common sequence of times along which almost every path converges.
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

namespace Dense

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [LinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {D : Set ι}

/-- Let `D` be a dense set of times containing the times isolated on the right. If `p t` holds
almost surely for each `t ∈ D`, then on a smaller set with the same two properties, `p` holds almost
surely at all times simultaneously. -/
theorem exists_dense_subset_ae_forall_mem (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    {p : ι → Ω → Prop} (hp : ∀ t ∈ D, ∀ᵐ ω ∂P, p t ω) :
    ∃ E ⊆ D, Dense E ∧ (∀ t, 𝓝[>] t = ⊥ → t ∈ E) ∧ ∀ᵐ ω ∂P, ∀ t ∈ E, p t ω :=
  let ⟨E, hED, hEc, hE, hEi⟩ := hD.exists_countable_dense_subset_of_nhdsGT_eq_bot hDi
  ⟨E, hED, hE, hEi, (ae_ball_iff hEc).2 fun t ht ↦ hp t (hED ht)⟩

/-- Let `D` be a dense set of times containing the times isolated on the right. If a process `A`
with almost surely right-continuous paths is, at each time of `D`, almost surely the limit of
processes `B n` which are almost surely frequently nondecreasing on `D`, then almost every path of
`A` is nondecreasing. -/
theorem ae_monotone_of_tendsto_of_isRightContinuous {κ β : Type*} [Preorder β] [TopologicalSpace β]
    [OrderClosedTopology β] {l : Filter κ} {B : κ → ι → Ω → β} {A : ι → Ω → β}
    (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ᵐ ω ∂P, ∃ᶠ n in l, MonotoneOn (B n · ω) D) (hA : ∀ᵐ ω ∂P, IsRightContinuous (A · ω))
    (hBA : ∀ t ∈ D, ∀ᵐ ω ∂P, Tendsto (B · t ω) l (𝓝 (A t ω))) :
    ∀ᵐ ω ∂P, Monotone (A · ω) := by
  obtain ⟨E, hED, hE, hEi, hBE⟩ := hD.exists_dense_subset_ae_forall_mem hDi hBA
  filter_upwards [hB, hA, hBE] with ω h1 h2 h3
  exact hE.monotone_of_isRightContinuous hEi h2
    (monotoneOn_of_frequently_monotoneOn_of_tendsto (h1.mono fun _ h ↦ h.mono hED) h3)

end Dense
