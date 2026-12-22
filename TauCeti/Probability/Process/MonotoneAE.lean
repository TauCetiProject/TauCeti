/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight

/-!
# Simultaneous almost-sure monotonicity of right-continuous processes

If a process `X : ι → Ω → β` on a second countable linear order is almost surely nondecreasing
between each fixed pair of times `s ≤ t` and has almost surely right-continuous paths into an
order-closed topological preorder `β`, then almost surely the entire sample path `X · ω` is
monotone simultaneously across all times. The time order may have gaps and a greatest element: the
path is compared along a countable dense set of times containing the times isolated on the right,
at which right-continuity gives no information.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Probability

/-- On a second countable linear order with the order topology, pairwise almost-sure monotonicity
together with almost-sure right-continuity implies almost-sure pathwise monotonicity into any
order-closed preorder. -/
theorem ae_monotone_of_ae_le_of_isRightContinuous {Ω ι β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι]
    [Preorder β] [TopologicalSpace β] [OrderClosedTopology β]
    {X : ι → Ω → β} (hle : ∀ ⦃s t : ι⦄, s ≤ t → ∀ᵐ ω ∂P, X s ω ≤ X t ω)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂P, Monotone (X · ω) := by
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have hmono : ∀ᵐ ω ∂P, ∀ s ∈ D, ∀ t ∈ D, s ≤ t → X s ω ≤ X t ω :=
    (ae_ball_iff hDc).2 fun s _ ↦ (ae_ball_iff hDc).2 fun t _ ↦
      eventually_imp_distrib_left.2 fun h ↦ hle h
  filter_upwards [hrc, hmono] with ω hrcω hm
  -- The value at `u` is a limit of values at times of `D` in `[u, v)`, for every `v > u`.
  have hcl {u v : ι} (huv : u < v) {C : Set β} (hC : IsClosed C)
      (h : ∀ d ∈ D, d ∈ Ico u v → X d ω ∈ C) : X u ω ∈ C := by
    by_contra huC
    obtain ⟨d, hdD, hd, hdC⟩ :=
      hD.exists_mem_Ico_apply_mem (hiso u) huv (hrcω u) (hC.isOpen_compl.mem_nhds huC)
    exact hdC (h d hdD hd)
  have hleD {s d : ι} (hd : d ∈ D) (hsd : s < d) : X s ω ≤ X d ω :=
    hcl hsd isClosed_Iic fun e he hed ↦ hm e he d hd hed.2.le
  refine monotone_iff_forall_lt.2 fun s t hst ↦ ?_
  by_cases ht : ∃ v, t < v
  · obtain ⟨v, htv⟩ := ht
    exact hcl htv isClosed_Ici fun d hd htd ↦ hleD hd (hst.trans_le htd.1)
  · have htop : IsMax t := isMax_iff_forall_not_lt.2 (not_exists.1 ht)
    exact hleD (hiso t (by rw [htop.Ioi_eq, nhdsWithin_empty])) hst

end TauCeti.Probability
