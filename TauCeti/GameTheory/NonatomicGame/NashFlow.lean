/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.NonatomicGame

/-!
# Flows at Nash equilibrium in nonatomic congestion games

There are two notions of equilibrium for a nonatomic congestion game. A Wardrop equilibrium
(`TauCeti.NonatomicGame.IsWardrop`) uses only routes that have the least latency at the current
loads. A flow at Nash equilibrium (`TauCeti.NonatomicGame.IsNashFlow`) is one in which no positive
amount of flow on a route lowers its latency by moving together to another route of the same
commodity. Here the new route is evaluated at the loads after the move.

For latencies that are nondecreasing and continuous from the right the two notions agree. For
nondecreasing latencies with jumps every Wardrop equilibrium is a flow at Nash equilibrium, but
not conversely, and two flows at Nash equilibrium can differ in their total latency:
`TauCeti.GameTheory.NonatomicGame.StepLinks` has an example.

## Main definitions

* `TauCeti.NonatomicGame.IsNashFlow G f`: the flow `f` is at Nash equilibrium.

## Main statements

* `TauCeti.NonatomicGame.IsWardrop.isNashFlow`: for nondecreasing latencies, a Wardrop
  equilibrium is a flow at Nash equilibrium.
* `TauCeti.NonatomicGame.IsNashFlow.isWardrop`: a flow at Nash equilibrium is a Wardrop
  equilibrium if the latencies are continuous from the right at its loads.
* `TauCeti.NonatomicGame.isNashFlow_iff_isWardrop`: the two notions agree under both hypotheses.

## References

* T. Roughgarden, *Selfish Routing*, PhD thesis, Cornell University (2002): Definition 2.2.1 for
  flows at Nash equilibrium and Proposition 2.2.2 for the comparison with the Wardrop condition.
  The thesis was not consulted.
-/

public section

namespace TauCeti.NonatomicGame

open Filter Finset Topology

variable {K E : Type*} {P : K → Type*} [∀ k, Fintype (P k)] [Fintype K] [DecidableEq E]
  [DecidableEq K] [∀ k, DecidableEq (P k)]

/-- A feasible flow `f` is at Nash equilibrium if moving a positive amount `t ≤ f k p` from the
route `p` to another route `q` of the same commodity never lowers the latency of the flow that
moves: the latency of `p` before the move is at most that of `q` after it. -/
structure IsNashFlow (G : NonatomicGame K E P) (f : ∀ k, P k → ℝ) : Prop
    extends G.IsFeasible f where
  /-- The latency of a used route is at most the latency of any alternative for the same commodity
  after some of the flow has moved there. -/
  routeLatency_le_add_smul : ∀ k (p q : P k), ∀ t ∈ Set.Ioc 0 (f k p),
    G.routeLatency f k p ≤
      G.routeLatency (f + t • (Pi.single k (Pi.single q 1 - Pi.single p 1) : ∀ i, P i → ℝ)) k q

variable {G : NonatomicGame K E P} {f : ∀ k, P k → ℝ}

/-- A flow is at Nash equilibrium exactly when it is feasible and no positive amount of flow
lowers its latency by moving to another route of its commodity. -/
theorem isNashFlow_iff : G.IsNashFlow f ↔ G.IsFeasible f ∧
    ∀ k (p q : P k), ∀ t ∈ Set.Ioc 0 (f k p), G.routeLatency f k p ≤
      G.routeLatency (f + t • (Pi.single k (Pi.single q 1 - Pi.single p 1) : ∀ i, P i → ℝ)) k q :=
  ⟨fun h ↦ ⟨h.toIsFeasible, h.routeLatency_le_add_smul⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- For nondecreasing latencies, even with jumps, every Wardrop equilibrium is a flow at Nash
equilibrium. -/
theorem IsWardrop.isNashFlow
    (hG : ∀ e ∈ G.resources, MonotoneOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hf : G.IsWardrop f) : G.IsNashFlow f := by
  refine ⟨hf.toIsFeasible, fun k p q t ht ↦
    (hf.routeLatency_le k p q (ht.1.trans_le ht.2)).trans ?_⟩
  rw [routeLatency_def, routeLatency_def]
  exact sum_le_sum fun e he ↦ hG e (G.uses_subset_resources k q he) (hf.load_mem_Icc e)
    ((hf.add_smul_single_sub_single q ⟨ht.1.le, ht.2⟩).load_mem_Icc e)
    (load_le_load_add_smul_single_sub_single f p ht.1.le he)

/-- A flow at Nash equilibrium is a Wardrop equilibrium if the latency of each resource on a route
is continuous from the right at the load of the flow. The latencies need not be monotone. -/
theorem IsNashFlow.isWardrop
    (hG : ∀ e ∈ G.resources, ContinuousWithinAt (G.latency e)
      (Set.Icc (G.load f e) (∑ k, G.demand k)) (G.load f e))
    (hf : G.IsNashFlow f) : G.IsWardrop f := by
  refine ⟨hf.toIsFeasible, fun k p q hp ↦ ?_⟩
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 (f k p) := Ioc_mem_nhdsGT hp
  -- Let the amount that moves from `p` to `q` tend to zero.
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_
    (hmem.mono fun t ht ↦ hf.routeLatency_le_add_smul k p q t ht)
  simp only [routeLatency_def]
  refine tendsto_finsetSum _ fun e he ↦ (hG e (G.uses_subset_resources k q he)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun t ht ↦
      ⟨load_le_load_add_smul_single_sub_single f p ht.1.le he,
        ((hf.add_smul_single_sub_single q ⟨ht.1.le, ht.2⟩).load_mem_Icc e).2⟩⟩)
  simp only [load_add_smul_single_sub_single]
  exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))

/-- For latencies that are nondecreasing between zero and aggregate demand, and continuous from the
right at the loads of a flow, the flow is at Nash equilibrium exactly when it is a Wardrop
equilibrium. -/
theorem isNashFlow_iff_isWardrop
    (hmono : ∀ e ∈ G.resources, MonotoneOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hcont : ∀ e ∈ G.resources, ContinuousWithinAt (G.latency e)
      (Set.Icc (G.load f e) (∑ k, G.demand k)) (G.load f e)) :
    G.IsNashFlow f ↔ G.IsWardrop f :=
  ⟨IsNashFlow.isWardrop hcont, IsWardrop.isNashFlow hmono⟩

end TauCeti.NonatomicGame
