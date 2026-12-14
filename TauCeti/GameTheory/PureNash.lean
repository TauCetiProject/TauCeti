/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Operations

/-!
# Pure Nash equilibria

`TauCeti.IsPureNashEquilibrium` combines feasibility in the product of the strategy sets
(`Set.univ.pi`) with a payoff bound for each unilateral deviation (`Function.update`).
The lemmas `TauCeti.IsPureNashEquilibrium.strategy_mem` and
`TauCeti.IsPureNashEquilibrium.deviation_le` give the two conditions player by player.
Use `TauCeti.isPureNashEquilibrium_iff` to establish equilibrium from these conditions, and
`TauCeti.isPureNashEquilibrium_univ_iff` when every strategy is feasible.
-/

public section

namespace TauCeti

variable {ι R : Type*} {E : ι → Type*} [DecidableEq ι] [LE R]

/-- A profile `s` is a pure Nash equilibrium for strategy sets `S` and payoffs `u` if it is
feasible and every unilateral feasible deviation gives the deviating player a payoff at most
their payoff at `s`. -/
def IsPureNashEquilibrium (S : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → R) (s : ∀ i, E i) : Prop :=
  s ∈ Set.univ.pi S ∧ ∀ i, ∀ t ∈ S i, u i (Function.update s i t) ≤ u i s

namespace IsPureNashEquilibrium

variable {S : ∀ i, Set (E i)} {u : ι → (∀ i, E i) → R} {s : ∀ i, E i}

/-- Each strategy `s i` of a pure Nash equilibrium belongs to the strategy set `S i`. -/
theorem strategy_mem (hs : IsPureNashEquilibrium S u s) (i : ι) : s i ∈ S i := by
  have hfeasible : s ∈ Set.univ.pi S := hs.1
  exact Set.mem_univ_pi.mp hfeasible i

/-- At a pure Nash equilibrium, deviating to a feasible strategy `t` gives player `i` a payoff
at most `u i s`. -/
theorem deviation_le (hs : IsPureNashEquilibrium S u s) {i : ι} {t : E i} (ht : t ∈ S i) :
    u i (Function.update s i t) ≤ u i s :=
  hs.2 i t ht

/-- Restricting the strategy sets preserves an equilibrium exactly when the profile
remains feasible. No assumption on the payoffs is required. -/
theorem restrict_iff (hs : IsPureNashEquilibrium S u s) {T : ∀ i, Set (E i)}
    (hT : ∀ i, T i ⊆ S i) :
    IsPureNashEquilibrium T u s ↔ ∀ i, s i ∈ T i :=
  ⟨fun ht ↦ ht.strategy_mem, fun h ↦
    ⟨Set.mem_univ_pi.mpr h, fun i _ ht ↦ hs.deviation_le (hT i ht)⟩⟩

end IsPureNashEquilibrium

/-- A profile is a pure Nash equilibrium exactly when each strategy is feasible and each
feasible unilateral deviation gives the deviating player at most their current payoff.

This lemma is not tagged `@[simp]`: keeping `IsPureNashEquilibrium` folded lets callers
use `IsPureNashEquilibrium.strategy_mem` and `IsPureNashEquilibrium.deviation_le` directly. -/
theorem isPureNashEquilibrium_iff {S : ∀ i, Set (E i)}
    {u : ι → (∀ i, E i) → R} {s : ∀ i, E i} :
    IsPureNashEquilibrium S u s ↔
      (∀ i, s i ∈ S i) ∧ ∀ i, ∀ t ∈ S i, u i (Function.update s i t) ≤ u i s :=
  and_congr_left' Set.mem_univ_pi

/-- When every strategy is feasible, a profile is a pure Nash equilibrium exactly when no
unilateral deviation raises the payoff of the deviating player. -/
theorem isPureNashEquilibrium_univ_iff {u : ι → (∀ i, E i) → R} {s : ∀ i, E i} :
    IsPureNashEquilibrium (fun _ ↦ Set.univ) u s ↔
      ∀ i (t : E i), u i (Function.update s i t) ≤ u i s := by
  simp only [isPureNashEquilibrium_iff, Set.mem_univ, implies_true, true_and, forall_const]

end TauCeti
