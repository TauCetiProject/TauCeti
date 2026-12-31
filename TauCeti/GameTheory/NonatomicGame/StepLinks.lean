/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.NonatomicGame.TwoLinks

/-!
# Flows at Nash equilibrium that are not Wardrop equilibria

`TauCeti.NonatomicGame.stepLinks` consists of two parallel links with unit demand whose latencies
are nondecreasing and jump just above load `1/3`. Because of the jumps, the two notions of
equilibrium in `TauCeti.GameTheory.NonatomicGame.NashFlow` differ in this network, and flows at
Nash equilibrium differ in their total latency.

## Main definitions

* `TauCeti.NonatomicGame.stepLinks`: two parallel links whose latencies jump at load `1/3`.

## Main statements

* `TauCeti.NonatomicGame.isNashFlow_stepLinks_iff` and
  `TauCeti.NonatomicGame.isWardrop_stepLinks_iff`: a feasible flow is at Nash equilibrium exactly
  when the first link carries between `1/3` and `2/3`, and is a Wardrop equilibrium exactly when
  these inequalities are strict.
* `TauCeti.NonatomicGame.image_totalLatency_isNashFlow_stepLinks`: the flows at Nash equilibrium
  have the total latencies `2/3`, `5/6` and `1`, of which only `1` occurs at a Wardrop equilibrium
  (`TauCeti.NonatomicGame.totalLatency_stepLinks_of_isWardrop`).

## References

* T. Roughgarden, *Selfish Routing*, PhD thesis, Cornell University (2002): Proposition B.1.2. The
  thesis was not consulted.
-/

public section

namespace TauCeti.NonatomicGame

/-- Two parallel links with unit demand. The latency of the first link is `0` up to load `1/3` and
`1` above it, and that of the second link is `1/2` up to load `1/3` and `1` above it. -/
noncomputable def stepLinks : NonatomicGame Unit (Fin 2) (fun _ ↦ Fin 2) :=
  twoLinks fun e x ↦ if x ≤ 1 / 3 then (if e = 0 then 0 else 1 / 2) else 1

/-- Each route of `stepLinks` uses just the corresponding link. -/
@[simp]
theorem stepLinks_uses (k : Unit) (p : Fin 2) : stepLinks.uses k p = {p} := by
  simp [stepLinks]

/-- The single commodity of `stepLinks` has unit demand. -/
@[simp]
theorem stepLinks_demand (k : Unit) : stepLinks.demand k = 1 := by
  simp [stepLinks]

/-- Both latencies of `stepLinks` jump to `1` just above the load `1/3`. -/
@[simp]
theorem stepLinks_latency (e : Fin 2) (x : ℝ) :
    stepLinks.latency e x = if x ≤ 1 / 3 then (if e = 0 then 0 else 1 / 2) else 1 := by
  simp [stepLinks]

/-- The latencies of `stepLinks` are nondecreasing. -/
theorem monotone_stepLinks_latency (e : Fin 2) : Monotone (stepLinks.latency e) := by
  intro x y hxy
  simp only [stepLinks_latency]
  split_ifs <;> linarith

/-- Each link of `stepLinks` carries exactly the flow on its own route. -/
@[simp]
theorem load_stepLinks (f : Unit → Fin 2 → ℝ) (e : Fin 2) : stepLinks.load f e = f () e := by
  simp [stepLinks]

/-- Each route of `stepLinks` costs the latency of its single link at the flow on that route. -/
@[simp]
theorem routeLatency_stepLinks (f : Unit → Fin 2 → ℝ) (k : Unit) (p : Fin 2) :
    stepLinks.routeLatency f k p = stepLinks.latency p (f () p) := by
  simp [stepLinks]

/-- The total latency of a flow in `stepLinks` is the sum over the links of the flow times the
latency. -/
@[simp]
theorem totalLatency_stepLinks (f : Unit → Fin 2 → ℝ) :
    stepLinks.totalLatency f =
      f () 0 * stepLinks.latency 0 (f () 0) + f () 1 * stepLinks.latency 1 (f () 1) := by
  simp [stepLinks]

variable {f : Unit → Fin 2 → ℝ}

/-- A flow in `stepLinks` is feasible exactly when the two route flows are nonnegative and sum to
one. -/
@[simp]
theorem isFeasible_stepLinks_iff :
    stepLinks.IsFeasible f ↔ 0 ≤ f () 0 ∧ 0 ≤ f () 1 ∧ f () 0 + f () 1 = 1 := by
  simp [stepLinks]

/-- A feasible flow in `stepLinks` is a Wardrop equilibrium exactly when each link carries more
than `1/3`. -/
@[simp]
theorem isWardrop_stepLinks_iff :
    stepLinks.IsWardrop f ↔ stepLinks.IsFeasible f ∧ f () 0 ∈ Set.Ioo (1 / 3) (2 / 3) := by
  simp only [stepLinks, isWardrop_twoLinks_iff, isFeasible_twoLinks_iff, Set.mem_Ioo]
  grind

/-- A feasible flow in `stepLinks` is at Nash equilibrium exactly when each link carries at least
`1/3`. -/
@[simp]
theorem isNashFlow_stepLinks_iff :
    stepLinks.IsNashFlow f ↔ stepLinks.IsFeasible f ∧ f () 0 ∈ Set.Icc (1 / 3) (2 / 3) := by
  simp only [stepLinks, isNashFlow_twoLinks_iff, isFeasible_twoLinks_iff, Set.mem_Ioc, Set.mem_Icc]
  refine ⟨fun ⟨hf, h01, h10⟩ ↦ ⟨hf, ?_⟩, by grind⟩
  -- A link with flow below `1/3` attracts a small amount from the other link.
  have h01 := h01 ((1 / 3 - f () 1) / 2)
  have h10 := h10 ((1 / 3 - f () 0) / 2)
  grind

/-- The total latency of `stepLinks` is `2/3` at the flow `(1/3, 2/3)`. -/
theorem totalLatency_stepLinks_one_third :
    stepLinks.totalLatency (fun _ ↦ ![1 / 3, 2 / 3]) = 2 / 3 := by
  norm_num

/-- The total latency of `stepLinks` is `5/6` at the flow `(2/3, 1/3)`. -/
theorem totalLatency_stepLinks_two_thirds :
    stepLinks.totalLatency (fun _ ↦ ![2 / 3, 1 / 3]) = 5 / 6 := by
  norm_num

/-- Every Wardrop equilibrium of `stepLinks` has total latency `1`. -/
theorem totalLatency_stepLinks_of_isWardrop (hf : stepLinks.IsWardrop f) :
    stepLinks.totalLatency f = 1 := by
  simp only [isWardrop_stepLinks_iff, isFeasible_stepLinks_iff, Set.mem_Ioo] at hf
  simp only [totalLatency_stepLinks, stepLinks_latency]
  grind

/-- The total latencies of the flows at Nash equilibrium of `stepLinks` are exactly `2/3`, `5/6` and
`1`. So nondecreasing latencies do not determine the total latency of a flow at Nash equilibrium,
while they do determine that of a Wardrop equilibrium. -/
theorem image_totalLatency_isNashFlow_stepLinks :
    stepLinks.totalLatency '' {f | stepLinks.IsNashFlow f} = {2 / 3, 5 / 6, 1} := by
  ext c
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hfeas, h0, h1⟩ := isNashFlow_stepLinks_iff.1 hf
    have hsum := (isFeasible_stepLinks_iff.1 hfeas).2.2
    rcases h0.eq_or_lt with h | h0
    · have h' : f () 1 = 2 / 3 := by linarith
      norm_num [← h, h']
    rcases h1.eq_or_lt with h | h1
    · have h' : f () 1 = 1 / 3 := by linarith
      norm_num [h, h']
    · exact .inr (.inr (totalLatency_stepLinks_of_isWardrop
        (isWardrop_stepLinks_iff.2 ⟨hfeas, h0, h1⟩)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, by norm_num, totalLatency_stepLinks_one_third⟩
    · exact ⟨_, by norm_num, totalLatency_stepLinks_two_thirds⟩
    · exact ⟨fun _ _ ↦ 1 / 2, by norm_num, totalLatency_stepLinks_of_isWardrop (by norm_num)⟩

end TauCeti.NonatomicGame
