/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.NonatomicGame.NashFlow

/-!
# Two parallel links

In `TauCeti.NonatomicGame.twoLinks ℓ`, a unit of demand is divided between two parallel links, and
the link `e` has latency `ℓ e x` at load `x`. Each route uses just one link, so the load of a link
is the flow on its route. The lemmas below evaluate loads, latencies, feasibility and both notions
of equilibrium in terms of the two route flows, for arbitrary latencies `ℓ`.

Pigou's network `TauCeti.NonatomicGame.pigou` and the network `TauCeti.NonatomicGame.stepLinks`
with step latencies are instances.
-/

public section

namespace TauCeti.NonatomicGame

variable (ℓ : Fin 2 → ℝ → ℝ)

/-- Two parallel links with unit demand and latency `ℓ e x` on the link `e` at load `x`. -/
def twoLinks : NonatomicGame Unit (Fin 2) (fun _ ↦ Fin 2) where
  uses _ p := {p}
  demand _ := 1
  latency := ℓ

/-- Each route of `twoLinks` uses just the corresponding link. -/
@[simp]
theorem twoLinks_uses (k : Unit) (p : Fin 2) : (twoLinks ℓ).uses k p = {p} := (rfl)

/-- The single commodity of `twoLinks` has unit demand. -/
@[simp]
theorem twoLinks_demand (k : Unit) : (twoLinks ℓ).demand k = 1 := (rfl)

/-- The latencies of `twoLinks ℓ` are given by `ℓ`. -/
@[simp]
theorem twoLinks_latency : (twoLinks ℓ).latency = ℓ := (rfl)

/-- Each link of `twoLinks` carries exactly the flow on its own route. -/
@[simp]
theorem load_twoLinks (f : Unit → Fin 2 → ℝ) (e : Fin 2) : (twoLinks ℓ).load f e = f () e := by
  simp [load_def, Finset.filter_eq]

/-- Each route of `twoLinks` costs the latency of its single link at the flow on that route. -/
@[simp]
theorem routeLatency_twoLinks (f : Unit → Fin 2 → ℝ) (k : Unit) (p : Fin 2) :
    (twoLinks ℓ).routeLatency f k p = ℓ p (f () p) := by
  simp [routeLatency_def]

/-- A flow in `twoLinks` is feasible exactly when the two route flows are nonnegative and sum to
one. -/
@[simp]
theorem isFeasible_twoLinks_iff (f : Unit → Fin 2 → ℝ) :
    (twoLinks ℓ).IsFeasible f ↔ 0 ≤ f () 0 ∧ 0 ≤ f () 1 ∧ f () 0 + f () 1 = 1 := by
  simp [isFeasible_iff, Unique.forall_iff, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

/-- A flow in `twoLinks` is a Wardrop equilibrium exactly when it is feasible and each link
carrying positive flow costs at most as much per unit as the other. -/
@[simp]
theorem isWardrop_twoLinks_iff (f : Unit → Fin 2 → ℝ) :
    (twoLinks ℓ).IsWardrop f ↔ (twoLinks ℓ).IsFeasible f ∧
      (0 < f () 0 → ℓ 0 (f () 0) ≤ ℓ 1 (f () 1)) ∧
      (0 < f () 1 → ℓ 1 (f () 1) ≤ ℓ 0 (f () 0)) := by
  simp [isWardrop_iff, Unique.forall_iff, Fin.forall_fin_two]

/-- A flow in `twoLinks` is at Nash equilibrium exactly when it is feasible and no positive amount
of the flow on a link would have a lower latency after moving to the other link. -/
@[simp]
theorem isNashFlow_twoLinks_iff (f : Unit → Fin 2 → ℝ) :
    (twoLinks ℓ).IsNashFlow f ↔ (twoLinks ℓ).IsFeasible f ∧
      (∀ t ∈ Set.Ioc 0 (f () 0), ℓ 0 (f () 0) ≤ ℓ 1 (f () 1 + t)) ∧
      (∀ t ∈ Set.Ioc 0 (f () 1), ℓ 1 (f () 1) ≤ ℓ 0 (f () 0 + t)) := by
  simp [isNashFlow_iff, Unique.forall_iff, Fin.forall_fin_two, Pi.single_apply]

/-- The total latency of a flow in `twoLinks` is the sum over the links of the flow times the
latency. -/
@[simp]
theorem totalLatency_twoLinks (f : Unit → Fin 2 → ℝ) :
    (twoLinks ℓ).totalLatency f = f () 0 * ℓ 0 (f () 0) + f () 1 * ℓ 1 (f () 1) := by
  simp [totalLatency_def, Fin.sum_univ_two]

end TauCeti.NonatomicGame
