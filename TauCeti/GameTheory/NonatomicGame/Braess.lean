/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.NonatomicGame

/-!
# Braess's paradox

One unit of demand travels from `s` to `t` through a network with intermediate vertices `v` and
`w`. The links `s → v` and `w → t` have latency `x` at load `x`, the links `s → w` and `v → t`
have constant latency `1`, and the link `v → w` is free. The routes are `s → v → t`, `s → w → t`
and `s → v → w → t`. This is the game `TauCeti.NonatomicGame.braess`. Closing the link `v → w`
leaves the first two routes, which form the game `TauCeti.NonatomicGame.braessClosed`.

With the free link open, the only Wardrop equilibrium sends all demand along `s → v → w → t`
(`TauCeti.NonatomicGame.isWardrop_braess_iff`), with total latency `2`. With the link closed, the
only equilibrium splits the demand equally (`TauCeti.NonatomicGame.isWardrop_braessClosed_iff`),
with total latency `3/2`. So opening a free link multiplies the total latency at equilibrium by
`4/3` (`TauCeti.NonatomicGame.totalLatency_braess_eq_mul_totalLatency_braessClosed`).

The equal split is also a feasible flow of the open network, where it has the least total latency
(`TauCeti.NonatomicGame.isMinOn_totalLatency_braess`) but is not an equilibrium. Against this flow
the equilibrium of the open network attains the factor `4/3` of
`TauCeti.NonatomicGame.totalLatency_le_of_affine`
(`TauCeti.NonatomicGame.totalLatency_braess_eq_mul_totalLatency_half`).

## References

* D. Braess, *Über ein Paradoxon aus der Verkehrsplanung* (1968), for the paradox. The paper was
  not consulted.
* T. Roughgarden, *Selfish Routing* (2002), and T. Roughgarden and É. Tardos, *How Bad Is Selfish
  Routing?* (2002), for the affine bound.
* The sequence of lemmas computing each network from its route flows, and the proofs of the
  feasibility characterizations, follow `TauCeti.GameTheory.NonatomicGame.Pigou`, which treats
  Pigou's network.
-/

public section

namespace TauCeti.NonatomicGame

/-- Braess's network with unit demand. The resources `0, 1, 2, 3, 4` are the links `s → v`,
`s → w`, `v → t`, `w → t` and `v → w`, with latencies `x, 1, 1, x, 0` at load `x`. The routes
`0, 1, 2` are `s → v → t`, `s → w → t` and `s → v → w → t`. -/
def braess : NonatomicGame Unit (Fin 5) (fun _ ↦ Fin 3) where
  uses _ := ![{0, 2}, {1, 3}, {0, 4, 3}]
  demand _ := 1
  latency e x := ![x, 1, 1, x, 0] e

/-- Braess's network with the link `v → w` closed: the routes `0` and `1` of
`TauCeti.NonatomicGame.braess`, which are the ones that avoid this link, with the same demand and
latencies. -/
def braessClosed : NonatomicGame Unit (Fin 5) (fun _ ↦ Fin 2) where
  uses k p := braess.uses k p.castSucc
  demand := braess.demand
  latency := braess.latency

section Open

/-- The links on the three routes of Braess's network. -/
@[simp]
theorem braess_uses (k : Unit) : braess.uses k = ![{0, 2}, {1, 3}, {0, 4, 3}] := (rfl)

/-- The single commodity of Braess's network has unit demand. -/
@[simp]
theorem braess_demand (k : Unit) : braess.demand k = 1 := (rfl)

/-- The latencies of the five links of Braess's network at load `x`. -/
@[simp]
theorem braess_latency (e : Fin 5) (x : ℝ) : braess.latency e x = ![x, 1, 1, x, 0] e := (rfl)

variable (f : Unit → Fin 3 → ℝ)

/-- The loads of the five links of Braess's network in terms of the route flows. -/
@[simp]
theorem load_braess :
    braess.load f = ![f () 0 + f () 2, f () 1, f () 0, f () 1 + f () 2, f () 2] := by
  funext e
  fin_cases e <;> simp [load_def, Finset.sum_filter, Fin.sum_univ_three]

/-- The latencies of the three routes of Braess's network in terms of the route flows. -/
@[simp]
theorem routeLatency_braess (k : Unit) :
    braess.routeLatency f k =
      ![f () 0 + f () 2 + 1, 1 + (f () 1 + f () 2), f () 0 + f () 2 + (f () 1 + f () 2)] := by
  funext p
  fin_cases p <;> simp [routeLatency_def]

/-- A flow in Braess's network is feasible exactly when the three route flows are nonnegative
and sum to one. -/
@[simp]
theorem isFeasible_braess_iff :
    braess.IsFeasible f ↔
      0 ≤ f () 0 ∧ 0 ≤ f () 1 ∧ 0 ≤ f () 2 ∧ f () 0 + f () 1 + f () 2 = 1 := by
  simp [isFeasible_iff, Unique.forall_iff, Fin.forall_fin_succ, Fin.sum_univ_three, and_assoc]

/-- The only Wardrop equilibrium of Braess's network sends all demand along
`s → v → w → t`. -/
@[simp]
theorem isWardrop_braess_iff : braess.IsWardrop f ↔ f = fun _ ↦ ![0, 0, 1] := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨h0, h1, _, hsum⟩ := (isFeasible_braess_iff f).1 h.toIsFeasible
    have h02 := h.routeLatency_le () 0 2
    have h12 := h.routeLatency_le () 1 2
    simp only [routeLatency_braess, Matrix.cons_val] at h02 h12
    have e0 : f () 0 = 0 := by grind
    have e1 : f () 1 = 0 := by grind
    funext k p
    fin_cases p <;> simp <;> linarith
  · rintro rfl
    simp [isWardrop_iff, Fin.forall_fin_succ]

/-- The total latency of Braess's network in terms of the route flows. -/
@[simp]
theorem totalLatency_braess :
    braess.totalLatency f =
      (f () 0 + f () 2) ^ 2 + f () 1 + f () 0 + (f () 1 + f () 2) ^ 2 := by
  simp [totalLatency_def, Fin.sum_univ_five, sq]

end Open

section Closed

/-- The closed network keeps the first two routes of Braess's network. -/
@[simp]
theorem braessClosed_uses (k : Unit) (p : Fin 2) :
    braessClosed.uses k p = braess.uses k p.castSucc := (rfl)

/-- Closing the link does not change the demand. -/
@[simp]
theorem braessClosed_demand : braessClosed.demand = braess.demand := (rfl)

/-- Closing the link does not change the latencies. -/
@[simp]
theorem braessClosed_latency : braessClosed.latency = braess.latency := (rfl)

/-- The first two routes of Braess's network are the ones that avoid the link `v → w`. -/
theorem four_notMem_braess_uses_iff (k : Unit) (p : Fin 3) :
    4 ∉ braess.uses k p ↔ p ∈ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
  fin_cases p <;> simp

variable (f : Unit → Fin 2 → ℝ)

/-- The loads of the five links in terms of the two route flows when the link `v → w` is
closed. -/
@[simp]
theorem load_braessClosed :
    braessClosed.load f = ![f () 0, f () 1, f () 0, f () 1, 0] := by
  funext e
  fin_cases e <;> simp [load_def, Finset.sum_filter, Fin.sum_univ_two]

/-- The latencies of the two routes when the link `v → w` is closed. -/
@[simp]
theorem routeLatency_braessClosed (k : Unit) :
    braessClosed.routeLatency f k = ![f () 0 + 1, 1 + f () 1] := by
  funext p
  fin_cases p <;> simp [routeLatency_def]

/-- A flow in the closed network is feasible exactly when the two route flows are nonnegative
and sum to one. -/
@[simp]
theorem isFeasible_braessClosed_iff :
    braessClosed.IsFeasible f ↔ 0 ≤ f () 0 ∧ 0 ≤ f () 1 ∧ f () 0 + f () 1 = 1 := by
  simp [isFeasible_iff, Unique.forall_iff, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

/-- The only Wardrop equilibrium of the closed network splits the demand equally. -/
@[simp]
theorem isWardrop_braessClosed_iff : braessClosed.IsWardrop f ↔ f = fun _ _ ↦ 1 / 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨_, h1, hsum⟩ := (isFeasible_braessClosed_iff f).1 h.toIsFeasible
    have h01 := h.routeLatency_le () 0 1
    have h10 := h.routeLatency_le () 1 0
    simp only [routeLatency_braessClosed, Matrix.cons_val] at h01 h10
    have e0 : f () 0 = 1 / 2 := by grind
    funext k p
    fin_cases p <;> simp <;> linarith
  · rintro rfl
    norm_num [isWardrop_iff, Fin.forall_fin_two]

/-- The total latency of the closed network in terms of the two route flows. -/
@[simp]
theorem totalLatency_braessClosed :
    braessClosed.totalLatency f = f () 0 ^ 2 + f () 1 + f () 0 + f () 1 ^ 2 := by
  simp [totalLatency_def, Fin.sum_univ_five, sq]

end Closed

section Paradox

/-- A Wardrop equilibrium of Braess's network has total latency `2`. -/
theorem IsWardrop.totalLatency_braess_eq {f : Unit → Fin 3 → ℝ} (hf : braess.IsWardrop f) :
    braess.totalLatency f = 2 := by
  rw [(isWardrop_braess_iff f).1 hf]
  norm_num

/-- A Wardrop equilibrium of the closed network has total latency `3/2`. -/
theorem IsWardrop.totalLatency_braessClosed_eq {f : Unit → Fin 2 → ℝ}
    (hf : braessClosed.IsWardrop f) : braessClosed.totalLatency f = 3 / 2 := by
  rw [(isWardrop_braessClosed_iff f).1 hf]
  norm_num

/-- **Braess's paradox**: opening the free link `v → w` multiplies the total latency at
equilibrium by `4/3`. -/
theorem totalLatency_braess_eq_mul_totalLatency_braessClosed {f : Unit → Fin 3 → ℝ}
    {g : Unit → Fin 2 → ℝ} (hf : braess.IsWardrop f) (hg : braessClosed.IsWardrop g) :
    braess.totalLatency f = 4 / 3 * braessClosed.totalLatency g := by
  rw [hf.totalLatency_braess_eq, hg.totalLatency_braessClosed_eq]
  norm_num

/-- The equilibrium of Braess's network attains the factor `4/3` of
`TauCeti.NonatomicGame.totalLatency_le_of_affine` against the equal split between the routes
`s → v → t` and `s → w → t`. -/
theorem totalLatency_braess_eq_mul_totalLatency_half {f : Unit → Fin 3 → ℝ}
    (hf : braess.IsWardrop f) :
    braess.totalLatency f = 4 / 3 * braess.totalLatency (fun _ ↦ ![1 / 2, 1 / 2, 0]) := by
  rw [hf.totalLatency_braess_eq]
  norm_num

/-- The equal split between the routes `s → v → t` and `s → w → t` has the least total latency
among the feasible flows of Braess's network. -/
theorem isMinOn_totalLatency_braess :
    IsMinOn braess.totalLatency {f | braess.IsFeasible f} (fun _ ↦ ![1 / 2, 1 / 2, 0]) := by
  refine isMinOn_iff.2 fun g hg ↦ ?_
  have hf := (isWardrop_braess_iff _).2 rfl
  have h := braess.totalLatency_le_of_affine ![1, 0, 0, 1, 0] ![0, 1, 1, 0, 0]
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) hf hg
  rw [totalLatency_braess_eq_mul_totalLatency_half hf] at h
  linarith only [h]

end Paradox

end TauCeti.NonatomicGame
