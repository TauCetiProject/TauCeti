/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.NonatomicGame.Basic

/-!
# Sharpness of the affine Wardrop bound

In `TauCeti.NonatomicGame.pigou`, a unit of demand can take either a link of constant
latency `1` or a link whose latency is its load. Sending everything along the second link
is a Wardrop equilibrium (`TauCeti.NonatomicGame.isWardrop_pigou`). The total latency
is `1` at this equilibrium and `3/4` at the feasible equal split
(`TauCeti.NonatomicGame.totalLatency_pigou_zero_one` and
`TauCeti.NonatomicGame.totalLatency_pigou_half`).

For affine latencies with nonnegative coefficients,
`TauCeti.NonatomicGame.isLeast_affine_wardrop_bound` shows that the factor `4/3` in
`TauCeti.NonatomicGame.totalLatency_le_of_affine` is optimal even with one commodity,
two routes and two resources. The comparison with every feasible flow also covers
flows of zero total latency.

## References

* A. C. Pigou, *The Economics of Welfare* (1920), for the two-road model.
* T. Roughgarden and É. Tardos, *How Bad Is Selfish Routing?* (2002), for the affine bound.
  See also T. Roughgarden, *Selfish Routing* (2002), Theorem 3.2.6.
-/

public section

namespace TauCeti.NonatomicGame

/-- Pigou's network has unit demand and two parallel links with latencies `1` and `x`. -/
def pigou : NonatomicGame Unit (Fin 2) (fun _ ↦ Fin 2) where
  uses _ p := {p}
  demand _ := 1
  latency e x := if e = 0 then 1 else x

/-- Each route in Pigou's network uses just the corresponding link. -/
@[simp]
theorem pigou_uses (k : Unit) (p : Fin 2) : pigou.uses k p = {p} := (rfl)

/-- The single commodity in Pigou's network has unit demand. -/
@[simp]
theorem pigou_demand (k : Unit) : pigou.demand k = 1 := (rfl)

/-- The first link has constant latency one and the second has latency equal to its load. -/
@[simp]
theorem pigou_latency (e : Fin 2) (x : ℝ) :
    pigou.latency e x = if e = 0 then 1 else x := (rfl)

/-- Each link in Pigou's network carries exactly the flow on its own route. -/
@[simp]
theorem load_pigou (f : Unit → Fin 2 → ℝ) (e : Fin 2) : pigou.load f e = f () e := by
  simp [load_def, Finset.filter_eq]

/-- Sending the entire demand along the second link is a Wardrop equilibrium. -/
@[simp]
theorem isWardrop_pigou : pigou.IsWardrop (fun _ ↦ ![0, 1]) := by
  simp [isWardrop_iff, isFeasible_iff, routeLatency_def, Fin.forall_fin_two, Fin.sum_univ_two]

/-- An equal split meets the unit demand in Pigou's network. -/
@[simp↓]
theorem isFeasible_pigou_half : pigou.IsFeasible (fun _ _ ↦ 1 / 2) := by
  norm_num [isFeasible_iff, Fin.sum_univ_two]

/-- The total latency of a flow `(u, v)` in Pigou's network is `u + v²`. -/
theorem totalLatency_pigou (f : Unit → Fin 2 → ℝ) :
    pigou.totalLatency f = f () 0 + f () 1 ^ 2 := by
  simp [totalLatency_def, Fin.sum_univ_two, sq]

/-- The Wardrop flow `(0, 1)` in Pigou's network costs one. -/
@[simp]
theorem totalLatency_pigou_zero_one : pigou.totalLatency (fun _ ↦ ![0, 1]) = 1 := by
  simp [totalLatency_pigou]

/-- The equal split in Pigou's network costs three quarters. -/
@[simp↓]
theorem totalLatency_pigou_half : pigou.totalLatency (fun _ _ ↦ 1 / 2) = 3 / 4 := by
  norm_num [totalLatency_pigou]

/-- For one commodity, two routes and two resources with affine latencies of nonnegative
slope and intercept, `4/3` is the least uniform factor bounding the total latency of a
Wardrop equilibrium by that of any feasible flow. -/
theorem isLeast_affine_wardrop_bound :
    IsLeast {c : ℝ | ∀ (G : NonatomicGame Unit (Fin 2) (fun _ ↦ Fin 2))
        (α β : Fin 2 → ℝ), (∀ e, 0 ≤ α e) → (∀ e, 0 ≤ β e) →
        (∀ e x, G.latency e x = α e * x + β e) →
        ∀ f g : Unit → Fin 2 → ℝ, G.IsWardrop f → G.IsFeasible g →
          G.totalLatency f ≤ c * G.totalLatency g} (4 / 3) := by
  refine ⟨fun G α β hα hβ hG _ _ hf hg ↦ G.totalLatency_le_of_affine α β hα hβ hG hf hg, ?_⟩
  intro c hc
  have hbound : 1 ≤ c * (3 / 4) := by
    rw [← totalLatency_pigou_zero_one, ← totalLatency_pigou_half]
    refine hc pigou ![0, 1] ![1, 0] ?_ ?_ ?_ _ _ isWardrop_pigou isFeasible_pigou_half <;>
      simp [Fin.forall_fin_two]
  linarith only [hbound]

end TauCeti.NonatomicGame
