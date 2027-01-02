/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.NonatomicGame.TwoLinks

/-!
# Pigou's network and the sharpness of the affine Wardrop bound

In `TauCeti.NonatomicGame.pigou ℓ`, a unit of demand can take either a link of constant
latency `1` or a link of latency `ℓ x` at load `x`. Each route uses just one link, so
`TauCeti.NonatomicGame.routeLatency_pigou` evaluates its latency at the flow on that route.
The flow `(u, v)` costs `u + v * ℓ v` by `TauCeti.NonatomicGame.totalLatency_pigou`.
Its Beckmann potential is `u` plus the integral of `ℓ` from `0` to `v`, by
`TauCeti.NonatomicGame.beckmann_pigou`.
`TauCeti.NonatomicGame.isFeasible_pigou_iff` and `TauCeti.NonatomicGame.isWardrop_pigou_iff`
characterize feasibility and equilibrium in terms of the two route flows.
Sending all demand along the second link is a Wardrop equilibrium exactly when `ℓ 1 ≤ 1`
(`TauCeti.NonatomicGame.isWardrop_pigou_zero_one_iff`).
`TauCeti.NonatomicGame.isNashFlow_pigou_iff` characterizes the flows at Nash equilibrium, and by
`TauCeti.NonatomicGame.not_isNashFlow_pigou` there are none if `ℓ` is less than `1` at positive
loads below `1` and greater than `1` at load `1`.

For `ℓ = id`, the flow `(0, 1)` is the only Wardrop equilibrium
(`TauCeti.NonatomicGame.isWardrop_pigou_id_iff`), and the equal split is the only feasible flow
of least total latency (`TauCeti.NonatomicGame.isMinOn_totalLatency_pigou_id_iff`). The total
latency is `1` at the equilibrium and `3/4` at the equal split
(`TauCeti.NonatomicGame.totalLatency_pigou_zero_one` and
`TauCeti.NonatomicGame.totalLatency_pigou_half`), so the equilibrium costs `4/3` times the
optimum (`TauCeti.NonatomicGame.totalLatency_pigou_id_eq_mul`).

For affine latencies with nonnegative coefficients,
`TauCeti.NonatomicGame.isLeast_affine_wardrop_bound` shows that the factor `4/3` in
`TauCeti.NonatomicGame.totalLatency_le_of_affine` is optimal even with one commodity,
two routes and two resources. The comparison with every feasible flow also covers
flows of zero total latency.

## References

* A. C. Pigou, *The Economics of Welfare* (1920), for the two-road model.
* T. Roughgarden and É. Tardos, *How Bad Is Selfish Routing?* (2002), for the affine bound.
  See also T. Roughgarden, *Selfish Routing* (2002), Theorem 3.2.6, and Proposition B.1.1 for a
  network without a flow at Nash equilibrium. The thesis was not consulted for the latter.
-/

public section

namespace TauCeti.NonatomicGame

variable (ℓ : ℝ → ℝ)

/-- Pigou's network has unit demand and two parallel links with latencies `1` and `ℓ x`
at load `x`. -/
def pigou : NonatomicGame Unit (Fin 2) (fun _ ↦ Fin 2) :=
  twoLinks fun e x ↦ if e = 0 then 1 else ℓ x

/-- Each route in Pigou's network uses just the corresponding link. -/
@[simp]
theorem pigou_uses (k : Unit) (p : Fin 2) : (pigou ℓ).uses k p = {p} := by
  simp [pigou]

/-- The single commodity in Pigou's network has unit demand. -/
@[simp]
theorem pigou_demand (k : Unit) : (pigou ℓ).demand k = 1 := by
  simp [pigou]

/-- The first link has constant latency one and the second has latency function `ℓ`. -/
@[simp]
theorem pigou_latency (e : Fin 2) (x : ℝ) :
    (pigou ℓ).latency e x = if e = 0 then 1 else ℓ x := by
  simp [pigou]

/-- Each link in Pigou's network carries exactly the flow on its own route. -/
@[simp]
theorem load_pigou (f : Unit → Fin 2 → ℝ) (e : Fin 2) : (pigou ℓ).load f e = f () e := by
  simp [pigou]

/-- Each route costs the latency of its single link at the flow on that route. -/
@[simp]
theorem routeLatency_pigou (f : Unit → Fin 2 → ℝ) (k : Unit) (p : Fin 2) :
    (pigou ℓ).routeLatency f k p = (pigou ℓ).latency p (f () p) := by
  simp [pigou]

/-- A flow in Pigou's network is feasible exactly when the two route flows are nonnegative
and sum to one. -/
@[simp]
theorem isFeasible_pigou_iff (f : Unit → Fin 2 → ℝ) :
    (pigou ℓ).IsFeasible f ↔ 0 ≤ f () 0 ∧ 0 ≤ f () 1 ∧ f () 0 + f () 1 = 1 := by
  simp [pigou]

/-- An equal split meets the unit demand in Pigou's network. -/
theorem isFeasible_pigou_half : (pigou ℓ).IsFeasible (fun _ _ ↦ 1 / 2) := by
  norm_num

/-- A flow in Pigou's network is a Wardrop equilibrium exactly when it is feasible
and each link carrying positive flow costs at most as much per unit as the other. -/
@[simp]
theorem isWardrop_pigou_iff (f : Unit → Fin 2 → ℝ) :
    (pigou ℓ).IsWardrop f ↔ (pigou ℓ).IsFeasible f ∧
      (0 < f () 0 → 1 ≤ ℓ (f () 1)) ∧ (0 < f () 1 → ℓ (f () 1) ≤ 1) := by
  simp [pigou]

/-- A flow in Pigou's network is at Nash equilibrium exactly when it is feasible, moving flow to
the second link never makes that link cheaper than the first, and the second link, if used, costs
at most as much per unit as the first. -/
@[simp]
theorem isNashFlow_pigou_iff (f : Unit → Fin 2 → ℝ) :
    (pigou ℓ).IsNashFlow f ↔ (pigou ℓ).IsFeasible f ∧
      (∀ t ∈ Set.Ioc 0 (f () 0), 1 ≤ ℓ (f () 1 + t)) ∧ (0 < f () 1 → ℓ (f () 1) ≤ 1) := by
  simp only [pigou, isNashFlow_twoLinks_iff, Set.mem_Ioc]
  grind

variable {ℓ} in
/-- Pigou's network has no flow at Nash equilibrium if the latency of the second link is less than
`1` at the positive loads below the demand and greater than `1` at the demand. -/
theorem not_isNashFlow_pigou (hlt : ∀ x ∈ Set.Ioo 0 1, ℓ x < 1) (h1 : 1 < ℓ 1)
    (f : Unit → Fin 2 → ℝ) : ¬ (pigou ℓ).IsNashFlow f := by
  rw [isNashFlow_pigou_iff, isFeasible_pigou_iff]
  rintro ⟨⟨h0, h1', hsum⟩, hfirst, hsecond⟩
  rcases h0.eq_or_lt with h | h
  · have hone : f () 1 = 1 := by linarith
    rw [hone] at hsecond
    linarith [hsecond one_pos]
  · have h2 := hlt (f () 1 + f () 0 / 2) ⟨by linarith, by linarith⟩
    linarith [hfirst (f () 0 / 2) ⟨by linarith, by linarith⟩]

/-- The latency of the second link in `not_isNashFlow_pigou` can be nondecreasing: here it is `x`
below load `1` and `2` from load `1` on. -/
example (f : Unit → Fin 2 → ℝ) : ¬ (pigou fun x ↦ if x < 1 then x else 2).IsNashFlow f :=
  not_isNashFlow_pigou (fun x hx ↦ by simp [hx.2]) (by norm_num) f

/-- Sending all demand along the second link is a Wardrop equilibrium exactly when its
latency at unit load is at most the cost of the first link. -/
theorem isWardrop_pigou_zero_one_iff :
    (pigou ℓ).IsWardrop (fun _ ↦ ![0, 1]) ↔ ℓ 1 ≤ 1 := by
  simp

/-- When the second link's latency equals its load, sending the entire demand along it
is the only Wardrop equilibrium. -/
theorem isWardrop_pigou_id_iff {f : Unit → Fin 2 → ℝ} :
    (pigou id).IsWardrop f ↔ f = fun _ ↦ ![0, 1] := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hf, hused, -⟩ := (isWardrop_pigou_iff id f).1 h
    obtain ⟨h0, -, hsum⟩ := (isFeasible_pigou_iff id f).1 hf
    -- If the first link were used, the second would carry less than one unit and cost less.
    have hzero : f () 0 = 0 := h0.eq_of_not_lt' fun hpos ↦ by
      have := hused hpos
      simp only [id_eq] at this
      linarith
    have hone : f () 1 = 1 := by linarith
    funext k p
    fin_cases p <;> simp [hzero, hone]
  · rintro rfl
    exact (isWardrop_pigou_zero_one_iff id).2 le_rfl

/-- The total latency of a flow `(u, v)` in `pigou ℓ` is `u + v * ℓ v`. -/
@[simp]
theorem totalLatency_pigou (f : Unit → Fin 2 → ℝ) :
    (pigou ℓ).totalLatency f = f () 0 + f () 1 * ℓ (f () 1) := by
  simp [pigou]

/-- Beckmann's potential of a flow `(u, v)` in `pigou ℓ` is `u` plus the integral of `ℓ` from
`0` to `v`. -/
@[simp]
theorem beckmann_pigou (f : Unit → Fin 2 → ℝ) :
    (pigou ℓ).beckmann f = f () 0 + ∫ x in (0 : ℝ)..f () 1, ℓ x := by
  simp [beckmann_def, Fin.sum_univ_two]

/-- The Wardrop flow `(0, 1)` in `pigou id` costs one. -/
theorem totalLatency_pigou_zero_one : (pigou id).totalLatency (fun _ ↦ ![0, 1]) = 1 := by
  simp

/-- The equal split in `pigou id` costs three quarters. -/
theorem totalLatency_pigou_half : (pigou id).totalLatency (fun _ _ ↦ 1 / 2) = 3 / 4 := by
  norm_num

/-- The equal split is the only feasible flow of least total latency in `pigou id`. -/
theorem isMinOn_totalLatency_pigou_id_iff {f : Unit → Fin 2 → ℝ} (hf : (pigou id).IsFeasible f) :
    IsMinOn (pigou id).totalLatency {g | (pigou id).IsFeasible g} f ↔ f = fun _ _ ↦ 1 / 2 := by
  -- A feasible flow `(u, v)` costs `(v - 1/2) ^ 2` more than the equal split.
  have key {g : Unit → Fin 2 → ℝ} (hg : (pigou id).IsFeasible g) :
      (pigou id).totalLatency g = 3 / 4 + (g () 1 - 1 / 2) ^ 2 := by
    obtain ⟨-, -, hsum⟩ := (isFeasible_pigou_iff id g).1 hg
    rw [totalLatency_pigou, id_eq]
    linear_combination hsum
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := isMinOn_iff.1 hmin _ (isFeasible_pigou_half id)
    rw [totalLatency_pigou_half, key hf] at hle
    have hsq : (f () 1 - 1 / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have hone : f () 1 = 1 / 2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)
    obtain ⟨-, -, hsum⟩ := (isFeasible_pigou_iff id f).1 hf
    have hzero : f () 0 = 1 / 2 := by linarith
    funext k p
    fin_cases p <;> simp [hzero, hone]
  · rintro rfl
    refine isMinOn_iff.2 fun g hg ↦ ?_
    rw [totalLatency_pigou_half, key hg]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- In `pigou id`, a Wardrop equilibrium costs `4/3` times a feasible flow of least total
latency. -/
theorem totalLatency_pigou_id_eq_mul {f g : Unit → Fin 2 → ℝ} (hf : (pigou id).IsWardrop f)
    (hg : (pigou id).IsFeasible g)
    (hmin : IsMinOn (pigou id).totalLatency {h | (pigou id).IsFeasible h} g) :
    (pigou id).totalLatency f = 4 / 3 * (pigou id).totalLatency g := by
  rw [isWardrop_pigou_id_iff.1 hf, (isMinOn_totalLatency_pigou_id_iff hg).1 hmin,
    totalLatency_pigou_zero_one, totalLatency_pigou_half]
  norm_num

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
    refine hc (pigou id) ![0, 1] ![1, 0] ?_ ?_ ?_ _ _ (isWardrop_pigou_id_iff.2 rfl)
      (isFeasible_pigou_half id) <;>
      simp [Fin.forall_fin_two]
  linarith only [hbound]

end TauCeti.NonatomicGame
