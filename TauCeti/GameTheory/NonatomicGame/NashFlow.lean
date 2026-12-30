/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.NonatomicGame.Pigou

/-!
# Flows at Nash equilibrium in nonatomic congestion games

There are two notions of equilibrium for a nonatomic congestion game. A Wardrop equilibrium
(`TauCeti.NonatomicGame.IsWardrop`) uses only routes that have the least latency at the current
loads. A flow at Nash equilibrium (`TauCeti.NonatomicGame.IsNashFlow`) is one in which no positive
amount of flow on a route lowers its latency by moving together to another route of the same
commodity. Here the new route is evaluated at the loads after the move.

For latencies that are nondecreasing and continuous from the right the two notions agree. For
nondecreasing latencies with jumps every Wardrop equilibrium is a flow at Nash equilibrium, but
not conversely, and two flows at Nash equilibrium can differ in their total latency.

## Main definitions

* `TauCeti.NonatomicGame.IsNashFlow G f`: the flow `f` is at Nash equilibrium.
* `TauCeti.NonatomicGame.stepLinks`: two parallel links whose latencies jump at load `1/3`.

## Main statements

* `TauCeti.NonatomicGame.IsWardrop.isNashFlow`: for nondecreasing latencies, a Wardrop
  equilibrium is a flow at Nash equilibrium.
* `TauCeti.NonatomicGame.IsNashFlow.isWardrop`: a flow at Nash equilibrium is a Wardrop
  equilibrium if the latencies are continuous from the right at its loads.
* `TauCeti.NonatomicGame.isNashFlow_iff_isWardrop`: the two notions agree under both hypotheses.
* `TauCeti.NonatomicGame.isNashFlow_stepLinks_iff` and
  `TauCeti.NonatomicGame.isWardrop_stepLinks_iff`: in `stepLinks`, a feasible flow is at Nash
  equilibrium exactly when the first link carries between `1/3` and `2/3`, and is a Wardrop
  equilibrium exactly when these inequalities are strict.
* `TauCeti.NonatomicGame.image_totalLatency_isNashFlow_stepLinks`: the flows at Nash equilibrium
  of `stepLinks` have the total latencies `2/3`, `5/6` and `1`, of which only `1` occurs at a
  Wardrop equilibrium (`TauCeti.NonatomicGame.totalLatency_stepLinks_of_isWardrop`).
* `TauCeti.NonatomicGame.not_isNashFlow_pigou`: Pigou's network has no flow at Nash equilibrium
  if the latency of the second link is less than `1` below load `1` and greater than `1` there.

## References

* T. Roughgarden, *Selfish Routing*, PhD thesis, Cornell University (2002): Definition 2.2.1 for
  flows at Nash equilibrium, Proposition 2.2.2 for the comparison with the Wardrop condition, and
  Propositions B.1.1 and B.1.2 for the examples with discontinuous latencies. The thesis was not
  consulted.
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

/-- Moving the amount `t` from the route `p` to the route `q` raises the load of the resources
of `q` by `t` and lowers the load of the resources of `p` by `t`. -/
theorem load_add_smul_single_sub_single (G : NonatomicGame K E P) (f : ∀ k, P k → ℝ) {k : K}
    (p q : P k) (t : ℝ) (e : E) :
    G.load (f + t • (Pi.single k (Pi.single q 1 - Pi.single p 1) : ∀ i, P i → ℝ)) e =
      G.load f e + t * ((if e ∈ G.uses k q then 1 else 0) - if e ∈ G.uses k p then 1 else 0) := by
  simp [Pi.single_sub]

omit [∀ k, Fintype (P k)] [Fintype K] in
/-- Moving the amount `t` from the route `p` to the route `q` changes the flow on
their commodity only on these two routes: `q` gains `t` and `p` loses `t`. -/
private theorem add_smul_single_sub_single_apply (f : ∀ k, P k → ℝ) {k : K} (p q r : P k) (t : ℝ) :
    (f + t • (Pi.single k (Pi.single q 1 - Pi.single p 1) : ∀ i, P i → ℝ)) k r =
      f k r + t * ((if r = q then 1 else 0) - if r = p then 1 else 0) := by
  simp [Pi.single_apply]

/-- Moving flow to the route `q` does not lower the load of any resource of `q`. -/
private theorem load_le_load_add_smul {k : K} (p : P k) {q : P k} {t : ℝ} (ht : 0 ≤ t) {e : E}
    (he : e ∈ G.uses k q) : G.load f e ≤
      G.load (f + t • (Pi.single k (Pi.single q 1 - Pi.single p 1) : ∀ i, P i → ℝ)) e := by
  rw [load_add_smul_single_sub_single, ite_eq_left he]
  split_ifs <;> linarith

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
    (load_le_load_add_smul p ht.1.le he)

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
    (tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun t ht ↦ ⟨load_le_load_add_smul p ht.1.le he,
      ((hf.add_smul_single_sub_single q ⟨ht.1.le, ht.2⟩).load_mem_Icc e).2⟩⟩)
  simp only [load_add_smul_single_sub_single]
  exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))

/-- For latencies that are nondecreasing and continuous from the right between zero and aggregate
demand, a flow is at Nash equilibrium exactly when it is a Wardrop equilibrium. -/
theorem isNashFlow_iff_isWardrop
    (hmono : ∀ e ∈ G.resources, MonotoneOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hcont : ∀ e ∈ G.resources, ∀ x ∈ Set.Icc 0 (∑ k, G.demand k),
      ContinuousWithinAt (G.latency e) (Set.Icc x (∑ k, G.demand k)) x) :
    G.IsNashFlow f ↔ G.IsWardrop f :=
  ⟨fun hf ↦ hf.isWardrop fun e he ↦ hcont e he _ (hf.load_mem_Icc e), IsWardrop.isNashFlow hmono⟩

/-! ## Pigou's network -/

section Pigou

variable {ℓ : ℝ → ℝ} {f : Unit → Fin 2 → ℝ}

/-- A feasible flow in Pigou's network is at Nash equilibrium exactly when moving flow to the
second link never makes that link cheaper than the first, and the second link, if used, costs at
most as much as the first. -/
theorem isNashFlow_pigou_iff : (pigou ℓ).IsNashFlow f ↔ (pigou ℓ).IsFeasible f ∧
    (∀ t ∈ Set.Ioc 0 (f () 0), 1 ≤ ℓ (f () 1 + t)) ∧ (0 < f () 1 → ℓ (f () 1) ≤ 1) := by
  simp only [isNashFlow_iff, routeLatency_pigou, pigou_latency, add_smul_single_sub_single_apply,
    Unique.forall_iff, PUnit.default_eq_unit, Fin.forall_fin_two, Set.mem_Ioc]
  grind

/-- Pigou's network has no flow at Nash equilibrium if the latency of the second link is less than
`1` at the loads below the demand and greater than `1` at the demand. -/
theorem not_isNashFlow_pigou (hlt : ∀ x ∈ Set.Ico 0 1, ℓ x < 1) (h1 : 1 < ℓ 1) :
    ¬ (pigou ℓ).IsNashFlow f := by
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
example : ¬ (pigou fun x ↦ if x < 1 then x else 2).IsNashFlow f :=
  not_isNashFlow_pigou (fun x hx ↦ by simp [hx.2]) (by norm_num)

end Pigou

/-! ## Two links with step latencies -/

/-- Two parallel links with unit demand. The latency of the first link is `0` up to load `1/3` and
`1` above it, and that of the second link is `1/2` up to load `1/3` and `1` above it. -/
noncomputable def stepLinks : NonatomicGame Unit (Fin 2) (fun _ ↦ Fin 2) where
  uses _ p := {p}
  demand _ := 1
  latency e x := if x ≤ 1 / 3 then (if e = 0 then 0 else 1 / 2) else 1

/-- Each route of `stepLinks` uses just the corresponding link. -/
@[simp]
theorem stepLinks_uses (k : Unit) (p : Fin 2) : stepLinks.uses k p = {p} := (rfl)

/-- The single commodity of `stepLinks` has unit demand. -/
@[simp]
theorem stepLinks_demand (k : Unit) : stepLinks.demand k = 1 := (rfl)

/-- Both latencies of `stepLinks` jump to `1` just above the load `1/3`. -/
theorem stepLinks_latency (e : Fin 2) (x : ℝ) :
    stepLinks.latency e x = if x ≤ 1 / 3 then (if e = 0 then 0 else 1 / 2) else 1 := (rfl)

/-- The latencies of `stepLinks` are nondecreasing. -/
theorem monotone_stepLinks_latency (e : Fin 2) : Monotone (stepLinks.latency e) := by
  intro x y hxy
  simp only [stepLinks_latency]
  split_ifs <;> linarith

section StepLinks

variable {f : Unit → Fin 2 → ℝ}

/-- Each link of `stepLinks` carries exactly the flow on its own route. -/
@[simp]
theorem load_stepLinks (f : Unit → Fin 2 → ℝ) (e : Fin 2) : stepLinks.load f e = f () e := by
  simp [load_def, Finset.filter_eq]

/-- Each route of `stepLinks` costs the latency of its single link at the flow on that route. -/
@[simp]
theorem routeLatency_stepLinks (f : Unit → Fin 2 → ℝ) (k : Unit) (p : Fin 2) :
    stepLinks.routeLatency f k p = stepLinks.latency p (f () p) := by
  simp [routeLatency_def]

/-- A flow in `stepLinks` is feasible exactly when the two route flows are nonnegative and sum to
one. -/
@[simp]
theorem isFeasible_stepLinks_iff :
    stepLinks.IsFeasible f ↔ 0 ≤ f () 0 ∧ 0 ≤ f () 1 ∧ f () 0 + f () 1 = 1 := by
  simp [isFeasible_iff, Unique.forall_iff, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

/-- A feasible flow in `stepLinks` is a Wardrop equilibrium exactly when each link carries more
than `1/3`. -/
theorem isWardrop_stepLinks_iff :
    stepLinks.IsWardrop f ↔ stepLinks.IsFeasible f ∧ f () 0 ∈ Set.Ioo (1 / 3) (2 / 3) := by
  simp only [isWardrop_iff, isFeasible_stepLinks_iff, routeLatency_stepLinks, stepLinks_latency,
    Unique.forall_iff, Fin.forall_fin_two, Set.mem_Ioo]
  grind

/-- A feasible flow in `stepLinks` is at Nash equilibrium exactly when each link carries at least
`1/3`. -/
theorem isNashFlow_stepLinks_iff :
    stepLinks.IsNashFlow f ↔ stepLinks.IsFeasible f ∧ f () 0 ∈ Set.Icc (1 / 3) (2 / 3) := by
  simp only [isNashFlow_iff, isFeasible_stepLinks_iff, routeLatency_stepLinks, stepLinks_latency,
    add_smul_single_sub_single_apply, Unique.forall_iff, PUnit.default_eq_unit, Fin.forall_fin_two,
    Set.mem_Ioc, Set.mem_Icc]
  refine ⟨fun ⟨hf, ⟨_, h01⟩, h10, _⟩ ↦ ⟨hf, ?_⟩, by grind⟩
  -- A link with flow below `1/3` attracts a small amount from the other link.
  have h01 := h01 ((1 / 3 - f () 1) / 2)
  have h10 := h10 ((1 / 3 - f () 0) / 2)
  grind

/-- The total latency of `stepLinks` is `2/3` at the flow `(1/3, 2/3)`. -/
theorem totalLatency_stepLinks_one_third :
    stepLinks.totalLatency (fun _ ↦ ![1 / 3, 2 / 3]) = 2 / 3 := by
  norm_num [totalLatency_def, Fin.sum_univ_two, stepLinks_latency]

/-- The total latency of `stepLinks` is `5/6` at the flow `(2/3, 1/3)`. -/
theorem totalLatency_stepLinks_two_thirds :
    stepLinks.totalLatency (fun _ ↦ ![2 / 3, 1 / 3]) = 5 / 6 := by
  norm_num [totalLatency_def, Fin.sum_univ_two, stepLinks_latency]

/-- Every Wardrop equilibrium of `stepLinks` has total latency `1`. -/
theorem totalLatency_stepLinks_of_isWardrop (hf : stepLinks.IsWardrop f) :
    stepLinks.totalLatency f = 1 := by
  obtain ⟨hfeas, h⟩ := isWardrop_stepLinks_iff.1 hf
  simp only [isFeasible_stepLinks_iff, Set.mem_Ioo] at hfeas h
  simp only [totalLatency_def, Fin.sum_univ_two, load_stepLinks, stepLinks_latency]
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
      norm_num [totalLatency_def, Fin.sum_univ_two, stepLinks_latency, ← h, h']
    rcases h1.eq_or_lt with h | h1
    · have h' : f () 1 = 1 / 3 := by linarith
      norm_num [totalLatency_def, Fin.sum_univ_two, stepLinks_latency, h, h']
    · exact .inr (.inr (totalLatency_stepLinks_of_isWardrop
        (isWardrop_stepLinks_iff.2 ⟨hfeas, h0, h1⟩)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, by norm_num [isNashFlow_stepLinks_iff], totalLatency_stepLinks_one_third⟩
    · exact ⟨_, by norm_num [isNashFlow_stepLinks_iff], totalLatency_stepLinks_two_thirds⟩
    · refine ⟨fun _ _ ↦ 1 / 2, by norm_num [isNashFlow_stepLinks_iff],
        totalLatency_stepLinks_of_isWardrop ?_⟩
      norm_num [isWardrop_stepLinks_iff]

end StepLinks

end TauCeti.NonatomicGame
