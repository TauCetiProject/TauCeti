/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Combinatorics.ElectricalNetwork.EquilibriumHittingTime
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Birth–death chains: networks on a path

A **birth–death chain** on the states `0, 1, …, n` is a random walk that moves only between
neighbouring states. Every such chain that can move between all neighbours is the random walk of
an electrical network `N` on `Fin (n + 1)` whose graph is the path `0 — 1 — ⋯ — n`
(`N.graph = SimpleGraph.pathGraph (n + 1)`): the conductance `c(k, k + 1)` of each edge is
positive, distinct states that are not neighbours have conductance `0`, and loops `c(k, k)`, which
make the chain stay put, are allowed. The resistance of the edge from `k` to `k + 1` is
`r k = 1 / c(k, k + 1)`.

On such a network the potential theory between two states is explicit, because a function on a
path is harmonic at an inner state exactly when its increments across the two edges at that state
carry the same current. This file computes:

* the equilibrium potential: for states `a < b`, the probability `P_x(τ_b < τ_a)` that the walk
  from `x` reaches `b` before `a` is the resistance of the edges between `a` and `min x b` divided
  by the resistance of the edges between `a` and `b`;
* the capacity and the effective resistance between two states: `cap({a}, {b})` is the inverse of
  the series resistance `∑ r k` over the edges between `a` and `b`, and `R(a ↔ b)` is that series
  resistance;
* the mean hitting time of a state as a double sum: for `x ≤ b`,
  `E_x τ_b = ∑ k, r k * ∑ j ≤ k, c j` over the edges `k` between `x` and `b`, where the inner sum
  is the weight of the states on the side of the edge away from `b`; symmetrically for `x ≥ b`.

In the double sum, `r k * ∑ j ≤ k, c j` is the mean time `E_k τ_(k + 1)` of the step from `k` to
`k + 1`, so the double sum adds up the mean times of the successive steps; for `x = 0` and `b = n`
it is the classical formula `E_0 τ_n = ∑ k < n, (∑ j ≤ k, c j) / c(k, k + 1)` for birth–death
chains.

## Main results

* `TauCeti.ElectricalNetwork.sum_cond_mul_sub_of_graph_le_pathGraph`: on a path the current a
  potential sends into a state comes only from its two neighbours.
* `TauCeti.ElectricalNetwork.hitBefore_eq_sum_div_of_graph_eq_pathGraph`: the equilibrium
  potential between two states.
* `TauCeti.ElectricalNetwork.capacity_singleton_eq_inv_sum_of_graph_eq_pathGraph`: the capacity
  between two states is the inverse of the series resistance between them.
* `TauCeti.ElectricalNetwork.effResistance_eq_sum_of_graph_eq_pathGraph`: the effective resistance
  between two states is the series resistance between them.
* `TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_of_graph_eq_pathGraph`: the mean hitting
  time of a state as a double sum.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §2.5 (birth-and-death chains).
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {n : ℕ} {N : ElectricalNetwork (Fin (n + 1))}

/-- **The current into a state of a path.** On a network whose graph is contained in the path
`0 — 1 — ⋯ — n`, the net current `∑ y, c x y * (f y - f x)` that a potential `f` sends into the
state `x` (`TauCeti.ElectricalNetwork.netInwardCurrent`) is the sum of the currents through the
edges from `x` to its neighbours `x + 1` (if `x ≠ n`) and `x - 1` (if `x ≠ 0`). -/
theorem sum_cond_mul_sub_of_graph_le_pathGraph (hN : N.graph ≤ pathGraph (n + 1))
    (f : Fin (n + 1) → ℝ) (x : Fin (n + 1)) :
    ∑ y, N.cond x y * (f y - f x) =
      (if h : x = Fin.last n then 0 else
        N.cond x (x.castPred h).succ * (f (x.castPred h).succ - f x)) +
      if h : x = 0 then 0 else N.cond x (x.pred h).castSucc * (f (x.pred h).castSucc - f x) := by
  classical
  -- Only the neighbours of `x` in the path contribute.
  rw [← sum_subset (subset_univ ((pathGraph (n + 1)).neighborFinset x)) fun y _ hy => ?_,
    sum_neighborFinset_pathGraph, add_comm]
  · congr 1
    · by_cases h : x = Fin.last n
      · rw [dite_eq_left h, dite_eq_right (by rw [h, Fin.val_last]; omega)]
      · have hlt : (x : ℕ) + 1 < n + 1 := by have := Fin.val_lt_last h; omega
        rw [dite_eq_right h, dite_eq_left hlt,
          show (x.castPred h).succ = ⟨(x : ℕ) + 1, hlt⟩ from Fin.ext (by simp)]
    · by_cases h : x = 0
      · rw [dite_eq_left h, dite_eq_right (by rw [h, Fin.val_zero]; omega)]
      · have hpos : 0 < (x : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 h)
        rw [dite_eq_right h, dite_eq_left hpos,
          show (x.pred h).castSucc = ⟨(x : ℕ) - 1, by omega⟩ from Fin.ext (by simp)]
  · by_cases hxy : x = y
    · rw [hxy, sub_self, mul_zero]
    · rw [N.cond_eq_zero_of_not_adj hxy fun hadj => hy (mem_neighborFinset _ _ _ |>.2 (hN hadj)),
        zero_mul]

/-- On a path, the current into a state through the edge from `k` to `k + 1` is `g k`, so the
current into `x` is the current through the edge above `x` minus the current through the edge
below. -/
private theorem sum_cond_mul_sub_eq_of_cond_mul_sub (hN : N.graph ≤ pathGraph (n + 1))
    {f : Fin (n + 1) → ℝ} {g : Fin n → ℝ}
    (hg : ∀ k, N.cond k.castSucc k.succ * (f k.succ - f k.castSucc) = g k) (x : Fin (n + 1)) :
    ∑ y, N.cond x y * (f y - f x) =
      (if h : x = Fin.last n then 0 else g (x.castPred h)) -
        if h : x = 0 then 0 else g (x.pred h) := by
  rw [sum_cond_mul_sub_of_graph_le_pathGraph hN, sub_eq_add_neg]
  congr 1
  · split_ifs with h
    · rfl
    · rw [← hg, Fin.castSucc_castPred]
  · split_ifs with h
    · simp
    · rw [← hg, Fin.succ_pred, N.symm, neg_mul_eq_mul_neg, neg_sub]

/-- The edges of a path have positive conductance. -/
private theorem cond_castSucc_succ_pos (hN : N.graph = pathGraph (n + 1)) (k : Fin n) :
    0 < N.cond k.castSucc k.succ :=
  N.cond_pos_of_adj (by rw [hN, pathGraph_adj]; simp)

/-! ### The equilibrium potential and the capacity between two states -/

/-- The series resistance of the edges between `a` and `b` is positive when `a < b`. -/
private theorem sum_inv_cond_pos (hN : N.graph = pathGraph (n + 1)) {a b : Fin (n + 1)}
    (hab : a < b) :
    0 < ∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ b, (N.cond k.castSucc k.succ)⁻¹ := by
  have ha : a ≠ Fin.last n := (hab.trans_le (Fin.le_last b)).ne
  refine sum_pos' (fun k _ => (inv_pos.2 (cond_castSucc_succ_pos hN k)).le)
    ⟨a.castPred ha, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩,
      inv_pos.2 (cond_castSucc_succ_pos hN _)⟩
  · rw [Fin.castSucc_castPred]
  · exact (Fin.succ_castPred_le_iff ha).2 hab

/-- The potential of the statement of `hitBefore_eq_sum_div_of_graph_eq_pathGraph`, which is `0`
up to `a` and `1` from `b` on, receives the current `1 / R` at `a`, sends the current `1 / R` out
of `b`, and is harmonic at every other state, where `R` is the series resistance between `a` and
`b`. -/
private theorem sum_cond_mul_sub_sum_div (hN : N.graph = pathGraph (n + 1)) {a b : Fin (n + 1)}
    (hab : a < b) (x : Fin (n + 1)) :
    let R := ∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ b, (N.cond k.castSucc k.succ)⁻¹
    let f : Fin (n + 1) → ℝ := fun x =>
      (∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ min x b, (N.cond k.castSucc k.succ)⁻¹) / R
    ∑ y, N.cond x y * (f y - f x) = ((if x = a then 1 else 0) - if x = b then 1 else 0) / R := by
  intro R f
  -- Across the edge from `k` to `k + 1`, the current is `1 / R` between `a` and `b`, else `0`.
  have hg (k : Fin n) : N.cond k.castSucc k.succ * (f k.succ - f k.castSucc) =
      if a ≤ k.castSucc ∧ k.succ ≤ b then R⁻¹ else 0 := by
    simp only [f, ← sub_div]
    rw [sum_filter_sub_sum_filter_of_iff _ _ (a := k) (c := a ≤ k.castSucc ∧ k.succ ≤ b)
      (fun j _ => by
        simp only [le_min_iff, Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega)
      (by simp [Fin.le_def]), if_congr (and_iff_right (mem_univ k)) rfl rfl]
    have hk := (cond_castSucc_succ_pos hN k).ne'
    split_ifs
    · field_simp
    · simp
  rw [sum_cond_mul_sub_eq_of_cond_mul_sub hN.le hg]
  simp only [Fin.castSucc_castPred, Fin.succ_pred, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
    Fin.coe_castPred, Fin.val_pred, dite_eq_ite]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero] at * <;> first | omega | ring

/-- **The equilibrium potential on a path.** On a network whose graph is the path
`0 — 1 — ⋯ — n`, for states `a ≤ b` the probability that the walk from `x` reaches `b` before
`a` is `P_x(τ_b < τ_a) = (∑ r k) / (∑ r k)`, with resistances `r k = 1 / c(k, k + 1)` summed in
the numerator over the edges between `a` and `min x b` and in the denominator over the edges
between `a` and `b`. For `a = b` both sides are `0`. -/
theorem hitBefore_eq_sum_div_of_graph_eq_pathGraph (hN : N.graph = pathGraph (n + 1))
    {a b : Fin (n + 1)} (hab : a ≤ b) (x : Fin (n + 1)) :
    N.hitBefore {b} {a} x =
      (∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ min x b, (N.cond k.castSucc k.succ)⁻¹) /
        ∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ b, (N.cond k.castSucc k.succ)⁻¹ := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [hitBefore_self, Pi.zero_apply, eq_comm, div_eq_zero_iff]
    refine Or.inl (sum_eq_zero fun k hk => ?_)
    simp only [mem_filter, le_min_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hk
    omega
  have hR := sum_inv_cond_pos hN hab
  have hf := sum_cond_mul_sub_sum_div hN hab
  set R := ∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ b, (N.cond k.castSucc k.succ)⁻¹
  set f : Fin (n + 1) → ℝ := fun x =>
    (∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ min x b, (N.cond k.castSucc k.succ)⁻¹) / R
  -- Both sides are harmonic off `{a, b}` and agree there.
  refine congrFun (N.eq_of_eqOn_of_harmonicAt (f := N.hitBefore {b} {a}) (g := f) (B := {a, b})
    ?_ (fun v hv => ?_) (fun v hv => ?_)
    fun v => ⟨a, Or.inl rfl, hN ▸ preconnected_pathGraph (n + 1) v a⟩) x
  · rintro v (rfl | rfl)
    · rw [hitBefore_eq_zero_of_mem rfl]
      refine (div_eq_zero_iff.2 (Or.inl (sum_eq_zero fun k hk => ?_))).symm
      simp only [mem_filter, le_min_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hk
      omega
    · rw [hitBefore_eq_one_of_mem_of_notMem rfl hab.ne']
      simp only [f, min_self]
      exact (div_self hR.ne').symm
  · exact harmonicAt_hitBefore_of_notMem_union (by simpa [or_comm] using hv)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    rw [N.harmonicAt_def, hf v, ite_eq_right hv.1, ite_eq_right hv.2, sub_zero, zero_div]

/-- **The capacity between two states of a path is the inverse of the series resistance between
them.** On a network whose graph is the path `0 — 1 — ⋯ — n`, for states `a < b`,
`cap({a}, {b}) = 1 / ∑ r k`, with resistances `r k = 1 / c(k, k + 1)` summed over the edges
between `a` and `b`. By `TauCeti.ElectricalNetwork.capacity_comm` this is also `cap({b}, {a})`. -/
theorem capacity_singleton_eq_inv_sum_of_graph_eq_pathGraph (hN : N.graph = pathGraph (n + 1))
    {a b : Fin (n + 1)} (hab : a < b) :
    N.capacity {a} {b} =
      (∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ b, (N.cond k.castSucc k.succ)⁻¹)⁻¹ := by
  -- The flux out of `b` of the potential `P_·(τ_b < τ_a)` is `cap({b}, {a})`.
  have hd : Disjoint ({b} : Set (Fin (n + 1))) {a} := Set.disjoint_singleton.2 hab.ne'
  have hflux := sum_cond_mul_sub_hitBefore (N := N) hd rfl
  have hf := sum_cond_mul_sub_sum_div hN hab b
  simp only [← hitBefore_eq_sum_div_of_graph_eq_pathGraph hN hab.le, hab.ne', ite_false, ite_true,
    zero_sub] at hf
  rw [capacity_comm (disjoint_singleton.2 hab.ne), capacity_singleton_left, coe_singleton,
    ← hflux]
  calc ∑ y, N.cond b y * (N.hitBefore {b} {a} b - N.hitBefore {b} {a} y)
      _ = -∑ y, N.cond b y * (N.hitBefore {b} {a} y - N.hitBefore {b} {a} b) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hf, neg_div, neg_neg, one_div]

/-- **The effective resistance between two states of a path is the series resistance between
them.** On a network whose graph is the path `0 — 1 — ⋯ — n`, for states `a ≤ b`,
`R(a ↔ b) = ∑ r k`, with resistances `r k = 1 / c(k, k + 1)` summed over the edges between `a`
and `b`. -/
theorem effResistance_eq_sum_of_graph_eq_pathGraph (hN : N.graph = pathGraph (n + 1))
    {a b : Fin (n + 1)} (hab : a ≤ b) :
    N.effResistance a b =
      ∑ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ b, (N.cond k.castSucc k.succ)⁻¹ := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [effResistance_self, eq_comm]
    refine sum_eq_zero fun k hk => ?_
    simp only [mem_filter, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hk
    omega
  rw [← inv_inj, ← capacity_singleton_eq_inv_sum_of_graph_eq_pathGraph hN hab,
    capacity_singleton (hN ▸ preconnected_pathGraph (n + 1)) hab.ne]

/-! ### Mean hitting times -/

/-- Below `b`, the mean hitting time of `b` from `x` is the sum, over the edges `k` between `x` and
`b`, of `r k` times the weight of the states below the edge. -/
private theorem toReal_meanHittingTime_walk_eq_sum_of_lt (hN : N.graph = pathGraph (n + 1))
    {x b : Fin (n + 1)} (hxb : x < b) :
    (N.walk.meanHittingTime (Measure.dirac x) {b}).toReal =
      ∑ k : Fin n with x ≤ k.castSucc ∧ k.succ ≤ b,
        (N.cond k.castSucc k.succ)⁻¹ * ∑ j with j ≤ k.castSucc, N.weight j := by
  have hconn : N.graph.Preconnected := hN ▸ preconnected_pathGraph (n + 1)
  have hR := sum_inv_cond_pos hN hxb
  -- `cap({x}, {b}) * E_x τ_b = ∑ y, c y * P_y(τ_x < τ_b)`, and `cap({x}, {b}) = 1 / R`.
  have hcap := N.capacity_mul_toReal_meanHittingTime (B := {b})
    (fun v => ⟨b, mem_singleton_self b, hconn v b⟩) x
  rw [coe_singleton, capacity_singleton_eq_inv_sum_of_graph_eq_pathGraph hN hxb,
    inv_mul_eq_iff_eq_mul₀ hR.ne'] at hcap
  set R := ∑ k : Fin n with x ≤ k.castSucc ∧ k.succ ≤ b, (N.cond k.castSucc k.succ)⁻¹
  -- By `P_y(τ_x < τ_b) = 1 - P_y(τ_b < τ_x)`, each `y` contributes `r k * c y` for the edges `k`
  -- between `x` and `b` above `y`.
  have hy (y : Fin (n + 1)) : R * (N.weight y * N.hitBefore {x} {b} y) =
      ∑ k : Fin n, if (x ≤ k.castSucc ∧ k.succ ≤ b) ∧ y ≤ k.castSucc then
        (N.cond k.castSucc k.succ)⁻¹ * N.weight y else 0 := by
    rw [eq_sub_of_add_eq (hitBefore_add_hitBefore (Set.disjoint_singleton.2 hxb.ne)
        ⟨x, Set.mem_union_left _ rfl, hconn y x⟩),
      hitBefore_eq_sum_div_of_graph_eq_pathGraph hN hxb.le, mul_left_comm, mul_one_sub,
      mul_div_cancel₀ _ hR.ne']
    simp only [R, sum_filter, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [le_min_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [hcap, mul_sum, sum_congr rfl fun y _ => hy y, sum_comm, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [sum_filter, mul_sum]
    exact sum_congr rfl fun y _ => by simp [hk, mul_ite]
  · exact sum_eq_zero fun y _ => ite_eq_right fun h => hk h.1

/-- Above `b`, the mean hitting time of `b` from `x` is the sum, over the edges `k` between `b` and
`x`, of `r k` times the weight of the states above the edge. -/
private theorem toReal_meanHittingTime_walk_eq_sum_of_gt (hN : N.graph = pathGraph (n + 1))
    {x b : Fin (n + 1)} (hbx : b < x) :
    (N.walk.meanHittingTime (Measure.dirac x) {b}).toReal =
      ∑ k : Fin n with b ≤ k.castSucc ∧ k.succ ≤ x,
        (N.cond k.castSucc k.succ)⁻¹ * ∑ j with k.succ ≤ j, N.weight j := by
  have hconn : N.graph.Preconnected := hN ▸ preconnected_pathGraph (n + 1)
  have hR := sum_inv_cond_pos hN hbx
  -- `cap({x}, {b}) * E_x τ_b = ∑ y, c y * P_y(τ_x < τ_b)`, and `cap({x}, {b}) = cap({b}, {x})`
  -- `= 1 / R`.
  have hcap := N.capacity_mul_toReal_meanHittingTime (B := {b})
    (fun v => ⟨b, mem_singleton_self b, hconn v b⟩) x
  rw [coe_singleton, capacity_comm (disjoint_singleton.2 hbx.ne'),
    capacity_singleton_eq_inv_sum_of_graph_eq_pathGraph hN hbx,
    inv_mul_eq_iff_eq_mul₀ hR.ne'] at hcap
  set R := ∑ k : Fin n with b ≤ k.castSucc ∧ k.succ ≤ x, (N.cond k.castSucc k.succ)⁻¹
  -- Each `y` contributes `r k * c y` for the edges `k` between `b` and `x` below `y`.
  have hy (y : Fin (n + 1)) : R * (N.weight y * N.hitBefore {x} {b} y) =
      ∑ k : Fin n, if (b ≤ k.castSucc ∧ k.succ ≤ x) ∧ k.succ ≤ y then
        (N.cond k.castSucc k.succ)⁻¹ * N.weight y else 0 := by
    rw [hitBefore_eq_sum_div_of_graph_eq_pathGraph hN hbx.le, mul_left_comm,
      mul_div_cancel₀ _ hR.ne', sum_filter, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [le_min_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [hcap, mul_sum, sum_congr rfl fun y _ => hy y, sum_comm, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [sum_filter, mul_sum]
    exact sum_congr rfl fun y _ => by simp [hk, mul_ite]
  · exact sum_eq_zero fun y _ => ite_eq_right fun h => hk h.1

/-- **The mean hitting time of a state of a path, in `ℝ`.** On a network whose graph is the path
`0 — 1 — ⋯ — n`, the mean time for the walk from `x` to hit `b`, read in `ℝ`, is the double sum
`∑ k, r k * ∑ j ≤ k, c j` over the edges `k` between `x` and `b` when `x ≤ b`, and
`∑ k, r k * ∑ j ≥ k + 1, c j` over the edges `k` between `b` and `x` when `b ≤ x`, where
`r k = 1 / c(k, k + 1)` and `c j` is the weight of `j`. One of the two sums is empty. -/
theorem toReal_meanHittingTime_walk_eq_sum_of_graph_eq_pathGraph
    (hN : N.graph = pathGraph (n + 1)) (x b : Fin (n + 1)) :
    (N.walk.meanHittingTime (Measure.dirac x) {b}).toReal =
      (∑ k : Fin n with x ≤ k.castSucc ∧ k.succ ≤ b,
          (N.cond k.castSucc k.succ)⁻¹ * ∑ j with j ≤ k.castSucc, N.weight j) +
        ∑ k : Fin n with b ≤ k.castSucc ∧ k.succ ≤ x,
          (N.cond k.castSucc k.succ)⁻¹ * ∑ j with k.succ ≤ j, N.weight j := by
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · rw [toReal_meanHittingTime_walk_eq_sum_of_lt hN hxb,
      sum_eq_zero (s := {k : Fin n | b ≤ k.castSucc ∧ k.succ ≤ x}) fun k hk => ?_, add_zero]
    simp only [mem_filter, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hk hxb
    omega
  · -- At `b` both sides vanish.
    rw [Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton x) rfl, ENNReal.toReal_zero,
      sum_eq_zero fun k hk => ?_, sum_eq_zero fun k hk => ?_, add_zero]
    all_goals
      simp only [mem_filter, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hk
      omega
  · rw [toReal_meanHittingTime_walk_eq_sum_of_gt hN hbx,
      sum_eq_zero (s := {k : Fin n | x ≤ k.castSucc ∧ k.succ ≤ b}) fun k hk => ?_, zero_add]
    simp only [mem_filter, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hk hbx
    omega

/-- **The mean hitting time of a state of a path.** On a network whose graph is the path
`0 — 1 — ⋯ — n`, the mean time for the walk from `x` to hit `b` is the double sum
`∑ k, r k * ∑ j ≤ k, c j` over the edges `k` between `x` and `b` when `x ≤ b`, and
`∑ k, r k * ∑ j ≥ k + 1, c j` over the edges `k` between `b` and `x` when `b ≤ x`, where
`r k = 1 / c(k, k + 1)` and `c j` is the weight of `j`. One of the two sums is empty. -/
theorem meanHittingTime_walk_eq_sum_of_graph_eq_pathGraph
    (hN : N.graph = pathGraph (n + 1)) (x b : Fin (n + 1)) :
    N.walk.meanHittingTime (Measure.dirac x) {b} =
      ENNReal.ofReal ((∑ k : Fin n with x ≤ k.castSucc ∧ k.succ ≤ b,
          (N.cond k.castSucc k.succ)⁻¹ * ∑ j with j ≤ k.castSucc, N.weight j) +
        ∑ k : Fin n with b ≤ k.castSucc ∧ k.succ ≤ x,
          (N.cond k.castSucc k.succ)⁻¹ * ∑ j with k.succ ≤ j, N.weight j) := by
  rw [← toReal_meanHittingTime_walk_eq_sum_of_graph_eq_pathGraph hN, ENNReal.ofReal_toReal
    (N.meanHittingTime_walk_ne_top (hN ▸ preconnected_pathGraph (n + 1)) x b)]

end TauCeti.ElectricalNetwork
