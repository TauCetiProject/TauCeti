/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Combinatorics.ElectricalNetwork.HittingTime
import TauCeti.Combinatorics.ElectricalNetwork.Bridge
import TauCeti.Combinatorics.ElectricalNetwork.Series
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Order.Fin.Induction

/-!
# Birth–death chains

A birth–death chain on `0, 1, …, m` moves by at most one step at a time. An irreducible one is the
random walk of a network whose graph is the path `0 — 1 — ⋯ — m`, with arbitrary positive
conductances `c(k, k + 1)` on the edges and arbitrary loops, which let the chain stay put. The
edges of a path are in series, so for `i ≤ j` every quantity of the potential theory between `i` and
`j` is an explicit sum over the edges `k — k + 1` with `i ≤ k < j`:

* `R(i ↔ j) = ∑ k, 1 / c(k, k + 1)`;
* the voltage at `x` of the unit current from `i` to `j` is the resistance of those edges that lie
  above `x`, and `P_x(τ_i < τ_j)` is the ratio of the two, the gambler's ruin formula with
  unequal resistances;
* the capacity between a set with largest element `i` and a set with least element `j > i` is
  `1 / R(i ↔ j)`, whatever the other elements are: the walk cannot jump over `i` or `j`;
* the mean hitting times are the double sums
  `E_i τ_j = ∑ k, (∑ x ≤ k, c x) / c(k, k + 1)` and `E_j τ_i = ∑ k, (∑ x > k, c x) / c(k, k + 1)`,
  whose terms are the mean times of the successive steps across the edges `k — k + 1`.

The edges are indexed by `k : Fin m`, the edge `k` joining `k.castSucc` to `k.succ`.

## Main results

All statements concern a network `N` on `Fin (m + 1)` whose graph is
`SimpleGraph.pathGraph (m + 1)`.

* `TauCeti.ElectricalNetwork.sum_cond_mul_sub_of_graph_le_pathGraph`: the current a potential sends
  into a state comes only from its two neighbours. Here the graph need only be contained in the
  path.
* `TauCeti.ElectricalNetwork.effResistance_eq_sum_of_graph_eq_pathGraph`: the series resistance.
* `TauCeti.ElectricalNetwork.voltage_eq_sum_of_graph_eq_pathGraph` and
  `TauCeti.ElectricalNetwork.voltage_eq_sum_of_graph_eq_pathGraph_of_ge`: the voltages of the unit
  currents upwards and downwards.
* `TauCeti.ElectricalNetwork.hitBefore_eq_div_of_graph_eq_pathGraph` and
  `TauCeti.ElectricalNetwork.hitBefore_eq_div_of_graph_eq_pathGraph_of_ge`: the equilibrium
  potentials of the lower and of the upper of two states.
* `TauCeti.ElectricalNetwork.capacity_eq_inv_of_graph_eq_pathGraph`: the capacity between two sets.
* `TauCeti.ElectricalNetwork.capacity_singleton_union_of_graph_le_pathGraph`: the capacities from a
  state to a set below it and to a set above it add up.
* `TauCeti.ElectricalNetwork.meanHittingTime_eq_sum_of_graph_eq_pathGraph_of_le` and
  `TauCeti.ElectricalNetwork.meanHittingTime_eq_sum_of_graph_eq_pathGraph_of_ge`: the mean hitting
  times upwards and downwards.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Section 2.5.
-/

public section

open Finset MeasureTheory SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {m : ℕ} {N : ElectricalNetwork (Fin (m + 1))} {i j : Fin (m + 1)}

/-- **The current into a state of a path.** On a network whose graph is contained in the path
`0 — 1 — ⋯ — m`, the net current `∑ y, c x y * (f y - f x)` that a potential `f` sends into the
state `x` (`TauCeti.ElectricalNetwork.netInwardCurrent`) is the sum of the currents through the
edges from `x` to its neighbours `x + 1` (if `x ≠ m`) and `x - 1` (if `x ≠ 0`). -/
theorem sum_cond_mul_sub_of_graph_le_pathGraph (hN : N.graph ≤ pathGraph (m + 1))
    (f : Fin (m + 1) → ℝ) (x : Fin (m + 1)) :
    ∑ y, N.cond x y * (f y - f x) =
      (if h : x = Fin.last m then 0 else
        N.cond x (x.castPred h).succ * (f (x.castPred h).succ - f x)) +
      if h : x = 0 then 0 else N.cond x (x.pred h).castSucc * (f (x.pred h).castSucc - f x) := by
  classical
  -- Only the neighbours of `x` in the path contribute.
  rw [← sum_subset (subset_univ ((pathGraph (m + 1)).neighborFinset x)) fun y _ hy => ?_,
    sum_neighborFinset_pathGraph, add_comm]
  · congr 1
    · by_cases h : x = Fin.last m
      · rw [dite_eq_left h, dite_eq_right (by rw [h, Fin.val_last]; omega)]
      · have hlt : (x : ℕ) + 1 < m + 1 := by have := Fin.val_lt_last h; omega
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

/-- A walk along a path passes through every state between its ends. -/
private theorem mem_support_of_graph_le_pathGraph (hN : N.graph ≤ pathGraph (m + 1))
    (p : N.graph.Walk i j) {x : Fin (m + 1)} (hix : i ≤ x) (hxj : x ≤ j) : x ∈ p.support := by
  -- `pathGraph (m + 1)` is by definition the Hasse diagram of `Fin (m + 1)`.
  have hle : N.graph ≤ hasse (Fin (m + 1)) := hN
  rw [← p.support_mapLe_eq_support hle]
  exact (p.mapLe hle).mem_support_hasse_of_ge_of_le hix hxj

/-- On a birth–death chain, resistances add up along the path. -/
private theorem effResistance_add_of_graph_eq_pathGraph (hN : N.graph = pathGraph (m + 1))
    {x : Fin (m + 1)} (hix : i ≤ x) (hxj : x ≤ j) :
    N.effResistance i j = N.effResistance i x + N.effResistance x j :=
  N.effResistance_eq_add_of_forall_mem_support fun p =>
    mem_support_of_graph_le_pathGraph hN.le p hix hxj

private theorem preconnected_of_graph_eq_pathGraph (hN : N.graph = pathGraph (m + 1)) :
    N.graph.Preconnected :=
  hN ▸ preconnected_pathGraph _

/-- **Resistances in series**: on a birth–death chain, the effective resistance between `i ≤ j` is
the sum of the resistances `1 / c(k, k + 1)` of the edges between them. -/
theorem effResistance_eq_sum_of_graph_eq_pathGraph (hN : N.graph = pathGraph (m + 1))
    (hij : i ≤ j) :
    N.effResistance i j =
      ∑ k : Fin m with i ≤ k.castSucc ∧ k.castSucc < j, (N.cond k.castSucc k.succ)⁻¹ := by
  induction j using Fin.induction with
  | zero => simp [Fin.le_zero_iff.1 hij]
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hij
    · rw [effResistance_self, filter_false_of_mem fun k _ h => (h.1.trans_lt h.2).false, sum_empty]
    have hij' : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hij
    have hbridge : N.graph.IsBridge s(j.castSucc, j.succ) :=
      isAcyclic_iff_forall_adj_isBridge.1 (hN ▸ isAcyclic_pathGraph _)
        (by rw [hN, pathGraph_adj]; simp)
    rw [effResistance_add_of_graph_eq_pathGraph hN hij' j.castSucc_le_succ, ih hij',
      N.effResistance_eq_inv_of_isBridge (preconnected_of_graph_eq_pathGraph hN) hbridge,
      Fin.filter_le_castSucc_lt_succ_eq_insert hij', sum_insert (by simp), add_comm]

/-- **The voltage on a birth–death chain**: for `i ≤ j`, the voltage at `x` of the unit current from
`i` to `j` is the sum of the resistances `1 / c(k, k + 1)` of the edges between `i` and `j` that lie
above `x`. -/
theorem voltage_eq_sum_of_graph_eq_pathGraph (hN : N.graph = pathGraph (m + 1)) (hij : i ≤ j)
    (x : Fin (m + 1)) :
    N.voltage i j x =
      ∑ k : Fin m with max i x ≤ k.castSucc ∧ k.castSucc < j, (N.cond k.castSucc k.succ)⁻¹ := by
  rw [voltage_eq_effResistance]
  rcases le_total x i with hxi | hix
  · rw [max_eq_left hxi, ← effResistance_eq_sum_of_graph_eq_pathGraph hN hij,
      effResistance_add_of_graph_eq_pathGraph hN hxi hij, N.effResistance_comm i x]
    ring
  rw [max_eq_right hix]
  rcases le_total x j with hxj | hjx
  · rw [← effResistance_eq_sum_of_graph_eq_pathGraph hN hxj,
      effResistance_add_of_graph_eq_pathGraph hN hix hxj]
    ring
  · rw [filter_false_of_mem fun k _ h => ((h.1.trans_lt h.2).trans_le hjx).false, sum_empty,
      effResistance_add_of_graph_eq_pathGraph hN hij hjx, N.effResistance_comm x j]
    ring

/-- **The voltage on a birth–death chain, for a downward current**: for `j ≤ i`, the voltage at `x`
of the unit current from `i` to `j` is the sum of the resistances `1 / c(k, k + 1)` of the edges
between `j` and `i` that lie below `x`. -/
theorem voltage_eq_sum_of_graph_eq_pathGraph_of_ge (hN : N.graph = pathGraph (m + 1)) (hji : j ≤ i)
    (x : Fin (m + 1)) :
    N.voltage i j x =
      ∑ k : Fin m with j ≤ k.castSucc ∧ k.castSucc < min i x, (N.cond k.castSucc k.succ)⁻¹ := by
  -- The voltages of the unit currents from `i` to `j` and from `j` to `i` add up to `R(j ↔ i)`.
  have h := N.voltage_add_voltage j i j x
  have hsplit := sum_filter_add_sum_filter_not
    (univ.filter fun k : Fin m => j ≤ k.castSucc ∧ k.castSucc < i) (fun k => x ≤ k.castSucc)
    fun k => (N.cond k.castSucc k.succ)⁻¹
  simp_rw [filter_filter, not_le, and_assoc, ← lt_min_iff] at hsplit
  rw [voltage_self, Pi.zero_apply, zero_add, ← effResistance_def,
    effResistance_eq_sum_of_graph_eq_pathGraph hN hji, ← hsplit,
    voltage_eq_sum_of_graph_eq_pathGraph hN hji,
    filter_congr fun k _ => show max j x ≤ k.castSucc ∧ k.castSucc < i ↔
      j ≤ k.castSucc ∧ k.castSucc < i ∧ x ≤ k.castSucc by rw [max_le_iff]; tauto] at h
  exact add_left_cancel h

/-- **The equilibrium potential of a birth–death chain**, the gambler's ruin formula with
unequal resistances: for `i ≤ j`, the walk from `x` enters `i` before `j` with probability the
resistance of the edges between `i` and `j` above `x` over the resistance of all the edges between
`i` and `j`. -/
theorem hitBefore_eq_div_of_graph_eq_pathGraph (hN : N.graph = pathGraph (m + 1)) (hij : i ≤ j)
    (x : Fin (m + 1)) :
    N.hitBefore {i} {j} x =
      (∑ k : Fin m with max i x ≤ k.castSucc ∧ k.castSucc < j, (N.cond k.castSucc k.succ)⁻¹) /
        ∑ k : Fin m with i ≤ k.castSucc ∧ k.castSucc < j, (N.cond k.castSucc k.succ)⁻¹ := by
  rw [hitBefore_singleton_eq_voltage_div (preconnected_of_graph_eq_pathGraph hN),
    voltage_eq_sum_of_graph_eq_pathGraph hN hij, effResistance_eq_sum_of_graph_eq_pathGraph hN hij]

/-- **The equilibrium potential of a birth–death chain, for the upper state**: for `j ≤ i`, the walk
from `x` enters `i` before `j` with probability the resistance of the edges between `j` and `i`
below `x` over the resistance of all the edges between `j` and `i`. -/
theorem hitBefore_eq_div_of_graph_eq_pathGraph_of_ge (hN : N.graph = pathGraph (m + 1))
    (hji : j ≤ i) (x : Fin (m + 1)) :
    N.hitBefore {i} {j} x =
      (∑ k : Fin m with j ≤ k.castSucc ∧ k.castSucc < min i x, (N.cond k.castSucc k.succ)⁻¹) /
        ∑ k : Fin m with j ≤ k.castSucc ∧ k.castSucc < i, (N.cond k.castSucc k.succ)⁻¹ := by
  rw [hitBefore_singleton_eq_voltage_div (preconnected_of_graph_eq_pathGraph hN),
    voltage_eq_sum_of_graph_eq_pathGraph_of_ge hN hji, N.effResistance_comm i j,
    effResistance_eq_sum_of_graph_eq_pathGraph hN hji]

/-- **The capacity on a birth–death chain** is the inverse of a series resistance: if `i < j`, `i`
is the largest element of `A` and `j` the least element of `B`, then
`cap(A, B) = 1 / ∑ k, 1 / c(k, k + 1)`, the sum running over the edges between `i` and `j`. -/
theorem capacity_eq_inv_of_graph_eq_pathGraph (hN : N.graph = pathGraph (m + 1)) (hij : i < j)
    {A B : Finset (Fin (m + 1))} (hA : IsGreatest (A : Set (Fin (m + 1))) i)
    (hB : IsLeast (B : Set (Fin (m + 1))) j) :
    N.capacity A B =
      (∑ k : Fin m with i ≤ k.castSucc ∧ k.castSucc < j, (N.cond k.castSucc k.succ)⁻¹)⁻¹ := by
  have hpre := preconnected_of_graph_eq_pathGraph hN
  have hAB : Disjoint A B := disjoint_left.2 fun x hxA hxB =>
    ((hA.2 hxA).trans_lt hij).not_ge (hB.2 hxB)
  have hjA : Disjoint A {j} := disjoint_singleton_right.2 fun hj => (hA.2 hj).not_gt hij
  rw [← effResistance_eq_sum_of_graph_eq_pathGraph hN hij.le, ← capacity_singleton hpre hij.ne]
  refine le_antisymm ?_ ((capacity_mono_left hjA (singleton_subset_iff.2 hA.1)).trans
    (capacity_mono_right hAB (singleton_subset_iff.2 hB.1)))
  -- The equilibrium potential of `({i}, {j})` is `1` up to `i` and `0` from `j` on.
  rw [capacity_eq_dirichletEnergy (disjoint_singleton.2 hij.ne)]
  refine (isLeast_dirichletEnergy_capacity hAB).2 ⟨_, ⟨fun x hx => ?_, fun x hx => ?_⟩, rfl⟩
  · rw [coe_singleton, coe_singleton, hitBefore_eq_div_of_graph_eq_pathGraph hN hij.le,
      max_eq_left (hA.2 hx), ← effResistance_eq_sum_of_graph_eq_pathGraph hN hij.le,
      div_self (N.effResistance_pos hpre hij.ne).ne']
  · rw [coe_singleton, coe_singleton, hitBefore_eq_div_of_graph_eq_pathGraph hN hij.le,
      filter_false_of_mem fun k _ h =>
        (((le_max_right _ _).trans h.1).trans_lt (h.2.trans_le (hB.2 hx))).false,
      sum_empty, zero_div]

/-- **The capacity from a state to both sides of it**: on a network whose graph is contained in the
path, `cap({i}, A ∪ B) = cap({i}, A) + cap({i}, B)` if `A` lies below `i` and `B` above `i`. On a
birth–death chain `TauCeti.ElectricalNetwork.capacity_eq_inv_of_graph_eq_pathGraph` computes both
terms. -/
theorem capacity_singleton_union_of_graph_le_pathGraph (hN : N.graph ≤ pathGraph (m + 1))
    {A B : Finset (Fin (m + 1))} (hA : ∀ a ∈ A, a < i) (hB : ∀ b ∈ B, i < b) :
    N.capacity {i} (A ∪ B) = N.capacity {i} A + N.capacity {i} B :=
  capacity_singleton_union_of_forall_mem_support (fun h => (hA i h).false)
    (fun h => (hB i h).false) fun a ha b hb p =>
      mem_support_of_graph_le_pathGraph hN p (hA a ha).le (hB b hb).le

/-- **Mean hitting times of a birth–death chain, upwards**: for `i ≤ j`, the walk from `i` hits `j`
in mean time `∑ k, (∑ x ≤ k, c x) / c(k, k + 1)`, the outer sum running over the edges between `i`
and `j`. -/
theorem meanHittingTime_eq_sum_of_graph_eq_pathGraph_of_le (hN : N.graph = pathGraph (m + 1))
    (hij : i ≤ j) :
    N.walk.meanHittingTime (Measure.dirac i) {j} =
      ENNReal.ofReal (∑ k : Fin m with i ≤ k.castSucc ∧ k.castSucc < j,
        (∑ x with x ≤ k.castSucc, N.weight x) / N.cond k.castSucc k.succ) := by
  rw [N.meanHittingTime_walk_eq_sum (preconnected_of_graph_eq_pathGraph hN)]
  congr 1
  simp_rw [voltage_eq_sum_of_graph_eq_pathGraph hN hij, div_eq_mul_inv, sum_mul, mul_sum]
  refine sum_comm' fun x k => ?_
  simp only [mem_filter, mem_univ, true_and, max_le_iff]
  tauto

/-- **Mean hitting times of a birth–death chain, downwards**: for `j ≤ i`, the walk from `i` hits
`j` in mean time `∑ k, (∑ x > k, c x) / c(k, k + 1)`, the outer sum running over the edges between
`j` and `i`. -/
theorem meanHittingTime_eq_sum_of_graph_eq_pathGraph_of_ge (hN : N.graph = pathGraph (m + 1))
    (hji : j ≤ i) :
    N.walk.meanHittingTime (Measure.dirac i) {j} =
      ENNReal.ofReal (∑ k : Fin m with j ≤ k.castSucc ∧ k.castSucc < i,
        (∑ x with k.castSucc < x, N.weight x) / N.cond k.castSucc k.succ) := by
  rw [N.meanHittingTime_walk_eq_sum (preconnected_of_graph_eq_pathGraph hN)]
  congr 1
  simp_rw [voltage_eq_sum_of_graph_eq_pathGraph_of_ge hN hji, div_eq_mul_inv, sum_mul, mul_sum]
  refine sum_comm' fun x k => ?_
  simp only [mem_filter, mem_univ, true_and, lt_min_iff]
  tauto

end TauCeti.ElectricalNetwork
