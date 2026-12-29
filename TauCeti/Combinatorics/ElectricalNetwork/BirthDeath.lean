/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime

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

/-- The difference of two sums over sets that differ by at most one point `a`, which lies in the
first set exactly when `c` holds. -/
private theorem sum_ite_sub_sum_ite {α : Type*} [Fintype α] (F : α → ℝ)
    {p q : α → Prop} [DecidablePred p] [DecidablePred q] {c : Prop} [Decidable c] (a : α)
    (h : ∀ j, p j ↔ q j ∨ j = a ∧ c) (ha : ¬q a) :
    ((∑ j, if p j then F j else 0) - ∑ j, if q j then F j else 0) = if c then F a else 0 := by
  classical
  rw [← sum_sub_distrib]
  trans ∑ j, if j = a then (if c then F a else 0) else 0
  · refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = a
    · subst hj
      by_cases hc : c <;> simp [h, hc, ha]
    · simp [h, hj]
  · simp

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
  set F : Fin (n + 1) → ℝ := fun y => N.cond x y * (f y - f x)
  -- Only the two neighbours of `x` contribute.
  have hsplit : ∑ y, F y = (∑ y, if x.val + 1 = y.val then F y else 0) +
      ∑ y, if y.val + 1 = x.val then F y else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h1 : x.val + 1 = y.val
    · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero]
    by_cases h2 : y.val + 1 = x.val
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    by_cases hxy : x = y
    · simp [F, hxy]
    have hadj : ¬N.graph.Adj x y := fun hadj => by
      have := hN hadj
      rw [pathGraph_adj] at this
      omega
    simp only [F, N.cond_eq_zero_of_not_adj hxy hadj, zero_mul]
  refine hsplit.trans (congrArg₂ (· + ·) ?_ ?_)
  · split_ifs with h
    · refine sum_eq_zero fun y _ => ite_eq_right ?_
      have := y.isLt
      rw [h, Fin.val_last]
      omega
    · refine (sum_congr rfl fun y _ => if_congr ?_ rfl rfl).trans
        (sum_ite_eq_of_mem' univ ((x.castPred h).succ) F (mem_univ _))
      rw [Fin.ext_iff, Fin.val_succ, Fin.coe_castPred]
      omega
  · split_ifs with h
    · refine sum_eq_zero fun y _ => ite_eq_right ?_
      rw [h, Fin.val_zero]
      omega
    · refine (sum_congr rfl fun y _ => if_congr ?_ rfl rfl).trans
        (sum_ite_eq_of_mem' univ ((x.pred h).castSucc) F (mem_univ _))
      have : x.val ≠ 0 := Fin.val_ne_zero_iff.2 h
      rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_pred]
      omega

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
  · rw [Fin.le_def, Fin.val_succ, Fin.coe_castPred]
    exact hab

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
    simp only [f, ← sub_div, sum_filter, le_min_iff]
    rw [sum_ite_sub_sum_ite _ k (c := a ≤ k.castSucc ∧ k.succ ≤ b) (fun j => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega)
      (by simp [Fin.le_def])]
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

/-- The double sum of `toReal_meanHittingTime_walk_eq_sum_of_graph_eq_pathGraph`, the mean
hitting time of `b` from `x`. -/
private noncomputable def pathHittingTime (N : ElectricalNetwork (Fin (n + 1)))
    (b x : Fin (n + 1)) : ℝ :=
  (∑ k : Fin n with x ≤ k.castSucc ∧ k.succ ≤ b,
      (N.cond k.castSucc k.succ)⁻¹ * ∑ j with j ≤ k.castSucc, N.weight j) +
    ∑ k : Fin n with b ≤ k.castSucc ∧ k.succ ≤ x,
      (N.cond k.castSucc k.succ)⁻¹ * ∑ j with k.succ ≤ j, N.weight j

/-- Across the edge from `k` to `k + 1`, the current of the candidate mean hitting time of `b` is
minus the weight below the edge if `b` lies above it, and the weight above the edge if `b` lies
below it. -/
private theorem cond_mul_sub_pathHittingTime (hN : N.graph = pathGraph (n + 1))
    (b : Fin (n + 1)) (k : Fin n) :
    N.cond k.castSucc k.succ * (pathHittingTime N b k.succ - pathHittingTime N b k.castSucc) =
      if k.succ ≤ b then -∑ j with j ≤ k.castSucc, N.weight j
      else ∑ j with k.succ ≤ j, N.weight j := by
  have hk := (cond_castSucc_succ_pos hN k).ne'
  have h1 := sum_ite_sub_sum_ite (fun j : Fin n =>
      (N.cond j.castSucc j.succ)⁻¹ * ∑ i with i ≤ j.castSucc, N.weight i)
    (p := fun j => k.castSucc ≤ j.castSucc ∧ j.succ ≤ b)
    (q := fun j => k.succ ≤ j.castSucc ∧ j.succ ≤ b) k (c := k.succ ≤ b)
    (fun j => by simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega)
    (by simp [Fin.le_def])
  have h2 := sum_ite_sub_sum_ite (fun j : Fin n =>
      (N.cond j.castSucc j.succ)⁻¹ * ∑ i with j.succ ≤ i, N.weight i)
    (p := fun j => b ≤ j.castSucc ∧ j.succ ≤ k.succ)
    (q := fun j => b ≤ j.castSucc ∧ j.succ ≤ k.castSucc) k (c := b ≤ k.castSucc)
    (fun j => by simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega)
    (by simp [Fin.le_def])
  simp only [pathHittingTime, sum_filter] at h1 h2 ⊢
  rw [add_sub_add_comm, ← neg_sub, h1, h2]
  by_cases hkb : k.succ ≤ b
  · have : ¬b ≤ k.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega
    rw [ite_eq_left hkb, ite_eq_left hkb, ite_eq_right this, add_zero, mul_neg,
      mul_inv_cancel_left₀ hk]
  · have : b ≤ k.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega
    rw [ite_eq_right hkb, ite_eq_right hkb, ite_eq_left this, neg_zero, zero_add,
      mul_inv_cancel_left₀ hk]

/-- Below `b`, the current through the edge under `x` is minus the weight of the states below
`x`. -/
private theorem dite_pred_eq_neg_sum {b x : Fin (n + 1)} (hxb : x ≤ b) :
    (if h : x = 0 then 0 else
      if (x.pred h).succ ≤ b then -∑ j with j ≤ (x.pred h).castSucc, N.weight j
      else ∑ j with (x.pred h).succ ≤ j, N.weight j) =
      -∑ j, if j.val + 1 ≤ x.val then N.weight j else 0 := by
  split_ifs with h0 h1
  · rw [eq_comm, neg_eq_zero]
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    rw [h0, Fin.val_zero]
    omega
  · rw [sum_filter]
    congr 1
    refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    have : x.val ≠ 0 := Fin.val_ne_zero_iff.2 h0
    rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
    omega
  · exact absurd (by rwa [Fin.succ_pred]) h1

/-- Above `b`, the current through the edge over `x` is the weight of the states above `x`. -/
private theorem dite_castPred_eq_sum {b x : Fin (n + 1)} (hbx : b ≤ x) :
    (if h : x = Fin.last n then 0 else
      if (x.castPred h).succ ≤ b then -∑ j with j ≤ (x.castPred h).castSucc, N.weight j
      else ∑ j with (x.castPred h).succ ≤ j, N.weight j) =
      ∑ j, if x.val + 1 ≤ j.val then N.weight j else 0 := by
  split_ifs with hl h1
  · refine (sum_eq_zero fun j _ => ite_eq_right ?_).symm
    have := j.isLt
    rw [hl, Fin.val_last]
    omega
  · rw [Fin.le_def] at hbx
    exact absurd h1 (by rw [Fin.le_def, Fin.val_succ, Fin.coe_castPred]; omega)
  · rw [sum_filter]
    refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    rw [Fin.le_def, Fin.val_succ, Fin.coe_castPred]

/-- The candidate mean hitting time of `b` sends the current `c x` out of every state `x ≠ b`. -/
private theorem sum_cond_mul_sub_pathHittingTime (hN : N.graph = pathGraph (n + 1))
    {b x : Fin (n + 1)} (hx : x ≠ b) :
    ∑ y, N.cond x y * (pathHittingTime N b y - pathHittingTime N b x) = -N.weight x := by
  rw [sum_cond_mul_sub_eq_of_cond_mul_sub hN.le (cond_mul_sub_pathHittingTime hN b)]
  -- The weights below `x`, and above `x`, with and without `x`.
  have hS := sum_ite_sub_sum_ite N.weight (p := fun j => j ≤ x)
    (q := fun j => j.val + 1 ≤ x.val) x (c := True) (fun j => by
      simp only [Fin.le_def, Fin.ext_iff, and_true]; omega) (by simp)
  have hT := sum_ite_sub_sum_ite N.weight (p := fun j => x ≤ j)
    (q := fun j => x.val + 1 ≤ j.val) x (c := True) (fun j => by
      simp only [Fin.le_def, Fin.ext_iff, and_true]; omega) (by simp)
  simp only [ite_true] at hS hT
  rcases lt_or_gt_of_ne hx with hxb | hxb
  · -- Below `b`, only the weights below the edges count.
    have hlast : x ≠ Fin.last n := (hxb.trans_le (Fin.le_last b)).ne
    rw [dite_eq_right hlast, ite_eq_left (by
        rw [Fin.le_def, Fin.val_succ, Fin.coe_castPred]; exact hxb),
      Fin.castSucc_castPred, ← hS, dite_pred_eq_neg_sum hxb.le, sum_filter]
    ring
  · -- Above `b`, only the weights above the edges count.
    have h0 : x ≠ 0 := (hxb.trans_le' (Fin.zero_le b)).ne'
    rw [dite_eq_right h0, ite_eq_right (by rw [Fin.succ_pred]; exact hxb.not_ge), Fin.succ_pred,
      ← hT, dite_castPred_eq_sum hxb.le, sum_filter]
    ring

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
  have hconn : N.graph.Preconnected := hN ▸ preconnected_pathGraph (n + 1)
  set m : Fin (n + 1) → ℝ := fun v => (N.walk.meanHittingTime (Measure.dirac v) {b}).toReal
  -- Both `m` and the double sum `u` vanish at `b` and send the current `c v` out of every other
  -- state `v`, so their difference is harmonic off `b` and vanishes at `b`.
  have hdiff : m - pathHittingTime N b = 0 := by
    refine N.eq_of_eqOn_of_harmonicAt (B := {b}) ?_ (fun v hv => ?_) (fun v _ => ?_)
      fun v => ⟨b, rfl, hconn v b⟩
    · rintro v rfl
      have hu : pathHittingTime N v v = 0 := by
        rw [pathHittingTime, sum_eq_zero fun k hk => ?_, sum_eq_zero fun k hk => ?_, add_zero]
        all_goals
          simp only [mem_filter, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hk
          omega
      simp [m, hu, Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton v) rfl]
    · have hm : ∑ y, N.cond v y * (m v - m y) = N.weight v :=
        N.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight hv
          (N.meanHittingTime_walk_ne_top hconn v b)
      have hsplit : ∑ y, N.cond v y * ((m - pathHittingTime N b) y -
            (m - pathHittingTime N b) v) =
          -(∑ y, N.cond v y * (pathHittingTime N b y - pathHittingTime N b v)) -
            ∑ y, N.cond v y * (m v - m y) := by
        rw [← sum_neg_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by simp only [Pi.sub_apply]; ring
      rw [N.harmonicAt_def, hsplit, sum_cond_mul_sub_pathHittingTime hN hv, hm, neg_neg,
        sub_self]
    · simp [N.harmonicAt_def]
  exact congrFun (sub_eq_zero.1 hdiff) x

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
