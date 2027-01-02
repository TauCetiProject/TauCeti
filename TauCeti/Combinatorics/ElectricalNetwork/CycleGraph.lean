/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.ElectricalNetwork.HittingTime
import TauCeti.Combinatorics.ElectricalNetwork.Complete

/-!
# Effective resistances and hitting times on a cycle

The unit network of the cycle `SimpleGraph.cycleGraph n` on `Fin n`, for `n ≥ 3`, joins each
vertex `x` to `x - 1` and `x + 1` by a unit resistor. Every vertex has weight `2`, and the total
weight is `2 n`.

For two vertices `i` and `j`, let `d = (j - i : Fin n)` be the number of steps from `i` to `j` in
the positive direction, so that the two arcs of the cycle between them have `d` and `n - d` edges.
They are two resistors of resistances `d` and `n - d` in parallel, so

`R(i ↔ j) = d (n - d) / n`.

In particular every edge of the cycle has resistance `(n - 1) / n`. The potential that proves the
formula is linear along each arc, with slopes `n - d` and `d`, so that it sends the current
`(n - d) + d = n` out of `i` for the voltage drop `d (n - d)`.

Tetali's formula (`TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_effResistance`) then
computes the mean hitting times of the simple random walk on the cycle: since the sums
`∑ x, R(i ↔ x)` do not depend on `i`, it reduces to `E_i τ_j = (c_G / 2) R(i ↔ j)`, and

`E_i τ_j = d (n - d)`.

This is the gambler's ruin: the walk from `i` hits `j` when it first leaves the arc of the other
`n - 1` vertices, whose ends are `d` and `n - d` steps away. The formula holds for every `n`,
including the single edge `cycleGraph 2`, whose resistance is `1` rather than `1 / 2`.

## Main results

* `SimpleGraph.weight_unitNetwork_cycleGraph`, `SimpleGraph.totalWeight_unitNetwork_cycleGraph`:
  every vertex has weight `2`, and the total weight is `2 n`.
* `SimpleGraph.effResistance_unitNetwork_cycleGraph`: `R(i ↔ j) = d (n - d) / n`.
* `SimpleGraph.effResistance_unitNetwork_cycleGraph_of_adj`: every edge has resistance
  `(n - 1) / n`.
* `SimpleGraph.meanHittingTime_unitNetwork_cycleGraph`: `E_i τ_j = d (n - d)`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Exercise 2.108.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Proposition 2.1 (the gambler's ruin).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace SimpleGraph

variable {n : ℕ}

/-- In the unit cycle on `n ≥ 3` vertices every vertex has weight `2`, its number of neighbours. -/
@[simp high]
theorem weight_unitNetwork_cycleGraph (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).unitNetwork.weight x = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [weight_unitNetwork, cycleGraph_degree_three_le, Nat.cast_ofNat]

/-- The unit cycle on `n ≥ 3` vertices has total weight `2 n`, twice its number of edges. -/
@[simp high]
theorem totalWeight_unitNetwork_cycleGraph (hn : 3 ≤ n) :
    (cycleGraph n).unitNetwork.totalWeight = 2 * n := by
  rw [TauCeti.ElectricalNetwork.totalWeight_def,
    sum_congr rfl fun x _ => weight_unitNetwork_cycleGraph hn x]
  simp [mul_comm]

/-- On the cycle, a sum weighted by the unit conductances at `x` is the sum over the two
neighbours `x - 1` and `x + 1`. -/
private theorem sum_unitNetwork_cycleGraph_cond_mul {m : ℕ} (x : Fin (m + 3))
    (g : Fin (m + 3) → ℝ) :
    ∑ y, (cycleGraph (m + 3)).unitNetwork.cond x y * g y = g (x - 1) + g (x + 1) := by
  have hne : x - 1 ≠ x + 1 := by
    rw [Ne, sub_eq_iff_eq_add, add_assoc, left_eq_add]
    exact ne_of_beq_false rfl
  simp only [unitNetwork_cond, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← neighborFinset_eq_filter, cycleGraph_neighborFinset, sum_pair hne]

/-- The potential on the cycle that proves the resistance formula, as a function of the number
`t` of steps from the source in the positive direction, when the sink is `k` steps away: it is
linear with slope `-(n - k)` from the source to the sink and with slope `k` from the sink back to
the source. -/
private noncomputable def cyclePotential (n k t : ℕ) : ℝ :=
  if t ≤ k then ((n : ℝ) - k) * (k - t) else k * ((t : ℝ) - k)

/-- The potential `cyclePotential` is linear across every `t ≠ k`. -/
private theorem cyclePotential_sub_one_add_add_one {n k t : ℕ} (ht : 1 ≤ t) (htk : t ≠ k) :
    cyclePotential n k (t - 1) + cyclePotential n k (t + 1) = 2 * cyclePotential n k t := by
  unfold cyclePotential
  rcases Nat.lt_or_gt_of_ne htk with h | h
  · simp only [show t - 1 ≤ k by omega, show t + 1 ≤ k from h, h.le, ↓reduceIte]
    push_cast [ht]
    ring
  · simp only [show ¬t + 1 ≤ k by omega, show ¬t ≤ k by omega, ↓reduceIte]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, le_refl, ↓reduceIte]
      push_cast
      ring
    · simp only [show ¬t - 1 ≤ k by omega, ↓reduceIte]
      push_cast [ht]
      ring

/-- The potential `cyclePotential` takes the same value at `0` and at `n`, so it is well defined
on the cycle. -/
private theorem cyclePotential_self {n k : ℕ} (hk : k < n) :
    cyclePotential n k n = cyclePotential n k 0 := by
  unfold cyclePotential
  split_ifs <;> first | omega | ring

/-- The potential `cyclePotential` read on the cycle, one step after `x`: the number of steps from
`i` to `x + 1` is one more than to `x`, up to the wrap-around from `n` to `0`, where
`cyclePotential` takes the same value. -/
private theorem cyclePotential_val_add_one_sub {m k : ℕ} (hk : k < m + 3) (i x : Fin (m + 3)) :
    cyclePotential (m + 3) k ((x + 1 - i : Fin (m + 3)) : ℕ) =
      cyclePotential (m + 3) k (((x - i : Fin (m + 3)) : ℕ) + 1) := by
  rw [add_sub_right_comm x 1 i, Fin.val_add, Fin.val_one]
  rcases Nat.lt_or_ge ((x - i : Fin (m + 3)) + 1 : ℕ) (m + 3) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [show ((x - i : Fin (m + 3)) + 1 : ℕ) = m + 3 by have := Fin.is_lt (x - i); omega,
      Nat.mod_self, cyclePotential_self hk]

/-- The potential `cyclePotential` read on the cycle, for the source `i` and the sink `j`, is
harmonic away from `i` and `j`. -/
private theorem harmonicAt_cyclePotential {m : ℕ} {i j x : Fin (m + 3)}
    (hx : x ∉ ({i, j} : Set (Fin (m + 3)))) :
    (cycleGraph (m + 3)).unitNetwork.HarmonicAt
      (fun y => cyclePotential (m + 3) (j - i : Fin (m + 3)) (y - i : Fin (m + 3))) x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  have ht0 : 1 ≤ ((x - i : Fin (m + 3)) : ℕ) := by
    rw [Nat.one_le_iff_ne_zero, Fin.val_ne_zero_iff, sub_ne_zero]
    exact hx.1
  have htk : ((x - i : Fin (m + 3)) : ℕ) ≠ (j - i : Fin (m + 3)) := fun h =>
    hx.2 (sub_left_inj.1 (Fin.ext h))
  have hsub : ((x - 1 - i : Fin (m + 3)) : ℕ) = ((x - i : Fin (m + 3)) : ℕ) - 1 := by
    simp only [sub_right_comm x 1 i, Fin.coe_sub_one, sub_eq_zero, hx.1, ↓reduceIte]
  rw [TauCeti.ElectricalNetwork.harmonicAt_iff, sum_unitNetwork_cycleGraph_cond_mul,
    weight_unitNetwork_cycleGraph (by omega), cyclePotential_val_add_one_sub (Fin.is_lt _), hsub]
  exact cyclePotential_sub_one_add_add_one ht0 htk

/-- The resistance formula on a cycle with at least `3` vertices, for distinct vertices. -/
private theorem effResistance_unitNetwork_cycleGraph_of_ne {m : ℕ} {i j : Fin (m + 3)}
    (hij : i ≠ j) :
    (cycleGraph (m + 3)).unitNetwork.effResistance i j =
      (((j - i : Fin (m + 3)) : ℕ) : ℝ) * ((m + 3 : ℕ) - ((j - i : Fin (m + 3)) : ℕ)) /
        (m + 3 : ℕ) := by
  set N := (cycleGraph (m + 3)).unitNetwork
  set k := ((j - i : Fin (m + 3)) : ℕ) with hk
  have hk0 : k ≠ 0 := by
    rw [hk, Fin.val_ne_zero_iff, sub_ne_zero]
    exact hij.symm
  have hkn : k < m + 3 := Fin.is_lt _
  have hkR : (k : ℝ) < ((m + 3 : ℕ) : ℝ) := by exact_mod_cast hkn
  -- The potential, as a function of the number of steps from `i`.
  set W : Fin (m + 3) → ℝ := fun y => cyclePotential (m + 3) k (y - i : Fin (m + 3))
  have hWi : W i = k * (((m + 3 : ℕ) : ℝ) - k) := by
    simp only [W, sub_self, Fin.val_zero, cyclePotential, zero_le, ↓reduceIte]
    push_cast
    ring
  have hWj : W j = 0 := by simp [W, ← hk, cyclePotential]
  have hN : N.graph.Preconnected := by simpa [N] using preconnected_cycleGraph
  rw [N.effResistance_eq_div hN (W := W) (fun x hx => harmonicAt_cyclePotential hx) (by
    rw [hWi, hWj]
    exact mul_ne_zero (by exact_mod_cast hk0) (sub_ne_zero.2 hkR.ne'))]
  -- The potential sends the current `(n - k) + k = n` out of `i`, its two neighbours carrying the
  -- potentials `k (n - 1 - k)` and `(n - k) (k - 1)`.
  have h1 : W (i - 1) = k * ((m + 2 : ℕ) - k) := by
    simp only [W, sub_right_comm i 1 i, sub_self, Fin.coe_sub_one, ↓reduceIte, cyclePotential]
    split_ifs with h
    · rw [show k = m + 2 by omega]
      push_cast
      ring
    · push_cast
      ring
  have h2 : W (i + 1) = ((m + 3 : ℕ) - k) * (k - 1) := by
    simp only [W, add_sub_cancel_left, Fin.val_one, cyclePotential, show 1 ≤ k by omega,
      ↓reduceIte]
    push_cast
    ring
  have hcur : ∑ y, N.cond i y * (W i - W y) = (m + 3 : ℕ) := by
    rw [show ∑ y, N.cond i y * (W i - W y) = N.weight i * W i - ∑ y, N.cond i y * W y by
        simp [mul_sub, sum_sub_distrib, ← sum_mul, N.weight_eq_sum],
      sum_unitNetwork_cycleGraph_cond_mul, weight_unitNetwork_cycleGraph (by omega), h1, h2, hWi]
    push_cast
    ring
  rw [hcur, hWi, hWj, sub_zero]

/-- **Resistances in a cycle.** In the unit cycle on `n` vertices, `n ≠ 2`, the effective
resistance between `i` and `j` is `d (n - d) / n`, where `d = (j - i : Fin n)`: the two arcs
between `i` and `j`, of `d` and `n - d` edges, are resistors in parallel. For `n = 2` the cycle is
a single edge, of resistance `1`. -/
@[simp]
theorem effResistance_unitNetwork_cycleGraph (hn : n ≠ 2) (i j : Fin n) :
    (cycleGraph n).unitNetwork.effResistance i j =
      (((j - i : Fin n) : ℕ) : ℝ) * (n - ((j - i : Fin n) : ℕ)) / n := by
  rcases lt_or_ge n 3 with h | h
  · obtain rfl : n = 1 := by have := i.pos; omega
    obtain rfl : i = j := Subsingleton.elim _ _
    simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rcases eq_or_ne i j with rfl | hij
  · simp
  exact effResistance_unitNetwork_cycleGraph_of_ne hij

/-- **Edges of a cycle.** In the unit cycle on `n ≥ 3` vertices every edge has resistance
`(n - 1) / n`: it is a unit resistor in parallel with the path of the other `n - 1` edges. -/
theorem effResistance_unitNetwork_cycleGraph_of_adj (hn : 3 ≤ n) {i j : Fin n}
    (h : (cycleGraph n).Adj i j) :
    (cycleGraph n).unitNetwork.effResistance i j = (n - 1) / n := by
  rcases cycleGraph_adj'.1 h with h | h
  · rw [TauCeti.ElectricalNetwork.effResistance_comm,
      effResistance_unitNetwork_cycleGraph (by omega), h, Nat.cast_one, one_mul]
  · rw [effResistance_unitNetwork_cycleGraph (by omega), h, Nat.cast_one, one_mul]

/-- The unit cycle on two vertices is the unit edge, the complete graph on two vertices. -/
private theorem unitNetwork_cycleGraph_two :
    (cycleGraph 2).unitNetwork = (⊤ : SimpleGraph (Fin 2)).unitNetwork := by
  ext a b
  simp only [unitNetwork_cond, cycleGraph_two_eq_top]

/-- **Hitting times on a cycle.** For the simple random walk on the cycle with `n` vertices, the
mean time to hit `j` from `i` is `E_i τ_j = d (n - d)`, where `d = (j - i : Fin n)`. This is the
gambler's ruin: the mean time for the simple random walk on `{0, …, n}` started at `d` to reach
`0` or `n`. -/
theorem meanHittingTime_unitNetwork_cycleGraph (i j : Fin n) :
    (cycleGraph n).unitNetwork.walk.meanHittingTime (Measure.dirac i) {j} =
      (((j - i : Fin n) : ℕ) * (n - ((j - i : Fin n) : ℕ)) : ℕ) := by
  have : NeZero n := ⟨by have := i.pos; omega⟩
  rcases eq_or_ne i j with rfl | hij
  · simp [ProbabilityTheory.Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton i)
      (Set.mem_singleton i)]
  have hN : (cycleGraph n).unitNetwork.graph.Preconnected := by
    simpa using preconnected_cycleGraph
  rw [TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_effResistance _ hN]
  rcases lt_or_ge n 3 with h | h
  · -- On two vertices the cycle is a single edge, of resistance `1`.
    obtain rfl : n = 2 := by have := i.pos; have := j.pos; omega
    rw [unitNetwork_cycleGraph_two]
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | norm_num [Fin.sum_univ_two, effResistance_unitNetwork_top]
  -- For `n ≥ 3` the sums `∑ x, R(c ↔ x)` do not depend on `c`, so Tetali's formula reduces to
  -- `E_i τ_j = n R(i ↔ j)`.
  set d := ((j - i : Fin n) : ℕ) with hd
  have hdn : d ≤ n := (Fin.is_lt _).le
  let g : Fin n → ℝ := fun y => ((y : ℕ) : ℝ) * (n - (y : ℕ)) / n
  have hR (a b : Fin n) : (cycleGraph n).unitNetwork.effResistance a b = g (b - a) :=
    effResistance_unitNetwork_cycleGraph (by omega) a b
  have hsum (c : Fin n) : ∑ x, g (x - c) = ∑ y, g y :=
    Fintype.sum_equiv (Equiv.subRight c) _ _ fun _ => rfl
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have key : (∑ x, (cycleGraph n).unitNetwork.weight x *
      ((cycleGraph n).unitNetwork.effResistance i j +
        (cycleGraph n).unitNetwork.effResistance j x -
        (cycleGraph n).unitNetwork.effResistance x i)) / 2 = (d * (n - d) : ℕ) := by
    simp_rw [weight_unitNetwork_cycleGraph h,
      TauCeti.ElectricalNetwork.effResistance_comm _ _ i, hR]
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [g, ← hd]
    push_cast [hdn]
    field_simp
    ring
  rw [key, ENNReal.ofReal_natCast]

end SimpleGraph
