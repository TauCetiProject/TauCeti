/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Extremal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# An edge-count condition for Hamiltonicity

A non-Hamiltonian graph on `n ≥ 3` vertices has at most `Nat.choose (n - 1) 2 + 1` edges.
Consequently, `Nat.choose (n - 1) 2 + 2` edges suffice for a Hamilton cycle. The bound follows
from Chvátal's degree-majorisation theorem and the edge counts of his extremal graphs:
`C(m, n)` has `Nat.choose (n - m) 2 + m * m` edges. Among the parameters `1 ≤ m`, `2 * m < n`,
this count is largest precisely when `m = 1`, or when `m = 2` and `n = 5`.

The sufficient condition below needs no separate lower bound on `n`: its edge-count hypothesis
already excludes graphs on fewer than three vertices.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Corollary 4.6, p. 60.
-/

public section

open Finset

namespace TauCeti

variable {m n : ℕ}

/-- The edge count of Chvátal's extremal graph: the last `n - m` vertices form a clique,
and the remaining `m` vertices each have `m` neighbours in that clique. -/
@[simp]
theorem chvatalGraph_card_edgeFinset (hmn : 2 * m < n) :
    (chvatalGraph m n).edgeFinset.card = (n - m).choose 2 + m * m := by
  have hm : m ≤ n := by omega
  -- Relative to degree `n - m - 1`, the first block has a deficit of `n - 2 * m - 1`
  -- per vertex and the last block has a surplus of `m` per vertex.
  have hsum : (∑ i : Fin n, (chvatalGraph m n).degree i) + m * (n - 2 * m - 1) =
      n * (n - m - 1) + m * m := by
    calc
      _ = ∑ i : Fin n, ((chvatalGraph m n).degree i +
          if (i : ℕ) < m then n - 2 * m - 1 else 0) := by
        simp [sum_add_distrib, sum_ite, Fin.card_filter_val_lt, Nat.min_eq_right hm]
      _ = ∑ i : Fin n, ((n - m - 1) + if n ≤ (i : ℕ) + m then m else 0) := by
        apply sum_congr rfl
        intro i _
        rw [chvatalGraph_degree]
        split_ifs <;> omega
      _ = _ := by
        simp [sum_add_distrib, sum_ite, Fin.card_filter_le_val_add, Nat.min_eq_right hm]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  have hchoose : 2 * (n - m).choose 2 = (n - m) * (n - m - 1) := by
    simpa [Nat.descFactorial_succ, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose (n - m) 2).symm
  have h₁ : n - m + m = n := by omega
  have h₂ : n - m - 1 + 1 = n - m := by omega
  have h₃ : n - 2 * m - 1 + 2 * m + 1 = n := by omega
  nlinarith

private theorem chvatalGraph_edge_count_defect (hm : 1 ≤ m) (hmn : 2 * m < n) :
    2 * (chvatalGraph m n).edgeFinset.card + (m - 1) * (m - 2) +
      2 * (m - 1) * (n - 2 * m - 1) = 2 * ((n - 1).choose 2 + 1) := by
  rw [chvatalGraph_card_edgeFinset hmn]
  have hc (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
    simpa [Nat.descFactorial_succ, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose k 2).symm
  have h₁ : n - m + m = n := by omega
  have h₂ : n - m - 1 + 1 = n - m := by omega
  have h₃ : n - 1 + 1 = n := by omega
  have h₄ : n - 1 - 1 + 2 = n := by omega
  have h₅ : n - 2 * m - 1 + 2 * m + 1 = n := by omega
  have h₆ : m - 1 + 1 = m := by omega
  by_cases hm' : m = 1
  · subst m
    simp
  · have h₇ : m - 2 + 2 = m := by omega
    nlinarith [hc (n - m), hc (n - 1)]

/-- No Chvátal extremal graph has more than `Nat.choose (n - 1) 2 + 1` edges. -/
theorem chvatalGraph_card_edgeFinset_le (hm : 1 ≤ m) (hmn : 2 * m < n) :
    (chvatalGraph m n).edgeFinset.card ≤ (n - 1).choose 2 + 1 := by
  have := chvatalGraph_edge_count_defect hm hmn
  omega

/-- The largest Chvátal extremal graphs are `C(1, n)` and the exceptional graph `C(2, 5)`. -/
theorem chvatalGraph_card_edgeFinset_eq_iff (hm : 1 ≤ m) (hmn : 2 * m < n) :
    (chvatalGraph m n).edgeFinset.card = (n - 1).choose 2 + 1 ↔
      m = 1 ∨ m = 2 ∧ n = 5 := by
  have h := chvatalGraph_edge_count_defect hm hmn
  constructor
  · intro he
    rw [he] at h
    have hzero : (m - 1) * (m - 2) = 0 ∧ (m - 1) * (n - 2 * m - 1) = 0 := by
      constructor <;> nlinarith
    simp only [Nat.mul_eq_zero] at hzero
    omega
  · rintro (rfl | ⟨rfl, rfl⟩) <;> omega

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A non-Hamiltonian graph on `n` vertices has at most `Nat.choose (n - 1) 2 + 1` edges. -/
theorem card_edgeFinset_le_choose_add_one_of_not_isHamiltonian (hG : ¬G.IsHamiltonian) :
    G.edgeFinset.card ≤ (Fintype.card V - 1).choose 2 + 1 := by
  by_cases hn : 3 ≤ Fintype.card V
  · obtain ⟨m, hm, hmn, e, he⟩ := exists_chvatalGraph_degree_majorizes hn hG
    have hsum : (∑ v, G.degree v) ≤
        ∑ v, (chvatalGraph m (Fintype.card V)).degree (e v) :=
      sum_le_sum fun v _ => he v
    rw [e.sum_comp (fun i => (chvatalGraph m (Fintype.card V)).degree i),
      G.sum_degrees_eq_twice_card_edges,
      SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
    exact (Nat.le_of_mul_le_mul_left hsum (by decide)).trans
      (chvatalGraph_card_edgeFinset_le hm hmn)
  · have hbound := G.card_edgeFinset_le_card_choose_two
    apply hbound.trans
    interval_cases Fintype.card V <;> decide

/-- **The edge-count criterion for Hamiltonicity.** A graph on `n` vertices with at least
`Nat.choose (n - 1) 2 + 2` edges is Hamiltonian. -/
theorem isHamiltonian_of_choose_add_two_le_card_edgeFinset
    (hG : (Fintype.card V - 1).choose 2 + 2 ≤ G.edgeFinset.card) : G.IsHamiltonian := by
  by_contra h
  have := card_edgeFinset_le_choose_add_one_of_not_isHamiltonian h
  omega

end SimpleGraph
