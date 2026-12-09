/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Extremal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Basic
import TauCeti.Data.Nat.Choose.Basic

/-!
# Edge counts of non-Hamiltonian graphs

A non-Hamiltonian graph on `n` vertices has at most `binom(n - 1, 2) + 1` edges, so a graph
on `n` vertices with at least `binom(n - 1, 2) + 2` edges is Hamiltonian (Ore, 1961). The
bound is attained exactly by Chvátal's graph `C(1, n)`, a complete graph on `n - 1` vertices with
a pendant edge, and, for `n = 5`, by `C(2, 5)` (Bondy, 1972).

Both statements follow from Chvátal's majorisation theorem
`SimpleGraph.exists_chvatalGraph_degree_majorizes`: the degrees of a non-Hamiltonian graph are
bounded, vertex by vertex under a bijection, by those of some `C(m, n)` with `1 ≤ m` and
`2 * m < n`, so by the degree-sum formula it has at most as many edges as `C(m, n)`. The graph
`C(m, n)` has `binom(n - 1, 2) + 1 - binom(m - 1, 2) - (m - 1) * (n - 2 * m - 1)` edges, which is
largest exactly for `m = 1` and, when `n = 5`, also for `m = 2`. In the case of equality the
degrees agree with those of `C(m, n)`, and `C(m, n)` is determined by its degrees. Graphs on
fewer than three vertices have at most `binom(n, 2) ≤ binom(n - 1, 2) + 1` edges, so the edge
bound and the sufficient condition need no lower bound on `n`.

## Main results

* `TauCeti.card_edgeFinset_chvatalGraph`: `C(m, n)` has
  `binom(m, 2) + m * (n - m) + binom(n - 2 * m, 2)` edges when `m ≤ n`.
* `TauCeti.card_edgeFinset_chvatalGraph_add`: for `1 ≤ m` and `2 * m < n`, `C(m, n)` has
  `binom(n - 1, 2) + 1 - binom(m - 1, 2) - (m - 1) * (n - 2 * m - 1)` edges;
  `TauCeti.card_edgeFinset_chvatalGraph_of_two_mul_lt` gives the closed form
  `binom(n - m, 2) + m * m`.
* `TauCeti.card_edgeFinset_chvatalGraph_le`, `TauCeti.card_edgeFinset_chvatalGraph_eq_iff`: for
  `1 ≤ m` and `2 * m < n`, `C(m, n)` has at most `binom(n - 1, 2) + 1` edges, with equality
  exactly for `m = 1` and for `m = 2`, `n = 5`.
* `TauCeti.eq_chvatalGraph_of_forall_degree_eq`: a graph on `Fin n` with the degrees of `C(m, n)`
  at every vertex is `C(m, n)`; `SimpleGraph.nonempty_iso_chvatalGraph_of_forall_degree_eq` is the
  form for a graph whose degrees match those of `C(m, n)` under a bijection.
* `SimpleGraph.card_edgeFinset_le_of_not_isHamiltonian`: a non-Hamiltonian graph on `n`
  vertices has at most `binom(n - 1, 2) + 1` edges.
* `SimpleGraph.isHamiltonian_of_choose_add_two_le_card_edgeFinset`: a graph on `n` vertices
  with at least `binom(n - 1, 2) + 2` edges is Hamiltonian.
* `SimpleGraph.not_isHamiltonian_iff_of_card_edgeFinset_eq`: a graph on `n ≥ 3` vertices with
  exactly `binom(n - 1, 2) + 1` edges is non-Hamiltonian if and only if it is isomorphic to
  `C(1, n)`, or `n = 5` and it is isomorphic to `C(2, 5)`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Corollary 4.6, p. 60.
* O. Ore, *Arc coverings of graphs*, Annali di Matematica Pura ed Applicata 55 (1961), 315–321.
* J. A. Bondy, *Variations on the Hamiltonian theme*, Canadian Mathematical Bulletin 15 (1972),
  57–62.
-/

public section

open Finset

namespace TauCeti

variable {m n : ℕ}

/-- **The edge count of Chvátal's graph.** For `m ≤ n`, the graph `C(m, n)` has
`binom(m, 2) + m * (n - m) + binom(n - 2 * m, 2)` edges: those of the complete graph on its last
`m` vertices, those joining these to the other `n - m` vertices, and those of the complete graph
on the vertices `i` with `m ≤ i < n - m`, of which there are none when `n ≤ 2 * m`. -/
theorem card_edgeFinset_chvatalGraph (h : m ≤ n) :
    #(chvatalGraph m n).edgeFinset = m.choose 2 + m * (n - m) + (n - 2 * m).choose 2 := by
  -- Split the vertices into the first `a = min m (n - m)` vertices, of degree `m`, the next `k`,
  -- of degree `n - m - 1`, and the last `m`, of degree `n - 1`.
  obtain ⟨a, k, ha, rfl⟩ : ∃ a k, a = min m (k + a) ∧ n = a + k + m :=
    ⟨min m (n - m), n - m - min m (n - m), by omega, by omega⟩
  let d : ℕ → ℕ := fun i => if a + k + m ≤ i + m then a + k + m - 1
    else if m ≤ i then a + k + m - m - 1 else m
  have hsum : ∑ i ∈ range (a + k + m), d i = 2 * #(chvatalGraph m (a + k + m)).edgeFinset := by
    rw [← Fin.sum_univ_eq_sum_range, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp only [d, chvatalGraph_degree]
  have h₁ : ∑ i ∈ range a, d i = a * m := by
    rw [sum_const_nat (m := m) fun i hi => ?_, card_range]
    simp only [d, mem_range] at hi ⊢
    split_ifs <;> omega
  have h₂ : ∑ i ∈ range k, d (a + i) = k * (a + k - 1) := by
    rw [sum_const_nat (m := a + k - 1) fun i hi => ?_, card_range]
    simp only [d, mem_range] at hi ⊢
    split_ifs <;> omega
  have h₃ : ∑ i ∈ range m, d (a + k + i) = m * (a + k + m - 1) := by
    rw [sum_const_nat (m := a + k + m - 1) fun i hi => ?_, card_range]
    simp only [d, mem_range] at hi ⊢
    split_ifs <;> omega
  rw [sum_range_add, sum_range_add, h₁, h₂, h₃] at hsum
  apply Nat.eq_of_mul_eq_mul_left two_pos
  rw [← hsum]
  rcases le_or_gt m (k + a) with hm | hm
  · -- Then `a = m`.
    obtain rfl : m = a := by omega
    rw [show m + k + m - 2 * m = k by omega, show m + k + m - m = m + k by omega]
    apply Nat.cast_injective (R := ℚ)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp only [zero_add]
        push_cast [Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ k by omega)]
        ring
    · push_cast [Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ m + k + m by omega),
        Nat.cast_sub (show 1 ≤ m + k by omega)]
      ring
  · -- Then `k = 0` and the middle block is empty.
    obtain rfl : k = 0 := by omega
    rw [show a + 0 + m - 2 * m = 0 by omega, show a + 0 + m - m = a by omega]
    apply Nat.cast_injective (R := ℚ)
    push_cast [Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ a + 0 + m by omega)]
    ring

/-- For `1 ≤ m` and `2 * m < n`, the graph `C(m, n)` has `binom(n - 1, 2) + 1` edges less
`binom(m - 1, 2) + (m - 1) * (n - 2 * m - 1)`. So it has at most `binom(n - 1, 2) + 1` edges, with
equality exactly for `m = 1` and for `m = 2`, `n = 5`. -/
theorem card_edgeFinset_chvatalGraph_add (hm : 1 ≤ m) (hmn : 2 * m < n) :
    #(chvatalGraph m n).edgeFinset + (m - 1).choose 2 + (m - 1) * (n - 2 * m - 1) =
      (n - 1).choose 2 + 1 := by
  rw [card_edgeFinset_chvatalGraph (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * j + 3 + k := ⟨n - 2 * j - 3, by omega⟩
  rw [show 2 * j + 3 + k - (j + 1) = j + 2 + k by omega, show 2 * j + 3 + k - 2 * (j + 1) = k + 1 by
    omega, show 2 * j + 3 + k - 1 = 2 * j + 2 + k by omega, show k + 1 - 1 = k by omega,
    Nat.add_sub_cancel]
  apply Nat.cast_injective (R := ℚ)
  push_cast [Nat.cast_choose_two]
  ring

/-- The edge count of Chvátal's graph in closed form: for `2 * m < n`, the last `n - m` vertices
of `C(m, n)` form a clique, and the first `m` vertices each have `m` neighbours in that clique. -/
@[simp]
theorem card_edgeFinset_chvatalGraph_of_two_mul_lt (hmn : 2 * m < n) :
    #(chvatalGraph m n).edgeFinset = (n - m).choose 2 + m * m := by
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
  -- These cancellation equations let nlinarith expand the truncated subtractions in hsum.
  have h₁ : n - m + m = n := by omega
  have h₂ : n - m - 1 + 1 = n - m := by omega
  have h₃ : n - 2 * m - 1 + 2 * m + 1 = n := by omega
  nlinarith [Nat.two_mul_choose_two (n - m)]

/-- No Chvátal extremal graph has more than `binom(n - 1, 2) + 1` edges. -/
theorem card_edgeFinset_chvatalGraph_le (hm : 1 ≤ m) (hmn : 2 * m < n) :
    #(chvatalGraph m n).edgeFinset ≤ (n - 1).choose 2 + 1 := by
  have := card_edgeFinset_chvatalGraph_add hm hmn
  omega

/-- The largest Chvátal extremal graphs are `C(1, n)` and the exceptional graph `C(2, 5)`. -/
theorem card_edgeFinset_chvatalGraph_eq_iff (hm : 1 ≤ m) (hmn : 2 * m < n) :
    #(chvatalGraph m n).edgeFinset = (n - 1).choose 2 + 1 ↔ m = 1 ∨ m = 2 ∧ n = 5 := by
  have hC := card_edgeFinset_chvatalGraph_add hm hmn
  constructor
  · intro he
    have h₁ : (m - 1).choose 2 = 0 := by omega
    have h₂ : (m - 1) * (n - 2 * m - 1) = 0 := by omega
    rw [Nat.choose_eq_zero_iff] at h₁
    rcases Nat.mul_eq_zero.mp h₂ with h₂ | h₂ <;> omega
  · intro h
    have h₁ : (m - 1).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h₂ : (m - 1) * (n - 2 * m - 1) = 0 := by rcases h with rfl | ⟨rfl, rfl⟩ <;> simp
    omega

/-- The neighbourhoods in a graph on `Fin n` with the degrees of `C(m, n)` are those of
`C(m, n)`: every other vertex for the last `m` vertices, the last `m` vertices for the first `m`
vertices, and the vertices from `m` on for the others. -/
private theorem neighborFinset_eq_of_forall_degree_eq {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (h : ∀ i, H.degree i = (chvatalGraph m n).degree i) (i : Fin n) :
    H.neighborFinset i = if n ≤ (i : ℕ) + m then univ.erase i
      else if m ≤ (i : ℕ) then ({j | m ≤ (j : ℕ)} : Finset (Fin n)).erase i
      else ({j | n ≤ (j : ℕ) + m} : Finset (Fin n)) := by
  -- The last `m` vertices are adjacent to every other vertex.
  have hT {i j : Fin n} (hi : n ≤ (i : ℕ) + m) (hij : i ≠ j) : H.Adj i j :=
    (H.degree_eq_card_sub_one i).mp (by rw [h, chvatalGraph_degree_of_le hi, Fintype.card_fin]) hij
  -- So the first `m` vertices, of degree `m`, are adjacent to the last `m` vertices only.
  have hL {i : Fin n} (hi : (i : ℕ) < m) (hin : (i : ℕ) + m < n) :
      H.neighborFinset i = ({j | n ≤ (j : ℕ) + m} : Finset (Fin n)) := by
    refine (eq_of_subset_of_card_le (fun j hj => ?_) ?_).symm
    · simp only [mem_filter, mem_univ, true_and] at hj
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hT (i := j) (j := i) hj fun hji => by rw [hji] at hj; omega).symm
    · rw [SimpleGraph.card_neighborFinset_eq_degree, h, chvatalGraph_degree_of_lt hi hin,
        Fin.card_filter_le_val_add]
      omega
  split_ifs with h₁ h₂
  · ext j
    simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
    exact ⟨fun hij => (H.ne_of_adj hij).symm, fun hji => hT h₁ (Ne.symm hji)⟩
  · -- The other vertices are not adjacent to the first `m`, and their degree is `n - m - 1`.
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · have hij := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
      simp only [mem_erase, mem_filter, mem_univ, true_and]
      refine ⟨(H.ne_of_adj hij).symm, not_lt.mp fun hj' => ?_⟩
      have hjn : (j : ℕ) + m < n := by omega
      have := (SimpleGraph.mem_neighborFinset _ _ _).mpr hij.symm
      rw [hL hj' hjn] at this
      simp only [mem_filter, mem_univ, true_and] at this
      exact h₁ this
    · rw [SimpleGraph.card_neighborFinset_eq_degree, h,
        chvatalGraph_degree_of_le_of_lt h₂ (by omega), card_erase_of_mem (by simpa using h₂),
        Fin.card_filter_le_val]
  · exact hL (by omega) (by omega)

/-- **Chvátal's graph is determined by its degrees.** A graph on `Fin n` whose degree at every
vertex is that of `C(m, n)` is `C(m, n)`. -/
theorem eq_chvatalGraph_of_forall_degree_eq {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (h : ∀ i, H.degree i = (chvatalGraph m n).degree i) : H = chvatalGraph m n := by
  ext i j
  rw [← H.mem_neighborFinset, ← (chvatalGraph m n).mem_neighborFinset,
    neighborFinset_eq_of_forall_degree_eq h, neighborFinset_eq_of_forall_degree_eq fun _ => rfl]

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A graph whose degrees match those of `C(m, n)` under a bijection `e` of its vertices with
`Fin n` is isomorphic to `C(m, n)`. -/
theorem nonempty_iso_chvatalGraph_of_forall_degree_eq {m n : ℕ} (e : V ≃ Fin n)
    (h : ∀ v, G.degree v = (chvatalGraph m n).degree (e v)) :
    Nonempty (G ≃g chvatalGraph m n) := by
  classical
  have hmap : G.map e = chvatalGraph m n := by
    refine eq_chvatalGraph_of_forall_degree_eq fun i => ?_
    have hdeg := (Iso.map e G).degree_eq (e.symm i)
    rw [Iso.map_apply, e.apply_symm_apply] at hdeg
    rw [hdeg, h, e.apply_symm_apply]
  exact ⟨hmap ▸ Iso.map e G⟩

variable [DecidableEq V]

/-- **Edge count of non-Hamiltonian graphs.** A non-Hamiltonian graph on `n` vertices has at
most `binom(n - 1, 2) + 1` edges. -/
theorem card_edgeFinset_le_of_not_isHamiltonian (hG : ¬G.IsHamiltonian) :
    #G.edgeFinset ≤ (Fintype.card V - 1).choose 2 + 1 := by
  by_cases hn : 3 ≤ Fintype.card V
  · obtain ⟨m, hm, hmn, e, he⟩ := exists_chvatalGraph_degree_majorizes hn hG
    exact (card_edgeFinset_le_of_degree_le e he).trans (card_edgeFinset_chvatalGraph_le hm hmn)
  · -- On fewer than three vertices, `binom(n, 2) ≤ binom(n - 1, 2) + 1`.
    refine G.card_edgeFinset_le_card_choose_two.trans ?_
    interval_cases Fintype.card V <;> decide

/-- **Ore's edge-count theorem.** A graph on `n` vertices with at least `binom(n - 1, 2) + 2` edges
is Hamiltonian. The hypothesis already excludes graphs on fewer than three vertices. -/
theorem isHamiltonian_of_choose_add_two_le_card_edgeFinset
    (hG : (Fintype.card V - 1).choose 2 + 2 ≤ #G.edgeFinset) : G.IsHamiltonian := by
  by_contra h
  have := card_edgeFinset_le_of_not_isHamiltonian h
  omega

/-- **The extremal non-Hamiltonian graphs.** A graph on `n ≥ 3` vertices with exactly
`binom(n - 1, 2) + 1` edges is non-Hamiltonian if and only if it is isomorphic to `C(1, n)`, or
`n = 5` and it is isomorphic to `C(2, 5)`. -/
theorem not_isHamiltonian_iff_of_card_edgeFinset_eq (hn : 3 ≤ Fintype.card V)
    (hG : #G.edgeFinset = (Fintype.card V - 1).choose 2 + 1) :
    ¬G.IsHamiltonian ↔ Nonempty (G ≃g chvatalGraph 1 (Fintype.card V)) ∨
      Fintype.card V = 5 ∧ Nonempty (G ≃g chvatalGraph 2 (Fintype.card V)) := by
  refine ⟨fun hH => ?_, ?_⟩
  · obtain ⟨m, hm, hmn, e, he⟩ := exists_chvatalGraph_degree_majorizes hn hH
    have hle := card_edgeFinset_le_of_degree_le e he
    have hC := card_edgeFinset_chvatalGraph_add hm hmn
    -- The edge counts agree, so `m = 1` or `m = 2`, `n = 5`, and the degrees agree.
    have hm' : m = 1 ∨ m = 2 ∧ Fintype.card V = 5 := by
      have h₁ : (m - 1).choose 2 = 0 := by omega
      have h₂ : (m - 1) * (Fintype.card V - 2 * m - 1) = 0 := by omega
      rw [Nat.choose_eq_zero_iff] at h₁
      rcases Nat.mul_eq_zero.mp h₂ with h₂ | h₂ <;> omega
    have hdeg := degree_eq_of_degree_le_of_card_edgeFinset_le e he (by omega)
    rcases hm' with rfl | ⟨rfl, h5⟩
    · exact Or.inl (nonempty_iso_chvatalGraph_of_forall_degree_eq e hdeg)
    · exact Or.inr ⟨h5, nonempty_iso_chvatalGraph_of_forall_degree_eq e hdeg⟩
  · rintro (⟨⟨f⟩⟩ | ⟨h5, ⟨f⟩⟩)
    · rw [f.isHamiltonian_iff]
      exact not_isHamiltonian_chvatalGraph le_rfl (by omega)
    · rw [f.isHamiltonian_iff]
      exact not_isHamiltonian_chvatalGraph (by omega) (by omega)

end SimpleGraph
