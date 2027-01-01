/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.StandardGraphs
public import TauCeti.Combinatorics.SimpleGraph.Matching.TutteBerge

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.FactorCritical
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.MaximumMatching

/-!
# The Gallai–Edmonds decomposition of small graphs

This file evaluates the Gallai–Edmonds sets `D(G)`, `A(G)` and `C(G)` on particular small graphs,
from the closed forms in `TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.StandardGraphs`,
and checks on them the statements of the structure theorem and of Gallai's lemma.

* **`K_(1,3)` and `K_(2,3)`.** `D` is the larger side, `A` the smaller side and `C` is empty. The
  set `A` attains equality in the Tutte–Berge formula, with values `2 · 1 + 3 = 4 + 1` and
  `2 · 2 + 3 = 5 + 2`, where the three odd components are counted directly. Every maximum matching
  matches `A` into `D` and leaves the remaining vertices of `D` unmatched.
* **Graphs with a perfect matching.** For the path `a b c d`, the complete graph `K_4` and the
  Petersen graph, `C` is the whole vertex set and `D` and `A` are empty.
* **Factor-critical graphs.** The `5`-cycle, `K_5` and a single vertex are factor-critical. The path
  on three vertices is not, although a matching misses exactly one of its vertices.
* **Disjoint sums.** One edge and an isolated vertex have `A` empty and `D`, `C` nonempty; a path on
  three vertices and an edge have all three sets nonempty. In two disjoint triangles every vertex
  is missed by some maximum matching, but the graph is not factor-critical, so connectedness cannot
  be dropped in Gallai's lemma (`SimpleGraph.isFactorCriticalOn_univ_iff`).
* **Degenerate cases.** In an edgeless graph `D` is everything; on the empty vertex type all three
  sets are empty.

## References

* R. Diestel, *Graph Theory*, sixth edition, 2025, Chapter 2, pp. 45–47.
* M. X. Goemans, *Advanced Combinatorial Optimization*, MIT course 18.438, Lecture 3 (2009),
  Theorem 2, p. 3-2.
-/

public section

open SimpleGraph Set

namespace TauCeti.Examples.GallaiEdmonds

/-! ### The star `K_(1,3)` -/

/-- The star `K_(1,3)` has at least three vertices, so its decomposition is that of a star with at
least two leaves. -/
theorem three_le_card_fin_four : 3 ≤ ENat.card (Fin 4) := by
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_num

/-- `K_(1,3)`: `D` is the set of leaves, `A` consists of the centre and `C` is empty. -/
example : (starGraph (0 : Fin 4)).gallaiEdmondsD = {1, 2, 3} ∧
    (starGraph (0 : Fin 4)).gallaiEdmondsA = {0} ∧ (starGraph (0 : Fin 4)).gallaiEdmondsC = ∅ := by
  have h := three_le_card_fin_four
  refine ⟨?_, gallaiEdmondsA_starGraph 0 h, gallaiEdmondsC_starGraph 0 h⟩
  rw [gallaiEdmondsD_starGraph 0 h]
  ext v
  fin_cases v <;> simp

/-- Deleting the centre of `K_(1,3)` leaves three odd components, so the centre attains equality in
the Tutte–Berge formula: `2 · 1 + 3 = 4 + 1`. -/
example : (starGraph (0 : Fin 4)).numOddComponents {0} = 3 ∧
    2 * (starGraph (0 : Fin 4)).matchingNum + (starGraph (0 : Fin 4)).numOddComponents {0} =
      ENat.card (Fin 4) + ({0} : Set (Fin 4)).encard := by
  have h : (starGraph (0 : Fin 4)).numOddComponents {0} = 3 := by
    rw [(IsBipartiteWith.starGraph (0 : Fin 4)).isVertexCover_left.numOddComponents_eq_ncard_compl,
      ncard_compl, ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨h, ?_⟩
  rw [h, matchingNum_starGraph, encard_singleton, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_num

/-- Every maximum matching of `K_(1,3)` consists of the edge from the centre to one leaf. -/
example {M : (starGraph (0 : Fin 4)).Subgraph} (hM : M.IsMaximumMatching) :
    ∃ v ≠ 0, M.Adj 0 v ∧ M.verts = {0, v} := by
  have h := three_le_card_fin_four
  obtain ⟨v, hv, hadj⟩ := hM.gallaiEdmonds.1 0 (by rw [gallaiEdmondsA_starGraph 0 h]; rfl)
  rw [gallaiEdmondsD_starGraph 0 h] at hv
  refine ⟨v, hv, hadj, (eq_of_subset_of_ncard_le
    (insert_subset hadj.fst_mem (singleton_subset_iff.mpr hadj.snd_mem)) ?_).symm⟩
  rw [ncard_pair (Ne.symm hv), hM.isMatching.ncard_verts, hM.ncard_edgeSet_eq_toNat,
    matchingNum_starGraph]
  simp

/-! ### The complete bipartite graph `K_(2,3)` -/

/-- The first side of `K_(2,3)` is smaller than the second. -/
theorem card_fin_two_lt_card_fin_three : ENat.card (Fin 2) < ENat.card (Fin 3) := by
  rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Fintype.card_fin]
  norm_num

/-- The matching number of `K_(2,3)` is `2`. -/
theorem matchingNum_completeBipartiteGraph_fin_two_fin_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).matchingNum = 2 := by
  rw [matchingNum_completeBipartiteGraph, min_eq_left card_fin_two_lt_card_fin_three.le]
  simp

/-- `K_(2,3)`: `D` is the side with three vertices, `A` the side with two, and `C` is empty. -/
example : (completeBipartiteGraph (Fin 2) (Fin 3)).gallaiEdmondsD = range Sum.inr ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).gallaiEdmondsA = range Sum.inl ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).gallaiEdmondsC = ∅ :=
  ⟨gallaiEdmondsD_completeBipartiteGraph card_fin_two_lt_card_fin_three,
    gallaiEdmondsA_completeBipartiteGraph card_fin_two_lt_card_fin_three,
    gallaiEdmondsC_completeBipartiteGraph card_fin_two_lt_card_fin_three⟩

/-- Deleting the two vertices of `A(K_(2,3))` leaves three odd components, so this set attains
equality in the Tutte–Berge formula: `2 · 2 + 3 = 5 + 2`. -/
example : (completeBipartiteGraph (Fin 2) (Fin 3)).numOddComponents (range Sum.inl) = 3 ∧
    2 * (completeBipartiteGraph (Fin 2) (Fin 3)).matchingNum +
        (completeBipartiteGraph (Fin 2) (Fin 3)).numOddComponents (range Sum.inl) =
      ENat.card (Fin 2 ⊕ Fin 3) + (range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3)).encard := by
  have h : (completeBipartiteGraph (Fin 2) (Fin 3)).numOddComponents (range Sum.inl) = 3 := by
    have hc := (IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 3)).isVertexCover_left
    rw [hc.numOddComponents_eq_ncard_compl, compl_range_inl,
      ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨h, ?_⟩
  rw [h, matchingNum_completeBipartiteGraph_fin_two_fin_three, Sum.inl_injective.encard_range,
    ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Every maximum matching of `K_(2,3)` matches the two vertices of `A` to two different vertices of
`D`, and leaves exactly one vertex of `D` unmatched. -/
example {M : (completeBipartiteGraph (Fin 2) (Fin 3)).Subgraph} (hM : M.IsMaximumMatching) :
    (∃ v w, v ≠ w ∧ M.Adj (.inl 0) (.inr v) ∧ M.Adj (.inl 1) (.inr w)) ∧
      (range Sum.inr \ M.verts).ncard = 1 := by
  have hA (i : Fin 2) : ∃ v, M.Adj (.inl i) (.inr v) := by
    obtain ⟨d, hd, hadj⟩ := hM.gallaiEdmonds.1 (.inl i)
      (by
        rw [gallaiEdmondsA_completeBipartiteGraph card_fin_two_lt_card_fin_three]
        exact mem_range_self i)
    rw [gallaiEdmondsD_completeBipartiteGraph card_fin_two_lt_card_fin_three] at hd
    obtain ⟨v, rfl⟩ := hd
    exact ⟨v, hadj⟩
  obtain ⟨v, hv⟩ := hA 0
  obtain ⟨w, hw⟩ := hA 1
  refine ⟨⟨v, w, ?_, hv, hw⟩, ?_⟩
  · rintro rfl
    exact absurd (hM.isMatching.eq_of_adj_right hv hw) (by simp)
  · have hD : range Sum.inr \ M.verts = M.vertsᶜ := by
      ext (i | j)
      · simpa using (hA i).elim fun _ h ↦ h.fst_mem
      · simp
    rw [hD, ncard_compl, hM.isMatching.ncard_verts, hM.ncard_edgeSet_eq_toNat,
      matchingNum_completeBipartiteGraph_fin_two_fin_three]
    simp

/-! ### Graphs with a perfect matching -/

/-- The path `a b c d`: `C` is everything, and `D` and `A` are empty. -/
example : (pathGraph 4).gallaiEdmondsC = univ ∧ (pathGraph 4).gallaiEdmondsD = ∅ ∧
    (pathGraph 4).gallaiEdmondsA = ∅ := by
  have hC := gallaiEdmondsC_pathGraph_of_even (n := 4) (by decide)
  have hD := gallaiEdmondsC_eq_univ_iff.mp hC
  exact ⟨hC, hD, gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_empty hD⟩

/-- The complete graph `K_4`: `C` is everything, and `D` and `A` are empty. -/
example : (⊤ : SimpleGraph (Fin 4)).gallaiEdmondsC = univ ∧
    (⊤ : SimpleGraph (Fin 4)).gallaiEdmondsD = ∅ ∧
    (⊤ : SimpleGraph (Fin 4)).gallaiEdmondsA = ∅ := by
  have hC := gallaiEdmondsC_top_of_even (V := Fin 4)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
  have hD := gallaiEdmondsC_eq_univ_iff.mp hC
  exact ⟨hC, hD, gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_empty hD⟩

/-- The Petersen graph: `C` is everything, and `D` and `A` are empty. -/
example : petersenGraph.gallaiEdmondsC = univ ∧ petersenGraph.gallaiEdmondsD = ∅ ∧
    petersenGraph.gallaiEdmondsA = ∅ := by
  have hD : petersenGraph.gallaiEdmondsD = ∅ := by
    rw [gallaiEdmondsD_eq_empty_iff, ← two_mul_matchingNum_eq_card_iff, matchingNum_petersenGraph,
      ENat.card_eq_coe_fintype_card, petersenGraph_card.1]
    norm_num
  exact ⟨gallaiEdmondsC_eq_univ_iff.mpr hD, hD,
    gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_empty hD⟩

/-! ### Factor-critical graphs -/

/-- The `5`-cycle is factor-critical, and `D` is everything. -/
example : (cycleGraph 5).IsFactorCriticalOn univ ∧ (cycleGraph 5).gallaiEdmondsD = univ :=
  ⟨isFactorCriticalOn_univ_cycleGraph_iff.mpr (by decide),
    gallaiEdmondsD_cycleGraph_of_odd (by decide)⟩

/-- The complete graph `K_5` is factor-critical. -/
example : (⊤ : SimpleGraph (Fin 5)).IsFactorCriticalOn univ := by
  rw [IsClique.isFactorCriticalOn_iff (by simp) (toFinite _), ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- A graph on a single vertex is factor-critical: the matching that misses the vertex is empty. -/
example (G : SimpleGraph Unit) : G.IsFactorCriticalOn univ := by
  rw [univ_unique]
  exact isFactorCriticalOn_singleton _

/-- The path `a b c` has a matching that misses exactly the vertex `c`, but it is not
factor-critical: every maximum matching covers `b`. -/
example : (∃ M : (pathGraph 3).Subgraph, M.IsMatching ∧ M.verts = univ \ {2}) ∧
    (∀ M : (pathGraph 3).Subgraph, M.IsMaximumMatching → 1 ∈ M.verts) ∧
    ¬(pathGraph 3).IsFactorCriticalOn univ := by
  have h1 : 1 ∉ (pathGraph 3).gallaiEdmondsD := by
    rw [gallaiEdmondsD_pathGraph_of_odd (by decide)]
    simp
  refine ⟨⟨(pathGraph 3).subgraphOfAdj (v := 0) (w := 1) (by simp [pathGraph_adj]),
    .subgraphOfAdj _, ?_⟩, notMem_gallaiEdmondsD_iff.mp h1, fun h ↦ h1 ?_⟩
  · ext v
    fin_cases v <;> simp
  · rw [h.gallaiEdmondsD_eq_univ]
    exact mem_univ 1

/-! ### Disjoint sums -/

/-- One edge and an isolated vertex: `D` is the isolated vertex, `A` is empty and `C` consists of
the two ends of the edge. -/
example : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)).gallaiEdmondsD = {.inr ()} ∧
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)).gallaiEdmondsA = ∅ ∧
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)).gallaiEdmondsC = {.inl 0, .inl 1} := by
  have hC := gallaiEdmondsC_top_of_even (V := Fin 2) (by simp)
  have hD := gallaiEdmondsC_eq_univ_iff.mp hC
  have hA := gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_empty hD
  have hA' := gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_univ (gallaiEdmondsD_bot (V := Unit))
  have hC' := gallaiEdmondsC_eq_empty_of_gallaiEdmondsD_eq_univ (gallaiEdmondsD_bot (V := Unit))
  refine ⟨?_, ?_, ?_⟩
  · ext (i | i) <;> simp [hD]
  · simp [hA, hA']
  · rw [gallaiEdmondsC_sum (by simp) (by simp), hC, hC']
    ext (i | i)
    · fin_cases i <;> simp
    · simp

/-- The disjoint sum of the path `a b c` and an edge has all three sets nonempty: `D = {a, c}`,
`A = {b}` and `C` consists of the two ends of the edge. -/
example : (pathGraph 3 ⊕g pathGraph 2).gallaiEdmondsD = {.inl 0, .inl 2} ∧
    (pathGraph 3 ⊕g pathGraph 2).gallaiEdmondsA = {.inl 1} ∧
    (pathGraph 3 ⊕g pathGraph 2).gallaiEdmondsC = {.inr 0, .inr 1} := by
  have hC := gallaiEdmondsC_pathGraph_of_even (n := 2) (by decide)
  have hD := gallaiEdmondsC_eq_univ_iff.mp hC
  have hA := gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_empty hD
  rw [gallaiEdmondsD_sum (by simp) (by simp), gallaiEdmondsA_sum (by simp) (by simp),
    gallaiEdmondsC_sum (by simp) (by simp), gallaiEdmondsD_pathGraph_of_odd (by decide),
    gallaiEdmondsA_pathGraph_of_odd (by decide), gallaiEdmondsC_pathGraph_of_odd (by decide),
    hD, hA, hC]
  refine ⟨?_, ?_, ?_⟩ <;> ext (i | i) <;> fin_cases i <;> simp

/-- In two disjoint triangles every vertex is missed by some maximum matching, but the graph has
six vertices, so it is not factor-critical: connectedness is needed in Gallai's lemma. -/
example : (cycleGraph 3 ⊕g cycleGraph 3).gallaiEdmondsD = univ ∧
    ¬(cycleGraph 3 ⊕g cycleGraph 3).IsFactorCriticalOn univ := by
  refine ⟨?_, fun h ↦ absurd (h.odd_ncard (toFinite _)) ?_⟩
  · rw [gallaiEdmondsD_sum (by simp) (by simp), gallaiEdmondsD_cycleGraph_of_odd (by decide)]
    simp
  · rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    decide

/-! ### Degenerate cases -/

/-- In an edgeless graph `D` is everything, and `A` and `C` are empty. -/
example {V : Type*} : (⊥ : SimpleGraph V).gallaiEdmondsD = univ ∧
    (⊥ : SimpleGraph V).gallaiEdmondsA = ∅ ∧ (⊥ : SimpleGraph V).gallaiEdmondsC = ∅ :=
  ⟨gallaiEdmondsD_bot, gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_univ gallaiEdmondsD_bot,
    gallaiEdmondsC_eq_empty_of_gallaiEdmondsD_eq_univ gallaiEdmondsD_bot⟩

/-- On the empty vertex type all three sets are empty. -/
example {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.gallaiEdmondsD = ∅ ∧ G.gallaiEdmondsA = ∅ ∧ G.gallaiEdmondsC = ∅ :=
  ⟨eq_empty_of_isEmpty _, eq_empty_of_isEmpty _, eq_empty_of_isEmpty _⟩

end TauCeti.Examples.GallaiEdmonds
