/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.FactorCritical
public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic
public import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers

import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Embedding
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.FactorCritical
import TauCeti.Combinatorics.SimpleGraph.Matching.VertexTransitive

/-!
# The Gallai–Edmonds decomposition of standard graphs

This file computes the Gallai–Edmonds sets `D(G)` (the vertices missed by some maximum matching),
`A(G)` (the other vertices with a neighbour in `D(G)`) and `C(G)` (the rest) for the standard
families of graphs. They fall into three cases.

* **Only `C`.** `C(G)` is the whole vertex set when `G` is finite and has a perfect matching: the
  paths and cycles of even order, complete graphs of even order and `K_(a,a)`.
* **Only `D`.** `D(G)` is the whole vertex set for a factor-critical graph: the cycles and complete
  graphs of odd order.
* **`D` and `A`.** When a vertex cover `c` has only `ν(G)` vertices and every other vertex is missed
  by some maximum matching, `A(G) = c` and `D(G)` is the complement of `c`, which is an independent
  set. This covers the paths of odd order, the stars with at least two leaves and `K_(a,b)` with
  `a < b`.

## Main results

* **Paths.** The path `P_n` has a perfect matching if and only if `n` is even
  (`SimpleGraph.exists_isPerfectMatching_pathGraph_iff`). For odd `n`, with vertices numbered from
  `0`, `D` is the set of even vertices and `A` the set of odd vertices
  (`SimpleGraph.gallaiEdmondsD_pathGraph_of_odd`, `SimpleGraph.gallaiEdmondsA_pathGraph_of_odd`).
* **Cycles.** The cycle `C_n` has a perfect matching if and only if `n` is even
  (`SimpleGraph.exists_isPerfectMatching_cycleGraph_iff`) and is factor-critical if and only if `n`
  is odd (`SimpleGraph.isFactorCriticalOn_univ_cycleGraph_iff`).
* **Complete graphs.** `D(K_n)` is everything for odd `n` and `C(K_n)` is everything for even `n`
  (`SimpleGraph.gallaiEdmondsD_top_of_odd`, `SimpleGraph.gallaiEdmondsC_top_of_even`).
* **Stars.** In a star with at least two leaves, `D` is the set of leaves and `A` consists of the
  centre (`SimpleGraph.gallaiEdmondsD_starGraph`, `SimpleGraph.gallaiEdmondsA_starGraph`).
* **Complete bipartite graphs.** In `K_(a,b)` with `a < b`, `D` is the larger side and `A` the
  smaller one (`SimpleGraph.gallaiEdmondsD_completeBipartiteGraph`,
  `SimpleGraph.gallaiEdmondsA_completeBipartiteGraph`); if `a` and `b` are finite, there is a
  perfect matching if and only if `a = b`
  (`SimpleGraph.exists_isPerfectMatching_completeBipartiteGraph_iff`).

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 9
  (1964), 401–413.
* R. Diestel, *Graph Theory*, sixth edition, 2025, Chapter 2, p. 45 (factor-critical graphs).
-/

public section

open Set Function

namespace SimpleGraph

/-! ### Paths -/

/-- The path on `n` vertices has a perfect matching if and only if `n` is even. -/
theorem exists_isPerfectMatching_pathGraph_iff {n : ℕ} :
    (∃ M : (pathGraph n).Subgraph, M.IsPerfectMatching) ↔ Even n := by
  rw [← two_mul_matchingNum_eq_card_iff, matchingNum_pathGraph, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, Nat.even_iff]
  norm_cast
  omega

/-- Every maximum matching of a path of even order is perfect. -/
@[simp]
theorem gallaiEdmondsC_pathGraph_of_even {n : ℕ} (hn : Even n) :
    (pathGraph n).gallaiEdmondsC = univ :=
  gallaiEdmondsC_eq_univ_iff.mpr <| gallaiEdmondsD_eq_empty_iff.mpr <|
    exists_isPerfectMatching_pathGraph_iff.mpr hn

section OddPath

variable {n : ℕ}

/-- Of two consecutive vertices of a path, one is odd. -/
private lemma isVertexCover_pathGraph_setOf_odd :
    (pathGraph n).IsVertexCover {i | Odd (i : ℕ)} := fun u v huv ↦ by
  rw [pathGraph_adj] at huv
  simp only [mem_ofPred_eq, Nat.odd_iff]
  omega

/-- A path of odd order `n` has `⌊n / 2⌋` odd vertices, as many as its matching number. -/
private lemma encard_setOf_odd_le_matchingNum_pathGraph (hn : Odd n) :
    {i : Fin n | Odd (i : ℕ)}.encard ≤ (pathGraph n).matchingNum := by
  rw [Nat.odd_iff] at hn
  have hsub : {i : Fin n | Odd (i : ℕ)} ⊆ range fun i : Fin (n / 2) ↦ ⟨2 * i + 1, by omega⟩ := by
    intro i hi
    rw [mem_ofPred_eq, Nat.odd_iff] at hi
    exact ⟨⟨i / 2, by omega⟩, Fin.ext (by simp only; omega)⟩
  refine (encard_le_encard hsub).trans ?_
  rw [Injective.encard_range fun i j h ↦ by simpa [Fin.ext_iff] using h]
  simp

/-- In a path of odd order `n`, every even vertex `v` is missed by the maximum matching with the
edges `{2i, 2i + 1}` before `v` and `{2i + 1, 2i + 2}` after `v`. -/
private lemma compl_setOf_odd_subset_gallaiEdmondsD_pathGraph (hn : Odd n) :
    {i : Fin n | Odd (i : ℕ)}ᶜ ⊆ (pathGraph n).gallaiEdmondsD := by
  rw [Nat.odd_iff] at hn
  intro v hv
  rw [mem_compl_iff, mem_ofPred_eq, Nat.odd_iff] at hv
  refine mem_gallaiEdmondsD_of_injective (ι := Fin (n / 2))
    (x := fun i ↦ ⟨if 2 * (i : ℕ) < v then 2 * i else 2 * i + 1, by split_ifs <;> omega⟩)
    (y := fun i ↦ ⟨if 2 * (i : ℕ) < v then 2 * i + 1 else 2 * i + 2, by split_ifs <;> omega⟩)
    ?_ (fun i ↦ ?_) (by simp) (fun i ↦ ?_) fun i ↦ ?_
  · rintro (i | i) (j | j) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h ⊢ <;>
      split_ifs at h <;> omega
  · rw [pathGraph_adj]
    dsimp only
    split_ifs <;> omega
  · rw [Ne, Fin.ext_iff]
    dsimp only
    split_ifs <;> omega
  · rw [Ne, Fin.ext_iff]
    dsimp only
    split_ifs <;> omega

/-- In a path of odd order with vertices `0, 1, …, n - 1`, the vertices missed by some maximum
matching are the even ones. -/
@[simp]
theorem gallaiEdmondsD_pathGraph_of_odd (hn : Odd n) :
    (pathGraph n).gallaiEdmondsD = {i : Fin n | Even (i : ℕ)} := by
  rw [isVertexCover_pathGraph_setOf_odd.gallaiEdmondsD_eq_compl (toFinite _)
    (encard_setOf_odd_le_matchingNum_pathGraph hn)
    (compl_setOf_odd_subset_gallaiEdmondsD_pathGraph hn)]
  ext i
  simp

/-- In a path of odd order with vertices `0, 1, …, n - 1`, the set `A` consists of the odd
vertices. -/
@[simp]
theorem gallaiEdmondsA_pathGraph_of_odd (hn : Odd n) :
    (pathGraph n).gallaiEdmondsA = {i : Fin n | Odd (i : ℕ)} :=
  isVertexCover_pathGraph_setOf_odd.gallaiEdmondsA_eq (toFinite _)
    (encard_setOf_odd_le_matchingNum_pathGraph hn)
    (compl_setOf_odd_subset_gallaiEdmondsD_pathGraph hn)

/-- In a path of odd order the set `C` is empty. -/
@[simp]
theorem gallaiEdmondsC_pathGraph_of_odd (hn : Odd n) : (pathGraph n).gallaiEdmondsC = ∅ :=
  isVertexCover_pathGraph_setOf_odd.gallaiEdmondsC_eq_empty
    (encard_setOf_odd_le_matchingNum_pathGraph hn)
    (compl_setOf_odd_subset_gallaiEdmondsD_pathGraph hn)

end OddPath

/-! ### Cycles -/

/-- The cycle on `n` vertices has a perfect matching if and only if `n` is even. -/
theorem exists_isPerfectMatching_cycleGraph_iff {n : ℕ} :
    (∃ M : (cycleGraph n).Subgraph, M.IsPerfectMatching) ↔ Even n := by
  rw [← two_mul_matchingNum_eq_card_iff, matchingNum_cycleGraph, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, Nat.even_iff]
  norm_cast
  omega

/-- Every maximum matching of a cycle of even order is perfect. -/
@[simp]
theorem gallaiEdmondsC_cycleGraph_of_even {n : ℕ} (hn : Even n) :
    (cycleGraph n).gallaiEdmondsC = univ :=
  gallaiEdmondsC_eq_univ_iff.mpr <| gallaiEdmondsD_eq_empty_iff.mpr <|
    exists_isPerfectMatching_cycleGraph_iff.mpr hn

/-- Every vertex of a cycle of odd order is missed by some maximum matching. -/
@[simp]
theorem gallaiEdmondsD_cycleGraph_of_odd {n : ℕ} (hn : Odd n) :
    (cycleGraph n).gallaiEdmondsD = univ :=
  (TauCeti.isVertexTransitive_cycleGraph n).gallaiEdmondsD_eq_univ_of_odd (by simpa using hn)

/-- The cycle on `n` vertices is factor-critical if and only if `n` is odd. -/
@[simp]
theorem isFactorCriticalOn_univ_cycleGraph_iff {n : ℕ} :
    (cycleGraph n).IsFactorCriticalOn univ ↔ Odd n := by
  refine ⟨fun h ↦ by simpa [ncard_univ] using h.odd_ncard (toFinite _), fun hn ↦ ?_⟩
  have : NeZero n := ⟨hn.pos.ne'⟩
  exact connected_cycleGraph.isFactorCriticalOn_univ_iff_gallaiEdmondsD_eq_univ.mpr
    (gallaiEdmondsD_cycleGraph_of_odd hn)

/-! ### Complete graphs -/

section Complete

variable {V : Type*}

/-- Every vertex of a complete graph of odd order is missed by some maximum matching. -/
@[simp]
theorem gallaiEdmondsD_top_of_odd (hV : Odd (Nat.card V)) :
    (⊤ : SimpleGraph V).gallaiEdmondsD = univ := by
  have : Finite V := Nat.finite_of_card_ne_zero hV.pos.ne'
  refine IsFactorCriticalOn.gallaiEdmondsD_eq_univ ?_
  rwa [IsClique.isFactorCriticalOn_iff (by simp) (toFinite _), ncard_univ]

/-- Every maximum matching of a finite complete graph of even order is perfect. -/
@[simp]
theorem gallaiEdmondsC_top_of_even [Finite V] (hV : Even (Nat.card V)) :
    (⊤ : SimpleGraph V).gallaiEdmondsC = univ := by
  rw [gallaiEdmondsC_eq_univ_iff, gallaiEdmondsD_eq_empty_iff]
  rw [← ncard_univ, IsClique.even_iff_exists_isMatching (G := ⊤) (by simp) (toFinite _)] at hV
  obtain ⟨M, hMv, hM⟩ := hV
  exact ⟨M, hM, Subgraph.isSpanning_iff.mpr hMv⟩

end Complete

/-! ### Stars -/

section Star

variable {V : Type*} (r : V)

/-- The centre of a star covers every edge. -/
private lemma isVertexCover_starGraph : (starGraph r).IsVertexCover {r} :=
  (IsBipartiteWith.starGraph r).isVertexCover_left

/-- A star on at least three vertices has matching number at least the size of `{r}`. -/
private lemma encard_singleton_le_matchingNum_starGraph (hV : 3 ≤ ENat.card V) :
    ({r} : Set V).encard ≤ (starGraph r).matchingNum := by
  have : Nontrivial V :=
    (ENat.one_lt_card_iff_nontrivial V).mp (lt_of_lt_of_le (by norm_num) hV)
  simp

/-- In a star with at least two leaves, each leaf is missed by the edge from the centre to another
leaf. -/
private lemma compl_singleton_subset_gallaiEdmondsD_starGraph (hV : 3 ≤ ENat.card V) :
    {r}ᶜ ⊆ (starGraph r).gallaiEdmondsD := by
  intro v hv
  obtain ⟨w, hwr, hwv⟩ := ENat.exists_ne_ne_of_three_le hV r v
  have : Nontrivial V := ⟨w, r, hwr⟩
  refine mem_gallaiEdmondsD_of_injective (ι := Unit) (x := fun _ ↦ r) (y := fun _ ↦ w) ?_
    (fun _ ↦ starGraph_center_adj hwr.symm) (by simp) (fun _ ↦ (ne_of_mem_of_not_mem rfl hv))
    fun _ ↦ hwv
  rintro (_ | _) (_ | _) h <;> simp_all

/-- In a star with at least two leaves, the vertices missed by some maximum matching are the
leaves. -/
@[simp]
theorem gallaiEdmondsD_starGraph (hV : 3 ≤ ENat.card V) :
    (starGraph r).gallaiEdmondsD = {r}ᶜ :=
  (isVertexCover_starGraph r).gallaiEdmondsD_eq_compl (toFinite _)
    (encard_singleton_le_matchingNum_starGraph r hV)
    (compl_singleton_subset_gallaiEdmondsD_starGraph r hV)

/-- In a star with at least two leaves, the set `A` consists of the centre. -/
@[simp]
theorem gallaiEdmondsA_starGraph (hV : 3 ≤ ENat.card V) :
    (starGraph r).gallaiEdmondsA = {r} :=
  (isVertexCover_starGraph r).gallaiEdmondsA_eq (toFinite _)
    (encard_singleton_le_matchingNum_starGraph r hV)
    (compl_singleton_subset_gallaiEdmondsD_starGraph r hV)

/-- In a star with at least two leaves, the set `C` is empty. -/
@[simp]
theorem gallaiEdmondsC_starGraph (hV : 3 ≤ ENat.card V) :
    (starGraph r).gallaiEdmondsC = ∅ :=
  (isVertexCover_starGraph r).gallaiEdmondsC_eq_empty
    (encard_singleton_le_matchingNum_starGraph r hV)
    (compl_singleton_subset_gallaiEdmondsD_starGraph r hV)

end Star

/-! ### Complete bipartite graphs -/

section CompleteBipartite

variable {V W : Type*}

/-- For finite `a` and `b`, the graph `K_(a,b)` has a perfect matching if and only if `a = b`. -/
theorem exists_isPerfectMatching_completeBipartiteGraph_iff [Finite V] [Finite W] :
    (∃ M : (completeBipartiteGraph V W).Subgraph, M.IsPerfectMatching) ↔
      Nat.card V = Nat.card W := by
  rw [← two_mul_matchingNum_eq_card_iff, matchingNum_completeBipartiteGraph, ENat.card_sum,
    ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, ← Nat.mono_cast.map_min]
  norm_cast
  omega

/-- For finite `a = b`, every maximum matching of `K_(a,b)` is perfect. -/
@[simp]
theorem gallaiEdmondsC_completeBipartiteGraph_of_card_eq [Finite V] [Finite W]
    (h : Nat.card V = Nat.card W) : (completeBipartiteGraph V W).gallaiEdmondsC = univ :=
  gallaiEdmondsC_eq_univ_iff.mpr <| gallaiEdmondsD_eq_empty_iff.mpr <|
    exists_isPerfectMatching_completeBipartiteGraph_iff.mpr h

/-- Either side of a complete bipartite graph covers every edge. -/
private lemma isVertexCover_completeBipartiteGraph :
    (completeBipartiteGraph V W).IsVertexCover (range Sum.inl) :=
  (IsBipartiteWith.completeBipartiteGraph V W).isVertexCover_left

/-- The smaller side of a complete bipartite graph has as many vertices as the matching number. -/
private lemma encard_range_inl_le_matchingNum (h : ENat.card V < ENat.card W) :
    (range (Sum.inl : V → V ⊕ W)).encard ≤ (completeBipartiteGraph V W).matchingNum := by
  rw [Sum.inl_injective.encard_range, matchingNum_completeBipartiteGraph, min_eq_left h.le]

/-- Each vertex `w` of the larger side of a complete bipartite graph is missed by a matching of the
smaller side into the larger side without `w`. -/
private lemma compl_range_inl_subset_gallaiEdmondsD (h : ENat.card V < ENat.card W) :
    (range Sum.inl)ᶜ ⊆ (completeBipartiteGraph V W).gallaiEdmondsD := by
  have : Finite V := ENat.card_lt_top.mp (h.trans_le le_top)
  rintro (v | w) hw
  · exact (hw (mem_range_self v)).elim
  obtain ⟨f, hf⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := ({w} : Set W)) (n := Nat.card V) (by
      rw [ncard_singleton, Nat.cast_one, add_comm, ← ENat.card_eq_coe_natCard]
      exact Order.add_one_le_of_lt h)
  refine mem_gallaiEdmondsD_of_injective (x := Sum.inl ∘ (Finite.equivFin V).symm)
    (y := Sum.inr ∘ f) ((Sum.inl_injective.comp (Equiv.injective _)).sumElim
      (Sum.inr_injective.comp f.injective) fun _ _ ↦ Sum.inl_ne_inr) (fun i ↦ by simp) ?_
    (fun _ ↦ Sum.inl_ne_inr) fun i hi ↦ ?_
  · rw [matchingNum_completeBipartiteGraph, min_eq_left h.le, ENat.card_eq_coe_natCard]
    simp
  · exact disjoint_singleton_left.mp hf ⟨i, Sum.inr_injective hi⟩

/-- In `K_(a,b)` with `a < b`, the vertices missed by some maximum matching are those of the larger
side. -/
@[simp]
theorem gallaiEdmondsD_completeBipartiteGraph (h : ENat.card V < ENat.card W) :
    (completeBipartiteGraph V W).gallaiEdmondsD = range Sum.inr := by
  have : Finite V := ENat.card_lt_top.mp (h.trans_le le_top)
  rw [isVertexCover_completeBipartiteGraph.gallaiEdmondsD_eq_compl (finite_range _)
    (encard_range_inl_le_matchingNum h) (compl_range_inl_subset_gallaiEdmondsD h), compl_range_inl]

/-- In `K_(a,b)` with `a < b`, the set `A` is the smaller side. -/
@[simp]
theorem gallaiEdmondsA_completeBipartiteGraph (h : ENat.card V < ENat.card W) :
    (completeBipartiteGraph V W).gallaiEdmondsA = range Sum.inl := by
  have : Finite V := ENat.card_lt_top.mp (h.trans_le le_top)
  exact isVertexCover_completeBipartiteGraph.gallaiEdmondsA_eq (finite_range _)
    (encard_range_inl_le_matchingNum h) (compl_range_inl_subset_gallaiEdmondsD h)

/-- In `K_(a,b)` with `a < b`, the set `C` is empty. -/
@[simp]
theorem gallaiEdmondsC_completeBipartiteGraph (h : ENat.card V < ENat.card W) :
    (completeBipartiteGraph V W).gallaiEdmondsC = ∅ :=
  isVertexCover_completeBipartiteGraph.gallaiEdmondsC_eq_empty
    (encard_range_inl_le_matchingNum h) (compl_range_inl_subset_gallaiEdmondsD h)

end CompleteBipartite

end SimpleGraph
