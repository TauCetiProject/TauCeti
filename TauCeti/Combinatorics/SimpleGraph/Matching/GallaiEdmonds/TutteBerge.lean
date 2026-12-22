/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic
public import TauCeti.Combinatorics.SimpleGraph.Matching.TutteBerge

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.FactorCritical

/-!
# The Gallai–Edmonds set `A` attains the Tutte–Berge formula

For a finite graph `G` on `n` vertices, the Tutte–Berge formula bounds the matching number by
`2 ν(G) + o(G − U) ≤ n + |U|` for every set `U` of vertices, where `o(G − U)` is the number of odd
components left when `U` is deleted, and some `U` attains equality. The Gallai–Edmonds
decomposition names such a set: `U = A(G)`, the vertices outside `D(G)` with a neighbour in `D(G)`
(`SimpleGraph.two_mul_matchingNum_add_numOddComponents_gallaiEdmondsA`). This is the
Tutte–Berge part of the Gallai–Edmonds structure theorem; the factor-critical components of `D(G)`
and the matching on `C(G)` are in the sibling files `GallaiEdmonds/FactorCritical.lean` and
`GallaiEdmonds/PerfectMatching.lean`.

The proof is by induction on `|A(G)|`, deleting the edges at one vertex `a ∈ A(G)` at a time.

* By the stability lemma, deleting the edges at `a` lowers `ν` by one and removes `a` from `A`,
  while the isolated vertex `a` becomes a new odd component
  (`SimpleGraph.numOddComponents_deleteIncidenceSet_sdiff_singleton`). Both sides of the equality
  drop by one.
* When `A(G)` is empty, no edge leaves `D(G)`, so each component meeting `D(G)` lies in `D(G)`. By
  Gallai's lemma such a component is factor-critical, hence odd, and a maximum matching misses at
  most one of its vertices. So a maximum matching misses at most `o(G)` vertices, which is the
  missing inequality `n ≤ 2 ν(G) + o(G)`.

## Main results

* `SimpleGraph.two_mul_matchingNum_add_numOddComponents_gallaiEdmondsA`: on a finite vertex type,
  `2 ν(G) + o(G − A(G)) = n + |A(G)|`.

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 9
  (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. 17 (1965), 449–467.
* M. X. Goemans, *Advanced Combinatorial Optimization*, MIT course 18.438, Lecture 3 (2009),
  Theorem 2, p. 3-2, for the statement.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w : V}

/-! ### Graphs with `A(G)` empty -/

section EmptyA

/-- If `A(G)` is empty, every neighbour of a vertex of `D(G)` lies in `D(G)`. -/
private lemma mem_gallaiEdmondsD_of_adj (hA : G.gallaiEdmondsA = ∅) (hv : v ∈ G.gallaiEdmondsD)
    (hvw : G.Adj v w) : w ∈ G.gallaiEdmondsD := by
  by_contra hw
  have hwA : w ∈ G.gallaiEdmondsA := mem_gallaiEdmondsA_iff.mpr ⟨hw, v, hv, hvw.symm⟩
  simp [hA] at hwA

/-- If `A(G)` is empty, the component of a vertex of `D(G)` lies in `D(G)`. -/
private lemma supp_subset_gallaiEdmondsD (hA : G.gallaiEdmondsA = ∅)
    (hv : v ∈ G.gallaiEdmondsD) : (G.connectedComponentMk v).supp ⊆ G.gallaiEdmondsD := by
  intro x hx
  have h := (ConnectedComponent.exact hx).apply_eq_apply (f := (· ∈ G.gallaiEdmondsD))
    fun y z hyz ↦ propext ⟨fun hy ↦ mem_gallaiEdmondsD_of_adj hA hy hyz,
      fun hz ↦ mem_gallaiEdmondsD_of_adj hA hz hyz.symm⟩
  exact h ▸ hv

variable [Finite V]

/-- If `A(G)` is empty, the component of a vertex of `D(G)` is factor-critical. -/
private lemma isFactorCriticalOn_supp (hA : G.gallaiEdmondsA = ∅) (hv : v ∈ G.gallaiEdmondsD) :
    G.IsFactorCriticalOn (G.connectedComponentMk v).supp :=
  isFactorCriticalOn_of_subset_gallaiEdmondsD (supp_subset_gallaiEdmondsD hA hv)
    (G.connectedComponentMk v).maximal_connected_induce_supp.prop
    fun _ _ hx _ hxy ↦ (ConnectedComponent.mem_supp_congr_adj _ hxy).mp hx

/-- If `A(G)` is empty, a maximum matching misses at most one vertex of each component. -/
private lemma eq_of_notMem_verts (hA : G.gallaiEdmondsA = ∅) {M : G.Subgraph}
    (hM : M.IsMaximumMatching) (hu : u ∉ M.verts) (hw : w ∉ M.verts)
    (h : G.connectedComponentMk u = G.connectedComponentMk w) : u = w := by
  set c := G.connectedComponentMk u
  -- By Gallai's lemma, the factor-critical subgraph induced on the component is connected and
  -- each of its vertices is missed by one of its maximum matchings. The restriction of `M` to it
  -- is a maximum matching missing `u` and `w`.
  obtain ⟨hconn, hD⟩ := isFactorCriticalOn_univ_iff.mp <| isFactorCriticalOn_univ_induce_iff.mpr <|
    isFactorCriticalOn_supp hA (mem_gallaiEdmondsD_iff.mpr ⟨M, hM, hu⟩)
  have hMc := hM.comap (Embedding.induce (G := G) c.supp) (fun x y hxy ↦ by
    rw [Embedding.range_induce]
    exact (c.mem_supp_congr_adj (M.adj_sub hxy)).mp x.property) (toFinite _)
  have := Subgraph.IsMaximumMatching.eq_of_notMem_verts hconn hD hMc
    (a := ⟨u, rfl⟩) (b := ⟨w, h.symm⟩) (by simpa using hu) (by simpa using hw)
  exact congrArg Subtype.val this

/-- If `A(G)` is empty, `n ≤ 2 ν(G) + o(G)`: a maximum matching misses at most one vertex of each
component, and every component it misses a vertex of is odd. -/
private lemma card_le_two_mul_matchingNum_add_ncard_oddComponents
    (hA : G.gallaiEdmondsA = ∅) :
    ENat.card V ≤ 2 * G.matchingNum + G.oddComponents.ncard := by
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
  have hle : M.vertsᶜ.ncard ≤ G.oddComponents.ncard :=
    ncard_le_ncard_of_injOn G.connectedComponentMk
      (fun u hu ↦ (isFactorCriticalOn_supp hA (mem_gallaiEdmondsD_iff.mpr ⟨M, hM, hu⟩)).odd_ncard
        (toFinite _))
      (fun u hu w hw h ↦ eq_of_notMem_verts hA hM hu hw h)
  rw [← hM.encard_edgeSet_eq, ← hM.isMatching.encard_verts, ← (toFinite M.verts).cast_ncard_eq,
    ENat.card_eq_coe_natCard, ← ncard_add_ncard_compl M.verts]
  exact_mod_cast Nat.add_le_add_left hle _

end EmptyA

/-! ### The Tutte–Berge formula at `A(G)` -/

/-- **The Gallai–Edmonds set `A` attains the Tutte–Berge formula.** On a finite vertex type with
`n` vertices, `2 ν(G) + o(G − A(G)) = n + |A(G)|`, where `o(G − A(G))` is the number of odd
components left when `A(G)` is deleted. -/
theorem two_mul_matchingNum_add_numOddComponents_gallaiEdmondsA [Finite V]
    (G : SimpleGraph V) :
    2 * G.matchingNum + G.numOddComponents G.gallaiEdmondsA =
      ENat.card V + G.gallaiEdmondsA.encard := by
  refine G.gallaiEdmondsA_induction_on (P := fun H ↦ 2 * H.matchingNum +
    H.numOddComponents H.gallaiEdmondsA = ENat.card V + H.gallaiEdmondsA.encard) ?_ ?_
  · intro H hA
    rw [hA, numOddComponents_empty, encard_empty, add_zero]
    refine le_antisymm ?_ (card_le_two_mul_matchingNum_add_ncard_oddComponents hA)
    simpa using H.two_mul_matchingNum_add_numOddComponents_le ∅
  · -- Deleting the edges at `a ∈ A(H)` lowers both sides by one.
    intro H a ha ih
    rw [gallaiEdmondsA_deleteIncidenceSet ha,
      numOddComponents_deleteIncidenceSet_sdiff_singleton ha, Nat.cast_add, Nat.cast_one] at ih
    rw [← matchingNum_deleteIncidenceSet_add_one ha, ← encard_sdiff_singleton_add_one ha,
      ← add_assoc, ← ih]
    ring

end SimpleGraph
