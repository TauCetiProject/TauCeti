/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import TauCeti.Combinatorics.SimpleGraph.Matching.Berge

/-!
# The Gallai–Edmonds sets and deleting a vertex of `A(G)`

The Gallai–Edmonds structure theorem describes the maximum matchings of a finite graph `G` through
a partition of its vertices into three sets:

* `D(G)`, the vertices missed by some maximum matching;
* `A(G)`, the vertices outside `D(G)` with a neighbour in `D(G)`;
* `C(G)`, the remaining vertices.

Every maximum matching covers `A(G)` and `C(G)`, and no vertex of `C(G)` is adjacent to a vertex of
`D(G)`. This file defines the three sets, proves these facts, and proves the *stability lemma*
that the decomposition is built on: deleting a vertex `a ∈ A(G)` lowers the matching number by
exactly one and leaves the three sets unchanged apart from removing `a` from `A(G)`. Deleting the
vertices of `A(G)` one at a time thus separates `D(G)` from `C(G)` without changing them; this is
the route to showing that the components of the subgraph on `D(G)` are factor-critical and that
the subgraph on `C(G)` has a perfect matching.

The graph `G − a` is represented by Mathlib's `G.deleteIncidenceSet a`, which keeps the vertex `a`
but deletes its edges. The isolated vertex `a` is missed by every matching, so it lies in the set
`D` of `G.deleteIncidenceSet a`; apart from it, the sets are those of the graph with `a` deleted.

## Main definitions

* `SimpleGraph.gallaiEdmondsD G`, `SimpleGraph.gallaiEdmondsA G`, `SimpleGraph.gallaiEdmondsC G`:
  the sets `D(G)`, `A(G)` and `C(G)`.

## Main results

* `SimpleGraph.Subgraph.IsMaximumMatching.mem_verts_of_notMem_gallaiEdmondsD`: every maximum
  matching covers each vertex outside `D(G)`.
* `SimpleGraph.not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD`: no vertex of `C(G)` is
  adjacent to a vertex of `D(G)`.
* `SimpleGraph.gallaiEdmondsD_eq_empty_iff`: on a finite vertex type, `D(G)` is empty if and only if
  `G` has a perfect matching.
* `SimpleGraph.matchingNum_deleteIncidenceSet_add_one`,
  `SimpleGraph.gallaiEdmondsD_deleteIncidenceSet`, `SimpleGraph.gallaiEdmondsA_deleteIncidenceSet`
  and `SimpleGraph.gallaiEdmondsC_deleteIncidenceSet`: **the stability lemma**. On a finite vertex
  type, for `a ∈ A(G)`, `ν(G − a) + 1 = ν(G)`, and `G − a` has the sets `D(G) ∪ {a}`,
  `A(G) \ {a}` and `C(G)`.

## Implementation notes

The inclusion `D(G − a) ⊆ D(G) ∪ {a}` is the heart of the stability lemma. Let `N` be a matching
with `ν(G) − 1` edges that misses `a` and a vertex `u ≠ a`; we find a maximum matching of `G` that
misses `u`. Choose a neighbour `d ∈ D(G)` of `a` and a maximum matching `M` missing `d`; we may
assume that `M` covers `u`. Following the edges of the symmetric difference of `M` and `N` from `u`
(`SimpleGraph.Subgraph.IsMatching.exists_isAugmentingPath_or_exists_isMatching`) either exchanges
`u` in `M` for a vertex `M` misses, or gives an augmenting path for `N` from a vertex `z` to `u`
whose exchange in `M` removes `z` and `u`. In the second case `z = a`, since otherwise exchanging
the path in `N` would give a maximum matching missing `a`, and adding the edge `ad` to the
exchanged `M` gives a maximum matching missing `u`.

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 9
  (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. 17 (1965), 449–467.
* M. X. Goemans, *Advanced Combinatorial Optimization*, MIT course 18.438, Lecture 3 (2009),
  Theorem 2, p. 3-2.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a v w : V}

/-! ### The sets `D(G)`, `A(G)` and `C(G)` -/

/-- The set `D(G)` of the Gallai–Edmonds decomposition: the vertices missed by some maximum
matching of `G`. -/
def gallaiEdmondsD (G : SimpleGraph V) : Set V :=
  {v | ∃ M : G.Subgraph, M.IsMaximumMatching ∧ v ∉ M.verts}

/-- The set `A(G)` of the Gallai–Edmonds decomposition: the vertices outside `D(G)` with a
neighbour in `D(G)`. -/
def gallaiEdmondsA (G : SimpleGraph V) : Set V :=
  {v | v ∉ G.gallaiEdmondsD ∧ ∃ w ∈ G.gallaiEdmondsD, G.Adj v w}

/-- The set `C(G)` of the Gallai–Edmonds decomposition: the vertices in neither `D(G)` nor
`A(G)`. -/
def gallaiEdmondsC (G : SimpleGraph V) : Set V :=
  {v | v ∉ G.gallaiEdmondsD ∧ v ∉ G.gallaiEdmondsA}

theorem mem_gallaiEdmondsD_iff :
    v ∈ G.gallaiEdmondsD ↔ ∃ M : G.Subgraph, M.IsMaximumMatching ∧ v ∉ M.verts :=
  Iff.rfl

/-- A vertex lies outside `D(G)` exactly when every maximum matching covers it. -/
theorem notMem_gallaiEdmondsD_iff :
    v ∉ G.gallaiEdmondsD ↔ ∀ M : G.Subgraph, M.IsMaximumMatching → v ∈ M.verts := by
  simp [mem_gallaiEdmondsD_iff]

@[simp]
theorem mem_gallaiEdmondsA_iff :
    v ∈ G.gallaiEdmondsA ↔ v ∉ G.gallaiEdmondsD ∧ ∃ w ∈ G.gallaiEdmondsD, G.Adj v w :=
  Iff.rfl

@[simp]
theorem mem_gallaiEdmondsC_iff :
    v ∈ G.gallaiEdmondsC ↔ v ∉ G.gallaiEdmondsD ∧ v ∉ G.gallaiEdmondsA :=
  Iff.rfl

/-- Every maximum matching covers each vertex outside `D(G)`. -/
theorem Subgraph.IsMaximumMatching.mem_verts_of_notMem_gallaiEdmondsD {M : G.Subgraph}
    (hM : M.IsMaximumMatching) (hv : v ∉ G.gallaiEdmondsD) : v ∈ M.verts :=
  notMem_gallaiEdmondsD_iff.mp hv M hM

theorem disjoint_gallaiEdmondsD_gallaiEdmondsA : Disjoint G.gallaiEdmondsD G.gallaiEdmondsA :=
  Set.disjoint_left.mpr fun _ hD hA ↦ (mem_gallaiEdmondsA_iff.mp hA).1 hD

theorem disjoint_gallaiEdmondsD_gallaiEdmondsC : Disjoint G.gallaiEdmondsD G.gallaiEdmondsC :=
  Set.disjoint_left.mpr fun _ hD hC ↦ (mem_gallaiEdmondsC_iff.mp hC).1 hD

theorem disjoint_gallaiEdmondsA_gallaiEdmondsC : Disjoint G.gallaiEdmondsA G.gallaiEdmondsC :=
  Set.disjoint_left.mpr fun _ hA hC ↦ (mem_gallaiEdmondsC_iff.mp hC).2 hA

/-- `C(G)` is the complement of `D(G) ∪ A(G)`. -/
theorem gallaiEdmondsC_eq_compl : G.gallaiEdmondsC = (G.gallaiEdmondsD ∪ G.gallaiEdmondsA)ᶜ := by
  ext v
  simp only [mem_gallaiEdmondsC_iff, mem_compl_iff, mem_union, not_or]

/-- The sets `D(G)`, `A(G)` and `C(G)` cover every vertex. -/
theorem gallaiEdmondsD_union_gallaiEdmondsA_union_gallaiEdmondsC :
    G.gallaiEdmondsD ∪ G.gallaiEdmondsA ∪ G.gallaiEdmondsC = univ := by
  rw [gallaiEdmondsC_eq_compl, union_compl_self]

/-- No vertex of `C(G)` is adjacent to a vertex of `D(G)`. -/
theorem not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD (hv : v ∈ G.gallaiEdmondsC)
    (hw : w ∈ G.gallaiEdmondsD) : ¬G.Adj v w :=
  fun hvw ↦ hv.2 ⟨hv.1, w, hw, hvw⟩

/-- In the edgeless graph every vertex lies in `D`: its only maximum matching is empty. -/
@[simp]
theorem gallaiEdmondsD_bot : (⊥ : SimpleGraph V).gallaiEdmondsD = univ :=
  eq_univ_of_forall fun _ ↦ ⟨⊥, Subgraph.isMaximumMatching_of_bot_iff.mpr rfl, by simp⟩

/-- On a finite vertex type, `D(G)` is empty if and only if `G` has a perfect matching. -/
theorem gallaiEdmondsD_eq_empty_iff [Finite V] :
    G.gallaiEdmondsD = ∅ ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  refine ⟨fun h ↦ ?_, fun ⟨M, hM⟩ ↦ eq_empty_of_forall_notMem fun v ⟨N, hN, hvN⟩ ↦ hvN ?_⟩
  · obtain ⟨M, hM⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
    refine ⟨M, hM.isMatching, fun v ↦ hM.mem_verts_of_notMem_gallaiEdmondsD (by simp [h])⟩
  · -- A maximum matching has as many vertices as the perfect matching `M`, so all of them.
    have h := hN.ncard_verts_eq hM.isMaximumMatching
    rw [hM.2.verts_eq_univ] at h
    rw [eq_of_subset_of_ncard_le (subset_univ _) h.ge]
    exact mem_univ v

/-! ### The stability lemma -/

section Stability

variable {M N : G.Subgraph}

/-- The isolated vertex `a` of `G.deleteIncidenceSet a` is missed by every matching. -/
private lemma notMem_verts_of_isMatching_deleteIncidenceSet {N : (G.deleteIncidenceSet a).Subgraph}
    (hN : N.IsMatching) : a ∉ N.verts := fun ha ↦ by
  obtain ⟨w, hw, -⟩ := hN ha
  exact (deleteIncidenceSet_adj.mp (N.adj_sub hw)).2.1 rfl

/-- A matching of `G.deleteIncidenceSet a` is a matching of `G` with the same vertices and as many
edges. -/
private lemma exists_isMatching_of_isMatching_deleteIncidenceSet
    {N : (G.deleteIncidenceSet a).Subgraph} (hN : N.IsMatching) :
    ∃ N' : G.Subgraph, N'.IsMatching ∧ N'.verts = N.verts ∧
      N'.edgeSet.encard = N.edgeSet.encard := by
  refine ⟨_, (isMatching_subgraphEquivOfLE_iff (G.deleteIncidenceSet_le a)).mpr hN, ?_, ?_⟩ <;>
    simp

/-- A matching of `G` missing `a` is a matching of `G.deleteIncidenceSet a` with the same vertices
and as many edges. -/
private lemma exists_isMatching_deleteIncidenceSet (hN : N.IsMatching) (ha : a ∉ N.verts) :
    ∃ N' : (G.deleteIncidenceSet a).Subgraph, N'.IsMatching ∧ N'.verts = N.verts ∧
      N'.edgeSet.encard = N.edgeSet.encard := by
  have hsub : N.edgeSet ⊆ (G.deleteIncidenceSet a).edgeSet := by
    rintro ⟨x, y⟩ hxy
    rw [Subgraph.mem_edgeSet] at hxy
    exact deleteIncidenceSet_adj.mpr ⟨N.adj_sub hxy, fun h ↦ ha (h ▸ hxy.fst_mem),
      fun h ↦ ha (h ▸ hxy.snd_mem)⟩
  obtain ⟨N', rfl⟩ : ∃ N', (subgraphEquivOfLE (G.deleteIncidenceSet_le a) N').val = N :=
    ⟨_, congrArg Subtype.val (Equiv.apply_symm_apply _ ⟨N, hsub⟩)⟩
  exact ⟨N', (isMatching_subgraphEquivOfLE_iff _).mp hN, by simp, by simp⟩

/-- On a finite vertex type, a matching `N` has one edge fewer than the matching number exactly when
it has two vertices fewer than a maximum matching `M`. -/
private lemma encard_edgeSet_add_one_eq_matchingNum_iff [Finite V] (hN : N.IsMatching)
    (hM : M.IsMaximumMatching) :
    N.edgeSet.encard + 1 = G.matchingNum ↔ N.verts.ncard + 2 = M.verts.ncard := by
  rw [← hM.encard_edgeSet_eq, ← (toFinite N.edgeSet).cast_ncard_eq,
    ← (toFinite M.edgeSet).cast_ncard_eq, hN.ncard_verts, hM.isMatching.ncard_verts]
  norm_cast
  omega

variable [Finite V]

/-- For `a ∈ A(G)`, deleting the edge at `a` from a maximum matching `M` gives a matching that
misses `a`, lies inside `M` and has one edge fewer than the matching number. -/
private lemma exists_isMatching_of_mem_gallaiEdmondsA (ha : a ∈ G.gallaiEdmondsA)
    (hM : M.IsMaximumMatching) :
    ∃ N : G.Subgraph, N.IsMatching ∧ a ∉ N.verts ∧ N.verts ⊆ M.verts ∧
      N.edgeSet.encard + 1 = G.matchingNum := by
  have haM := hM.mem_verts_of_notMem_gallaiEdmondsD ha.1
  obtain ⟨b, hab, -⟩ := hM.isMatching haM
  have hN := hM.isMatching.deleteVerts_of_adj hab
  refine ⟨_, hN, fun h ↦ h.2 (by simp), fun _ h ↦ h.1,
    (encard_edgeSet_add_one_eq_matchingNum_iff hN hM).mpr ?_⟩
  rw [Subgraph.deleteVerts_verts, ncard_sdiff (insert_subset haM (singleton_subset_iff.mpr
    hab.snd_mem)), ncard_pair hab.ne]
  have := ncard_le_ncard (insert_subset haM (singleton_subset_iff.mpr hab.snd_mem))
  rw [ncard_pair hab.ne] at this
  omega

/-- Let `M` be a maximum matching that covers `a` and `u ≠ a` and misses a neighbour `d` of `a`. If
some matching has the vertices of `M` other than `a` and `u`, then adding the edge `ad` to it gives
a maximum matching missing `u`. -/
private lemma mem_gallaiEdmondsD_of_isMatching_verts_eq {M' : G.Subgraph} (hM : M.IsMaximumMatching)
    {d u : V} (had : G.Adj a d) (hdM : d ∉ M.verts) (haM : a ∈ M.verts) (huM : u ∈ M.verts)
    (hau : a ≠ u) (hM' : M'.IsMatching) (hM'v : M'.verts = M.verts \ {a, u}) :
    u ∈ G.gallaiEdmondsD := by
  have hdu : d ≠ u := fun h ↦ hdM (h ▸ huM)
  have hsub : ({a, u} : Set V) ⊆ M.verts := insert_subset haM (singleton_subset_iff.mpr huM)
  have hdisj : Disjoint M'.verts {a, d} := by
    rw [hM'v, disjoint_iff_forall_ne]
    rintro x ⟨hxM, hxau⟩ y (rfl | rfl) rfl
    · exact hxau (mem_insert _ _)
    · exact hdM hxM
  refine ⟨M' ⊔ G.subgraphOfAdj had, ?_, by simp [hM'v, hau.symm, hdu.symm]⟩
  refine (hM'.sup_subgraphOfAdj had fun x hx hx' ↦ Set.disjoint_left.mp hdisj hx
    hx').isMaximumMatching_of_ncard_verts_le hM (toFinite _) ?_
  rw [Subgraph.verts_sup, subgraphOfAdj_verts, ncard_union_eq hdisj, hM'v, ncard_sdiff hsub,
    ncard_pair hau, ncard_pair had.ne]
  have := ncard_le_ncard hsub
  rw [ncard_pair hau] at this
  omega

/-- For `a ∈ A(G)`, a matching with one edge fewer than the matching number that misses `a` misses
no vertex other than `a` outside `D(G)`. -/
private lemma mem_gallaiEdmondsD_of_isMatching (ha : a ∈ G.gallaiEdmondsA) (hN : N.IsMatching)
    (haN : a ∉ N.verts) (hcard : N.edgeSet.encard + 1 = G.matchingNum) {u : V}
    (huN : u ∉ N.verts) (hua : u ≠ a) : u ∈ G.gallaiEdmondsD := by
  obtain ⟨haD, d, ⟨M, hM, hdM⟩, had⟩ := ha
  by_cases huM : u ∉ M.verts
  · exact ⟨M, hM, huM⟩
  rw [not_not] at huM
  have hfin : M.edgeSet.Finite := toFinite _
  have hNM := (encard_edgeSet_add_one_eq_matchingNum_iff hN hM).mp hcard
  rcases hN.exists_isAugmentingPath_or_exists_isMatching hM.isMatching huM huN with
    ⟨z, hzM, p, hp, M', hM', hM'v⟩ | ⟨z, hzN, hzM, M', hM', hM'v⟩
  · by_cases hza : z = a
    · -- Exchanging the path in `M` misses `a` and `u`; adding the edge `ad` covers `a` again.
      subst hza
      exact mem_gallaiEdmondsD_of_isMatching_verts_eq hM had hdM hzM huM hp.ne hM' hM'v
    · -- Exchanging the path in `N` would give a maximum matching missing `a`.
      refine absurd ⟨N.symmDiffEdges p.toSubgraph, ?_, ?_⟩ haD
      · refine (hp.isMatching_symmDiffEdges hN).isMaximumMatching_of_ncard_verts_le hM hfin ?_
        rw [hp.verts_symmDiffEdges hN, ncard_insert_of_notMem (by simp [hp.ne, hp.start_notMem]),
          ncard_insert_of_notMem huN]
        omega
      · simp [hp.verts_symmDiffEdges hN, Ne.symm hza, hua.symm, haN]
  · -- Exchanging `u` in `M` for a vertex `z` missed by `M` gives a maximum matching missing `u`.
    have hzu : z ≠ u := fun h ↦ huN (h ▸ hzN)
    refine ⟨M', hM'.isMaximumMatching_of_ncard_verts_le hM hfin ?_, by simp [hM'v, hzu.symm]⟩
    rw [hM'v, ncard_insert_of_notMem fun h ↦ hzM (mem_of_mem_sdiff h),
      ncard_sdiff_singleton_of_mem huM]
    have := (ncard_pos (toFinite M.verts)).mpr ⟨u, huM⟩
    omega

/-- **The stability lemma**, matching number: on a finite vertex type, deleting a vertex
`a ∈ A(G)` lowers the matching number by exactly one. -/
theorem matchingNum_deleteIncidenceSet_add_one (ha : a ∈ G.gallaiEdmondsA) :
    (G.deleteIncidenceSet a).matchingNum + 1 = G.matchingNum := by
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
  obtain ⟨N, hN⟩ := (G.deleteIncidenceSet a).exists_isMaximumMatching matchingNum_ne_top_of_finite
  obtain ⟨N', hN', hN'v, hN'e⟩ := exists_isMatching_of_isMatching_deleteIncidenceSet hN.isMatching
  obtain ⟨K, hK, haK, -, hKe⟩ := exists_isMatching_of_mem_gallaiEdmondsA ha hM
  obtain ⟨K', hK', -, hK'e⟩ := exists_isMatching_deleteIncidenceSet hK haK
  refine le_antisymm ?_ ?_
  · -- A matching of `G` with `ν(G)` edges that misses `a` would put `a` in `D(G)`.
    have haN' : a ∉ N'.verts := hN'v ▸ notMem_verts_of_isMatching_deleteIncidenceSet hN.isMatching
    rw [← hN.encard_edgeSet_eq, ← hN'e]
    refine Order.add_one_le_of_lt (hN'.encard_edgeSet_le_matchingNum.lt_of_ne fun h ↦ ha.1
      ⟨N', Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.mpr ⟨hN', h⟩, haN'⟩)
  · rw [← hKe, ← hK'e]
    gcongr
    exact hK'.encard_edgeSet_le_matchingNum

/-- **The stability lemma**, the set `D`: on a finite vertex type, for `a ∈ A(G)`, the vertices
missed by some maximum matching of `G − a` are those of `D(G)` and the isolated vertex `a`. -/
theorem gallaiEdmondsD_deleteIncidenceSet (ha : a ∈ G.gallaiEdmondsA) :
    (G.deleteIncidenceSet a).gallaiEdmondsD = insert a G.gallaiEdmondsD := by
  have hν := matchingNum_deleteIncidenceSet_add_one ha
  ext v
  refine ⟨fun ⟨N, hN, hvN⟩ ↦ ?_, ?_⟩
  · by_cases hva : v = a
    · exact .inl hva
    obtain ⟨N', hN', hN'v, hN'e⟩ := exists_isMatching_of_isMatching_deleteIncidenceSet hN.isMatching
    refine .inr (mem_gallaiEdmondsD_of_isMatching ha hN'
      (hN'v ▸ notMem_verts_of_isMatching_deleteIncidenceSet hN.isMatching) ?_ (hN'v ▸ hvN) hva)
    rw [hN'e, hN.encard_edgeSet_eq, hν]
  · rintro (rfl | ⟨M, hM, hvM⟩)
    · obtain ⟨N, hN⟩ := (G.deleteIncidenceSet v).exists_isMaximumMatching
        matchingNum_ne_top_of_finite
      exact ⟨N, hN, notMem_verts_of_isMatching_deleteIncidenceSet hN.isMatching⟩
    · obtain ⟨K, hK, haK, hKM, hKe⟩ := exists_isMatching_of_mem_gallaiEdmondsA ha hM
      obtain ⟨K', hK', hK'v, hK'e⟩ := exists_isMatching_deleteIncidenceSet hK haK
      refine ⟨K', Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.mpr ⟨hK', ?_⟩,
        fun h ↦ hvM (hKM (hK'v ▸ h))⟩
      rw [hK'e]
      exact WithTop.add_right_cancel ENat.one_ne_top (hKe.trans hν.symm)

/-- **The stability lemma**, the set `A`: on a finite vertex type, for `a ∈ A(G)`, the set `A` of
`G − a` is `A(G) \ {a}`. -/
theorem gallaiEdmondsA_deleteIncidenceSet (ha : a ∈ G.gallaiEdmondsA) :
    (G.deleteIncidenceSet a).gallaiEdmondsA = G.gallaiEdmondsA \ {a} := by
  ext v
  simp only [mem_gallaiEdmondsA_iff, gallaiEdmondsD_deleteIncidenceSet ha, mem_insert_iff,
    deleteIncidenceSet_adj, mem_sdiff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨⟨hva, hvD⟩, w, hw, hvw, -, hwa⟩
    exact ⟨⟨hvD, w, hw.resolve_left hwa, hvw⟩, hva⟩
  · rintro ⟨⟨hvD, w, hw, hvw⟩, hva⟩
    exact ⟨⟨hva, hvD⟩, w, .inr hw, hvw, hva, fun h ↦ ha.1 (h ▸ hw)⟩

/-- **The stability lemma**, the set `C`: on a finite vertex type, for `a ∈ A(G)`, the set `C` of
`G − a` is `C(G)`. -/
theorem gallaiEdmondsC_deleteIncidenceSet (ha : a ∈ G.gallaiEdmondsA) :
    (G.deleteIncidenceSet a).gallaiEdmondsC = G.gallaiEdmondsC := by
  ext v
  simp only [mem_gallaiEdmondsC_iff, gallaiEdmondsD_deleteIncidenceSet ha,
    gallaiEdmondsA_deleteIncidenceSet ha, mem_insert_iff, mem_sdiff, mem_singleton_iff, not_or,
    not_and, not_not]
  constructor
  · rintro ⟨⟨hva, hvD⟩, hvA⟩
    exact ⟨hvD, fun h ↦ hva (hvA h)⟩
  · rintro ⟨hvD, hvA⟩
    exact ⟨⟨fun h ↦ hvA (h ▸ ha), hvD⟩, fun h ↦ absurd h hvA⟩

end Stability

end SimpleGraph
