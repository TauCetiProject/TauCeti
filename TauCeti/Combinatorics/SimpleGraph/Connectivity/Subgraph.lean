/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Neighbours along a path and paths that cannot be extended

This file supplements `Mathlib/Combinatorics/SimpleGraph/Connectivity/Subgraph.lean` with facts
about the neighbours of a vertex in the subgraph `p.toSubgraph` spanned by a path `p`, with the
existence of paths that cannot be extended inside a subgraph of a finite graph, and with the
connectedness of the image of a vertex set under a map that may collapse edges. It also enlarges
finite sets of vertices to connected ones, and gives a degree condition for a set of vertices to
stay connected after a deletion.

## Main results

* `SimpleGraph.Connected.exists_finset_superset_connected_induce`: in a connected graph with
  distances at most `D`, a nonempty finite set inducing `c` components becomes connected after
  adding at most `(c - 1) * (D - 1)` vertices.
* `SimpleGraph.connected_induce_sdiff_of_card_add_card_lt`: a set of vertices of large inner degrees
  stays connected after deleting a few vertices.
* `SimpleGraph.Walk.IsPath.exists_ne_toSubgraph_adj`: a vertex of a path other than its ends has
  two distinct neighbours along the path, and
  `SimpleGraph.Walk.IsPath.exists_toSubgraph_adj_ne`: it has one other than any given vertex.
* `SimpleGraph.Walk.IsPath.penultimate_of_toSubgraph_adj`: the only neighbour of the final vertex
  along a path is its penultimate vertex.
* `SimpleGraph.Subgraph.exists_isPath_forall_adj_mem_support`: in a finite graph, every vertex is
  the end of a path in a given subgraph whose start has all of its neighbours in the subgraph on
  the path.
* `SimpleGraph.eq_or_eq_of_reachable_of_encard_neighborSet_le_one`: in a graph in which every
  vertex has at most two neighbours, a connected component contains at most two vertices with at
  most one neighbour.
* `SimpleGraph.Preconnected.exists_three_le_encard_neighborSet` shows that a preconnected vertex
  set with three distinct outside neighbours contains a vertex with at least three neighbours.
* `SimpleGraph.Connected.induce_image`: a map that sends every edge inside a connected vertex set
  to an edge or to a single vertex has a connected image of that set.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A finite subset of a preconnected vertex set can be enlarged inside it
to a finite preconnected set. -/
theorem Preconnected.exists_finite_induce_preconnected {X Y : Set V}
    (hX : (G.induce X).Preconnected)
    (hY : Y.Finite) (hYX : Y ⊆ X) :
    ∃ Z, Y ⊆ Z ∧ Z ⊆ X ∧ Z.Finite ∧ (G.induce Z).Preconnected := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨∅, by simp, by simp, Set.finite_empty, .of_subsingleton⟩
  have hf : (Subtype.val ⁻¹' Y : Set X).Finite := hY.preimage Subtype.val_injective.injOn
  obtain ⟨t, ht, hc⟩ := extend_finset_to_connected hX (t := hf.toFinset)
    ⟨⟨y, hYX hy⟩, hf.mem_toFinset.mpr hy⟩
  refine ⟨Subtype.val '' (t : Set X), ?_, image_subset_iff.mpr (fun x _ ↦ x.property),
    t.finite_toSet.image _, ?_⟩
  · exact fun z hz ↦ ⟨⟨z, hYX hz⟩, ht (hf.mem_toFinset.mpr hz), rfl⟩
  · exact (((Embedding.induce X).isoInduceImage _).connected_iff.mp hc).preconnected

open Finset in
/-- A walk of length at most `D` between distinct vertices of `B` has at most `D - 1` vertices
outside `B`. -/
private theorem Walk.card_support_toFinset_sdiff_le [DecidableEq V] {D : ℕ} {x y : V}
    (p : G.Walk x y) (hp : p.length ≤ D) {B : Finset V} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
    #(p.support.toFinset \ B) ≤ D - 1 := by
  have h₁ : #(p.support.toFinset \ B) ≤ #(p.support.toFinset \ {x, y}) :=
    card_le_card (sdiff_subset_sdiff subset_rfl (by simp [Finset.insert_subset_iff, hx, hy]))
  have hxy : {x, y} ⊆ p.support.toFinset := by simp [Finset.insert_subset_iff]
  rw [card_sdiff_of_subset hxy, card_pair hne] at h₁
  have h₂ := p.support.toFinset_card_le
  rw [Walk.length_support] at h₂
  lia

open Finset in
/-- In a connected graph whose distances are at most `D`, a nonempty finite set `B` of vertices
inducing `c` connected components can be enlarged to a connected set by adding at most
`(c - 1) * (D - 1)` vertices: the inner vertices of shortest walks from one component to each of the
others. -/
theorem Connected.exists_finset_superset_connected_induce (hG : G.Connected) {D : ℕ}
    (hD : ∀ x y, G.dist x y ≤ D) {B : Finset V} (hB : B.Nonempty) :
    ∃ B' : Finset V, B ⊆ B' ∧ (G.induce (B' : Set V)).Connected ∧
      #B' ≤ #B + (Nat.card (G.induce (B : Set V)).ConnectedComponent - 1) * (D - 1) := by
  classical
  have := Fintype.ofFinite (G.induce (B : Set V)).ConnectedComponent
  -- choose a vertex `f C` in every component `C`, and join that of `C₀` to all others
  obtain ⟨f, hf⟩ := (Quot.mk_surjective (r := (G.induce (B : Set V)).Reachable)).hasRightInverse
  let C₀ := (G.induce (B : Set V)).connectedComponentMk ⟨_, hB.choose_spec⟩
  choose p hp using fun C ↦ hG.exists_walk_length_eq_dist (f C₀ : V) (f C : V)
  let T := (univ.erase C₀).biUnion fun C ↦ (p C).support.toFinset \ B
  have hT : #T ≤ (Nat.card (G.induce (B : Set V)).ConnectedComponent - 1) * (D - 1) := by
    refine (card_biUnion_le_card_mul _ _ (D - 1) fun C hC ↦ ?_).trans (by simp)
    refine (p C).card_support_toFinset_sdiff_le ((hp C).trans_le (hD _ _)) (f C₀).property
      (f C).property fun h ↦ ne_of_mem_erase hC ?_
    rw [← hf C, ← hf C₀, Subtype.ext h]
  have hBT : (B : Set V) ⊆ ((B ∪ T : Finset V) : Set V) := by simp
  have hpT (C) (hC : C ≠ C₀) : {v | v ∈ (p C).support} ⊆ ((B ∪ T : Finset V) : Set V) := by
    intro v hv
    by_cases hvB : v ∈ B
    · exact hBT hvB
    · exact mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, by simpa using hC, by simp_all⟩)
  refine ⟨B ∪ T, subset_union_left, ?_, (card_union_le _ _).trans (Nat.add_le_add_left hT _)⟩
  have hin (v : V) (hv : v ∈ B) : (G.induce ((B ∪ T : Finset V) : Set V)).Reachable
      ⟨f (connectedComponentMk _ ⟨v, hv⟩), hBT (f _).property⟩ ⟨v, hBT hv⟩ :=
    (ConnectedComponent.exact (hf _)).map (induceHomOfLE G hBT).toHom
  have hpath (C) (hC : C ≠ C₀) (v : V) (hv : v ∈ (p C).support) :
      (G.induce ((B ∪ T : Finset V) : Set V)).Reachable
        ⟨f C₀, hBT (f _).property⟩ ⟨v, hpT C hC hv⟩ :=
    ((p C).connected_induce_support.preconnected ⟨_, (p C).start_mem_support⟩
      ⟨v, hv⟩).map (induceHomOfLE G (hpT C hC)).toHom
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨f C₀, hBT (f _).property⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain hv | hv := mem_union.mp (mem_coe.mp hv)
  · by_cases hC : connectedComponentMk (G.induce (B : Set V)) ⟨v, hv⟩ = C₀
    · exact hC ▸ hin v hv
    · exact (hpath _ hC _ (p _).end_mem_support).trans (hin v hv)
  · obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
    exact hpath C (ne_of_mem_erase hC) v (by simp_all)

open Finset in
/-- If every vertex of a nonempty set `A` has more than `(#A + #S) / 2` neighbours in `A`, then
deleting `S` leaves the graph induced on `A` connected: any two vertices of `A` have more than `#S`
common neighbours in `A`. -/
theorem connected_induce_sdiff_of_card_add_card_lt [DecidableRel G.Adj] [DecidableEq V]
    {A S : Finset V} (hA : A.Nonempty) (h : ∀ x ∈ A, #A + #S < 2 * #{y ∈ A | G.Adj x y}) :
    (G.induce ((A \ S : Finset V) : Set V)).Connected := by
  have hcommon (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) :
      ∃ z ∈ A \ S, G.Adj x z ∧ G.Adj y z := by
    have h₁ := card_union_add_card_inter (A.filter (G.Adj x)) (A.filter (G.Adj y))
    have h₂ : #(A.filter (G.Adj x) ∪ A.filter (G.Adj y)) ≤ #A :=
      card_le_card (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
    have h₃ : #S < #(A.filter (G.Adj x) ∩ (A.filter (G.Adj y))) := by
      have := h x hx
      have := h y hy
      lia
    obtain ⟨z, hz, hzS⟩ := exists_mem_notMem_of_card_lt_card h₃
    simp only [Finset.mem_inter, mem_filter] at hz
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hz.1.1, hzS⟩, hz.1.2, hz.2.2⟩
  refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ?_⟩
  · obtain ⟨z, hz, hxz, hyz⟩ :=
      hcommon x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    have hxz : (G.induce ((A \ S : Finset V) : Set V)).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hxz
    have hyz : (G.induce ((A \ S : Finset V) : Set V)).Adj ⟨y, hy⟩ ⟨z, hz⟩ := hyz
    exact hxz.reachable.trans hyz.reachable.symm
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨z, hz, -⟩ := hcommon a ha a ha
    exact ⟨⟨z, hz⟩⟩

namespace Walk

variable {u v x : V} {p : G.Walk u v}

/-- A vertex of a path other than its two ends has exactly two neighbours along the path. -/
theorem IsPath.ncard_neighborSet_toSubgraph_eq_two_of_mem_support (hp : p.IsPath)
    (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) : (p.toSubgraph.neighborSet x).ncard = 2 := by
  obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp hx
  have hi0 : i ≠ 0 := by rintro rfl; simp at hxu
  have hil : i < p.length := lt_of_le_of_ne hi (by rintro rfl; simp at hxv)
  exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil

/-- A vertex of a path other than its two ends has two distinct neighbours along the path. -/
theorem IsPath.exists_ne_toSubgraph_adj (hp : p.IsPath) (hx : x ∈ p.support) (hxu : x ≠ u)
    (hxv : x ≠ v) : ∃ a b, a ≠ b ∧ p.toSubgraph.Adj x a ∧ p.toSubgraph.Adj x b := by
  obtain ⟨a, b, hab, hn⟩ :=
    Set.ncard_eq_two.mp (hp.ncard_neighborSet_toSubgraph_eq_two_of_mem_support hx hxu hxv)
  refine ⟨a, b, hab, ?_, ?_⟩
  · simpa using hn.symm.subset (mem_insert a {b})
  · simpa using hn.symm.subset (mem_insert_of_mem a rfl)

/-- A vertex of a path other than its two ends has a neighbour along the path other than any given
vertex `w`. -/
theorem IsPath.exists_toSubgraph_adj_ne (hp : p.IsPath) (hx : x ∈ p.support) (hxu : x ≠ u)
    (hxv : x ≠ v) (w : V) : ∃ w', p.toSubgraph.Adj x w' ∧ w' ≠ w := by
  obtain ⟨a, b, hab, ha, hb⟩ := hp.exists_ne_toSubgraph_adj hx hxu hxv
  by_cases haw : a = w
  · exact ⟨b, hb, fun h ↦ hab (haw.trans h.symm)⟩
  · exact ⟨a, ha, haw⟩

/-- The only neighbour of the final vertex of a path along the path is its penultimate vertex; this
is the counterpart of Mathlib's `SimpleGraph.Walk.IsPath.snd_of_toSubgraph_adj` at the other end. -/
theorem IsPath.penultimate_of_toSubgraph_adj {w : V} (hp : p.IsPath)
    (hadj : p.toSubgraph.Adj v w) : p.penultimate = w := by
  have := hp.reverse.snd_of_toSubgraph_adj (by simpa using hadj)
  simpa [snd_reverse] using this

end Walk

namespace Subgraph

/-- In a finite graph, every vertex `x` is the end of a path with edges in a subgraph `K` that
cannot be extended at its start: every `K`-neighbour of its start lies on the path. -/
theorem exists_isPath_forall_adj_mem_support [Finite V] (K : G.Subgraph) (x : V) :
    ∃ (z : V) (q : G.Walk z x), q.IsPath ∧ (∀ e ∈ q.edges, e ∈ K.edgeSet) ∧
      ∀ w, K.Adj z w → w ∈ q.support := by
  suffices h : ∀ n (z : V) (q : G.Walk z x), q.IsPath → (∀ e ∈ q.edges, e ∈ K.edgeSet) →
      Nat.card V - q.length = n → ∃ (z : V) (q : G.Walk z x), q.IsPath ∧
        (∀ e ∈ q.edges, e ∈ K.edgeSet) ∧ ∀ w, K.Adj z w → w ∈ q.support from
    h _ x .nil .nil (by simp) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z q hq hqK hn
  by_cases hext : ∃ w, K.Adj z w ∧ w ∉ q.support
  · obtain ⟨w, hzw, hw⟩ := hext
    have := hq.length_lt_natCard
    refine ih _ ?_ w (.cons (K.adj_sub hzw.symm) q) (hq.cons hw) ?_ rfl
    · simp only [Walk.length_cons]
      omega
    · simp only [Walk.edges_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨K.mem_edgeSet.mpr hzw.symm, hqK⟩
  · push Not at hext
    exact ⟨z, q, hq, hqK, hext⟩

end Subgraph

/-- In a graph in which every vertex has at most two neighbours, a connected component contains at
most two vertices with at most one neighbour: if `u ≠ w` are two of them in one component, every
vertex with at most one neighbour reachable from `u` is `u` or `w`.

Each component of such a graph is a finite path, a cycle, or a one-way or two-way infinite path,
and only the ends of a path have fewer than two neighbours. -/
theorem eq_or_eq_of_reachable_of_encard_neighborSet_le_one
    (hdeg : ∀ x, (G.neighborSet x).encard ≤ 2) {u v w : V} (huw : u ≠ w)
    (hu : (G.neighborSet u).encard ≤ 1) (hw : (G.neighborSet w).encard ≤ 1)
    (hv : (G.neighborSet v).encard ≤ 1) (h₁ : G.Reachable u w) (h₂ : G.Reachable u v) :
    v = u ∨ v = w := by
  classical
  let q : G.Walk u w := h₁.some.toPath
  have hq : q.IsPath := (h₁.some.toPath).property
  have hnil : ¬ q.Nil := Walk.not_nil_of_ne huw
  -- The vertices of `q` are closed under adjacency: the ends have only their neighbour along `q`,
  -- and an interior vertex already has two neighbours along `q`.
  have hclosed : ∀ x ∈ q.support, ∀ y, G.Adj x y → y ∈ q.support := by
    intro x hx y hxy
    by_cases hxu : x = u
    · subst hxu
      rw [Set.encard_le_one_iff.1 hu y q.snd hxy (q.adj_snd hnil)]
      exact q.getVert_mem_support 1
    by_cases hxw : x = w
    · subst hxw
      rw [Set.encard_le_one_iff.1 hw y q.penultimate hxy (q.adj_penultimate hnil).symm]
      exact q.getVert_mem_support _
    obtain ⟨a, b, hab, ha, hb⟩ := hq.exists_ne_toSubgraph_adj hx hxu hxw
    have hmem : ∀ {c}, q.toSubgraph.Adj x c → c ∈ q.support := fun hc ↦
      q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert hc.symm)
    by_contra hy
    have hya : y ≠ a := fun h ↦ hy (h ▸ hmem ha)
    have hyb : y ≠ b := fun h ↦ hy (h ▸ hmem hb)
    have h3 : ({y, a, b} : Set V).encard = 3 := Set.encard_eq_three.2 ⟨y, a, b, hya, hyb, hab, rfl⟩
    have hle : ({y, a, b} : Set V).encard ≤ (G.neighborSet x).encard :=
      Set.encard_le_encard (by
        rintro c (rfl | rfl | rfl)
        exacts [hxy, ha.adj_sub, hb.adj_sub])
    have := (h3.symm.trans_le hle).trans (hdeg x)
    exact absurd this (by decide)
  have hvq : v ∈ q.support := by
    by_contra hvq
    obtain ⟨d, -, hd₁, hd₂⟩ := h₂.some.exists_boundary_dart {y | y ∈ q.support}
      q.start_mem_support hvq
    exact hd₂ (hclosed _ hd₁ _ d.adj)
  by_contra hne
  push Not at hne
  obtain ⟨a, b, hab, ha, hb⟩ := hq.exists_ne_toSubgraph_adj hvq hne.1 hne.2
  exact hab (Set.encard_le_one_iff.1 hv a b ha.adj_sub hb.adj_sub)

/-- If a preconnected vertex set `B` has three distinct outside neighbours `l₁`, `l₂`, `l₃`,
adjacent to `b₁`, `b₂`, `b₃ ∈ B`, then some vertex in `B` has three distinct neighbours. -/
theorem Preconnected.exists_three_le_encard_neighborSet {B : Set V} (hB : (G.induce B).Preconnected)
    {b₁ b₂ b₃ l₁ l₂ l₃ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B) (hl₁ : l₁ ∉ B)
    (hl₂ : l₂ ∉ B) (hl₃ : l₃ ∉ B) (h₁ : G.Adj b₁ l₁) (h₂ : G.Adj b₂ l₂) (h₃ : G.Adj b₃ l₃)
    (h₁₂ : l₁ ≠ l₂) (h₁₃ : l₁ ≠ l₃) (h₂₃ : l₂ ≠ l₃) :
    ∃ w ∈ B, 3 ≤ (G.neighborSet w).encard := by
  classical
  let f : G.induce B →g G := (Embedding.induce B).toHom
  -- walks of `G.induce B`, mapped to `G`, stay in `B`
  have hsupp : ∀ {x y : B} (r : (G.induce B).Walk x y), ∀ z ∈ (r.map f).support, z ∈ B :=
    fun r ↦ r.forall_mem_support_map_induce
  let p := (hB ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩).some.toPath
  let q := (hB ⟨b₃, hb₃⟩ ⟨b₁, hb₁⟩).some
  -- The induced embedding sends each subtype vertex to its underlying vertex.
  let r : G.Walk b₁ b₂ := p.val.map f
  let t : G.Walk b₃ b₁ := q.map f
  have hp : r.IsPath := Walk.IsPath.map Subtype.val_injective p.isPath
  -- Extend the path at both ends so that every original vertex is interior.
  let P := Walk.cons h₁.symm (r.concat h₂)
  have ha : l₁ ∉ r.support := fun h ↦ hl₁ (hsupp p.val _ h)
  have hb : l₂ ∉ r.support := fun h ↦ hl₂ (hsupp p.val _ h)
  have hP : P.IsPath := (hp.concat hb h₂).cons (by simp [Walk.support_concat, ha, h₁₂])
  -- The walk from the third neighbour enters the original path along an extra edge.
  let Q := Walk.cons h₃.symm t
  obtain ⟨d, hd, hn, hs⟩ := Q.exists_boundary_dart {x | x ∉ r.support}
    (fun h ↦ hl₃ (hsupp p.val _ h)) (fun h ↦ h r.start_mem_support)
  simp only [Set.mem_ofPred_eq, not_not] at hn hs
  have hwB := hsupp p.val _ hs
  have hends : d.fst ≠ l₁ ∧ d.fst ≠ l₂ := by
    rcases List.mem_cons.mp (Q.dart_fst_mem_support_of_mem_darts hd) with he | he
    · rw [he]
      exact ⟨h₁₃.symm, h₂₃.symm⟩
    · have hmem := hsupp q _ he
      exact ⟨ne_of_mem_of_not_mem hmem hl₁, ne_of_mem_of_not_mem hmem hl₂⟩
  have hoff : d.fst ∉ P.support := by simp [P, Walk.support_concat, hn, hends.1, hends.2]
  obtain ⟨x, y, hxy, hx, hy⟩ := hP.exists_ne_toSubgraph_adj
    (show d.snd ∈ P.support by simp [P, Walk.support_concat, hs])
    (ne_of_mem_of_not_mem hwB hl₁) (ne_of_mem_of_not_mem hwB hl₂)
  have hne : ∀ z ∈ P.toSubgraph.verts, z ≠ d.fst :=
    fun z hz he ↦ hoff (he ▸ P.mem_verts_toSubgraph.mp hz)
  refine ⟨d.snd, hwB, ?_⟩
  rw [← Set.encard_eq_three.2 ⟨x, y, d.fst, hxy, hne _ hx.snd_mem, hne _ hy.snd_mem, rfl⟩]
  exact Set.encard_le_encard (by simp [Set.insert_subset_iff, hx.adj_sub, hy.adj_sub, d.adj.symm])

/-- If `s` induces a connected subgraph of `G` and the vertex map `f` sends the two ends of every
edge of `G` inside `s` to one vertex or to adjacent vertices of `G'`, then the image of `s` under
`f` induces a connected subgraph of `G'`. -/
theorem Connected.induce_image {W : Type*} {G' : SimpleGraph W} {s : Set V}
    (hs : (G.induce s).Connected) {f : V → W}
    (hf : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → f x = f y ∨ G'.Adj (f x) (f y)) :
    (G'.induce (f '' s)).Connected := by
  have : Nonempty (f '' s) := (nonempty_coe_sort.1 hs.nonempty).image f |>.to_subtype
  refine ⟨?_⟩
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  have hxy := hs.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  rw [reachable_iff_reflTransGen] at hxy ⊢
  refine hxy.lift' (fun z : s ↦ (⟨f z, mem_image_of_mem f z.property⟩ : f '' s)) fun a b hab ↦ ?_
  rcases hf a a.property b b.property (induce_adj.1 hab) with h | h
  · simp only [Function.onFun, h, Relation.ReflTransGen.refl]
  · exact .single (induce_adj.2 h)

end SimpleGraph
