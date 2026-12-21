/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Vertex.Boundary
public import TauCeti.Combinatorics.SimpleGraph.Finite
public import TauCeti.Data.ENat.Lattice
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Vertex reachability and vertex connectivity of simple graphs

Two vertices `u, v` of a simple graph `G` are `k`-vertex-reachable, `G.IsVertexReachable k u v`,
when they remain reachable after deleting any set of fewer than `k` vertices other than `u` and
`v`; deletion of a set `s` is the subgraph `G.induce sᶜ` induced on the remaining vertices. The
graph is `k`-vertex-connected, `G.IsVertexConnected k`, when it has at least `k + 1` vertices (more
than `k` for finite `k`, infinitely many for `k = ⊤`) and any two vertices are
`k`-vertex-reachable. Thus a single vertex is `0`- but not `1`-vertex-connected,
and the complete graph on `n ≥ 1` vertices is `(n - 1)`- but not `n`-vertex-connected. The
complete bipartite graph `K_(m, n)` has vertex connectivity `min m n`: deleting fewer vertices
leaves a vertex on each side, to one of which every remaining vertex is adjacent, while deleting
the smaller side leaves the larger one without edges. The numerical
vertex connectivity `G.vertexConnectivity` is the supremum in `ℕ∞` of the natural thresholds at
which `G` is vertex-connected; it is `0` on the empty vertex type and finite on a finite one.

Adjacent vertices are `k`-vertex-reachable for every `k`, since no deletion of other vertices can
separate them. Vertex reachability is therefore not transitive, and for adjacent vertices it
says nothing beyond the single edge. On a finite vertex type, Menger's theorem identifies
`k`-vertex-reachability of any two vertices with the existence of `k` paths pairwise sharing
no vertex other than their ends; both sides hold trivially for equal or adjacent vertices. On a
finite graph with more than `k` vertices,
`k`-vertex-connectivity is the existence of `k` such paths between every two distinct vertices,
adjacent ones included.

Whitney's inequality compares the two connectivity notions: deleting fewer than `k` edges can
be simulated by deleting fewer than `k` vertices, one end of each deleted edge, so a
`k`-vertex-connected graph is `k`-edge-connected and `G.vertexConnectivity ≤ G.edgeConnectivity`.
Together with `SimpleGraph.edgeConnectivity_le_minDegree`, this bounds vertex connectivity by
edge connectivity and edge connectivity by minimum degree on a finite graph with at least two
vertices. The inequality is due to H. Whitney, *Congruent
graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932), 150–168; the proof follows
R. Diestel, *Graph Theory*, Proposition 1.4.2, made local to a pair of vertices.

The definitions follow the proposal
[mathlib4#33355](https://github.com/leanprover-community/mathlib4/pull/33355), and their shape
and API follow Mathlib's `SimpleGraph.IsEdgeReachable` and `SimpleGraph.IsEdgeConnected`. The
numerical invariant follows the multigraph `Graph.edgeConnectivity` in
`TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity`, a supremum in `ℕ∞` of natural
thresholds. The vertex count condition is the usual one, as in R. Diestel, *Graph Theory*, 5th
ed., Graduate Texts in Mathematics 173, Springer, 2017, Section 1.4.

## Main definitions

* `SimpleGraph.IsVertexReachable G k u v`: `u` and `v` stay reachable after deleting fewer than
  `k` other vertices.
* `SimpleGraph.IsVertexConnected G k`: `G` has at least `k + 1` vertices, any two of which are
  `k`-vertex-reachable.
* `SimpleGraph.vertexConnectivity G`: the supremum in `ℕ∞` of the natural thresholds at which `G`
  is vertex-connected.

## Main results

* `SimpleGraph.isVertexReachable_one`, `SimpleGraph.isVertexConnected_one`: the threshold `1` is
  reachability, respectively connectedness on at least two vertices.
* `SimpleGraph.isVertexConnected_two_iff`: 2-vertex-connectivity is connectedness on at least
  three vertices with no cut vertex.
* `SimpleGraph.Iso.isVertexReachable_iff`, `SimpleGraph.Iso.isVertexConnected_iff`: vertex
  reachability and connectivity are invariant under graph isomorphism.
* `SimpleGraph.isVertexConnected_iff`: `G` is `k`-vertex-connected exactly when it has at least
  `k + 1` vertices and stays preconnected after deleting fewer than `k` vertices.
* `SimpleGraph.isVertexReachable_of_pairwise_internallyDisjoint`: `k` walks pairwise sharing no
  vertex other than their ends make their ends `k`-vertex-reachable.
* `SimpleGraph.isVertexConnected_iff_le_vertexConnectivity`: on a nonempty vertex type, the
  numerical invariant records exactly the thresholds at which `G` is vertex-connected.
* `SimpleGraph.vertexConnectivity_add_one_le_card`: on a nonempty vertex type, `κ + 1` is at
  most the number of vertices, where `κ` is the vertex connectivity.
* `SimpleGraph.vertexConnectivity_top`: the complete graph has vertex connectivity
  `ENat.card V - 1`.
* `SimpleGraph.vertexConnectivity_completeBipartiteGraph`: the complete bipartite graph on
  `V ⊕ W` has vertex connectivity `min (ENat.card V) (ENat.card W)`.
* `SimpleGraph.le_vertexConnectivity_iff_forall_le_card_vertexBoundary`: on a nonempty finite
  vertex type, `k` is at most the vertex connectivity if and only if there are more than `k`
  vertices and every nonempty vertex set with nonempty exterior `(F ∪ G.vertexBoundary F)ᶜ` has
  at least `k` vertices in its vertex boundary.
* `SimpleGraph.IsVertexConnected.isEdgeConnected`,
  `SimpleGraph.vertexConnectivity_le_edgeConnectivity`: **Whitney's inequality**: a
  `k`-vertex-connected graph is `k`-edge-connected, so vertex connectivity is at most edge
  connectivity. No finiteness assumption is needed.
* `SimpleGraph.isVertexReachable_iff_exists_paths`: **Menger's theorem**, predicate form.
* `SimpleGraph.isVertexConnected_iff_forall_exists_paths`: the **global form of Menger's
  theorem**: on a vertex type `V` with `k < Nat.card V` (which forces `V` to be finite),
  `k`-vertex-connectivity is the existence of `k` distinct internally disjoint paths between every
  two distinct vertices.
* `SimpleGraph.IsVertexConnected.exists_disjoint_paths`: the **set-to-set Menger corollary** for
  `k`-vertex-connected finite graphs.
* `SimpleGraph.IsVertexConnected.le_card_vertexBoundary`: in a `k`-vertex-connected graph, any
  nonempty finite vertex set not covering the whole graph together with its boundary has boundary
  of size at least `k`.
* `SimpleGraph.Walk.reachable_induce_coe_of_mem_support`,
  `SimpleGraph.Walk.reachable_start_induce_coe`: lifting walks in `G` with `toSubgraph ≤ K` to
  reachability in induced subgraphs of `K.coe`.
* `SimpleGraph.reachable_induce_compl_of_mem_verts_toSubgraph_of_encard_le_one`: after deleting at
  most one vertex of `K`, every remaining vertex of a path in `K` between two vertices of a
  subgraph `L ≤ K` is joined to a remaining vertex of `L`.
* `SimpleGraph.Walk.IsCycle.isVertexConnected_two_toSubgraph`: the subgraph traced by a cycle is
  `2`-vertex-connected, with no finiteness assumption.

## Implementation notes

The Menger statements are derived from the witness forms in
`TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger`. For adjacent vertices `s` and `t` of a
`k`-vertex-connected graph, `SimpleGraph.exists_paths_vertexSeparator_card_add_one_eq` gives
`#X + 1` paths together with a set `X` separating `s` from `t` after the edge `s(s, t)` is deleted.
If `#X + 1 < k`, some vertex `w` lies outside `X ∪ {s, t}`, and deleting `X` together with `t`, or
with `s`, leaves `w` reachable from `s`, or from `t`, by walks avoiding the edge `s(s, t)`; so `X`
does not separate `s` from `t`. Hence `k ≤ #X + 1`.
-/

public section

open Finset

universe u

namespace SimpleGraph

variable {V : Type u} {G H : SimpleGraph V} {k l : ℕ∞} {u v w : V}

/-! ### Vertex reachability -/

variable (G k u v) in
/-- Two vertices are `k`-vertex-reachable if they remain reachable after deleting any set of fewer
than `k` vertices other than themselves. -/
def IsVertexReachable : Prop :=
  ∀ ⦃s : Set V⦄, s.encard < k → (hu : u ∉ s) → (hv : v ∉ s) →
    (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem isVertexReachable_def : G.IsVertexReachable k u v ↔
    ∀ ⦃s : Set V⦄, s.encard < k → (hu : u ∉ s) → (hv : v ∉ s) →
      (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

/-- Vertex reachability through walks: after deleting fewer than `k` vertices other than `u` and
`v`, some walk from `u` to `v` avoids the deleted vertices. -/
theorem isVertexReachable_iff_exists_walk : G.IsVertexReachable k u v ↔
    ∀ ⦃s : Set V⦄, s.encard < k → u ∉ s → v ∉ s → ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ s := by
  simp only [isVertexReachable_def, reachable_induce_iff, Set.mem_compl_iff]

@[refl, simp]
protected theorem IsVertexReachable.rfl : G.IsVertexReachable k u u :=
  fun _ _ _ _ ↦ .rfl

protected theorem IsVertexReachable.refl (u : V) : G.IsVertexReachable k u u := .rfl

@[symm]
theorem IsVertexReachable.symm (h : G.IsVertexReachable k u v) : G.IsVertexReachable k v u :=
  fun _ hs hv hu ↦ (h hs hu hv).symm

theorem isVertexReachable_comm : G.IsVertexReachable k u v ↔ G.IsVertexReachable k v u :=
  ⟨.symm, .symm⟩

/-- Vertex reachability at a smaller threshold follows from vertex reachability at a larger
one. -/
@[gcongr]
theorem IsVertexReachable.anti (hkl : k ≤ l) (h : G.IsVertexReachable l u v) :
    G.IsVertexReachable k u v :=
  fun _ hs ↦ h (hs.trans_le hkl)

/-- Vertex reachability is monotone in the graph. -/
@[gcongr]
theorem IsVertexReachable.mono (hGH : G ≤ H) (h : G.IsVertexReachable k u v) :
    H.IsVertexReachable k u v :=
  fun _ hs hu hv ↦ (h hs hu hv).mono (comap_monotone _ hGH)

@[simp]
protected theorem IsVertexReachable.zero : G.IsVertexReachable 0 u v := by
  simp [isVertexReachable_def]

/-- Reachability is `1`-vertex-reachability. -/
@[simp]
theorem isVertexReachable_one : G.IsVertexReachable 1 u v ↔ G.Reachable u v := by
  simp [isVertexReachable_iff_exists_walk, Reachable]

theorem IsVertexReachable.reachable (hk : k ≠ 0) (h : G.IsVertexReachable k u v) :
    G.Reachable u v :=
  isVertexReachable_one.mp (h.anti (Order.one_le_iff_ne_zero.mpr hk))

/-- Adjacent vertices are `k`-vertex-reachable for every `k`. -/
theorem Adj.isVertexReachable (h : G.Adj u v) : G.IsVertexReachable k u v :=
  isVertexReachable_iff_exists_walk.2 fun _ _ hu hv ↦ ⟨h.toWalk, by simp [hu, hv]⟩

/-- **Weak duality for vertex reachability.** If there are `n` walks from `u` to `v` pairwise
sharing no vertex other than `u` and `v`, then `u` and `v` are `n`-vertex-reachable. No finiteness
assumption on `V` is needed. -/
theorem isVertexReachable_of_pairwise_internallyDisjoint {n : ℕ} {P : Fin n → G.Walk u v}
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) : G.IsVertexReachable n u v := by
  -- A set of fewer than `n` vertices is finite, so weak duality for internally disjoint walks
  -- (`SimpleGraph.card_le_card_of_not_reachable_induce`) applies to it.
  intro s hs hu hv
  lift s to Finset V using Set.encard_lt_top_iff.1 (hs.trans (ENat.natCast_lt_top n))
  by_contra h
  have hle := card_le_card_of_not_reachable_induce hP hu hv h
  rw [Fintype.card_fin] at hle
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
  exact hs.not_ge hle

/-- Injective graph homomorphisms preserve vertex reachability. -/
theorem IsVertexReachable.map {W : Type*} {H : SimpleGraph W}
    (h : G.IsVertexReachable k u v) (f : G →g H) (hf : Function.Injective f) :
    H.IsVertexReachable k (f u) (f v) := by
  rw [isVertexReachable_iff_exists_walk] at h ⊢
  intro S hS hu hv
  have hpre : (f ⁻¹' S).encard ≤ S.encard :=
    Set.encard_le_encard_of_injOn (Set.mapsTo_preimage f S) hf.injOn
  obtain ⟨p, hp⟩ := h (hpre.trans_lt hS) (by simpa using hu) (by simpa using hv)
  refine ⟨p.map f, ?_⟩
  simp only [Walk.support_map, List.mem_map]
  rintro _ ⟨x, hx, rfl⟩
  simpa using hp x hx

namespace Iso

/-- Vertex reachability is invariant under graph isomorphism. -/
theorem isVertexReachable_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    H.IsVertexReachable k (e u) (e v) ↔ G.IsVertexReachable k u v :=
  ⟨fun h ↦ by simpa using h.map e.symm.toHom e.symm.injective,
    fun h ↦ h.map e.toHom e.injective⟩

end Iso

/-! ### Vertex connectivity -/

variable (G k) in
/-- A graph is `k`-vertex-connected if it has at least `k + 1` vertices and any two vertices are
`k`-vertex-reachable. For finite `k` this asks for more than `k` vertices; for `k = ⊤` it asks for
infinitely many. -/
def IsVertexConnected : Prop :=
  k + 1 ≤ ENat.card V ∧ ∀ u v, G.IsVertexReachable k u v

theorem isVertexConnected_def :
    G.IsVertexConnected k ↔ k + 1 ≤ ENat.card V ∧ ∀ u v, G.IsVertexReachable k u v :=
  Iff.rfl

/-- A graph is `k`-vertex-connected exactly when it has at least `k + 1` vertices and stays
preconnected after deleting any set of fewer than `k` vertices. -/
theorem isVertexConnected_iff : G.IsVertexConnected k ↔
    k + 1 ≤ ENat.card V ∧ ∀ ⦃s : Set V⦄, s.encard < k → (G.induce sᶜ).Preconnected :=
  and_congr_right fun _ ↦ ⟨fun h _ hs ⟨u, hu⟩ ⟨v, hv⟩ ↦ h u v hs hu hv,
    fun h u v _ hs hu hv ↦ h hs ⟨u, hu⟩ ⟨v, hv⟩⟩

theorem IsVertexConnected.add_one_le_card (h : G.IsVertexConnected k) : k + 1 ≤ ENat.card V :=
  h.1

/-- A vertex-connected graph on a finite vertex type has more vertices than its finite
connectivity threshold. -/
theorem IsVertexConnected.add_one_le_natCard [Finite V] {n : ℕ}
    (h : G.IsVertexConnected n) : n + 1 ≤ Nat.card V := by
  have hcard := h.add_one_le_card
  rw [ENat.card_eq_coe_natCard] at hcard
  exact_mod_cast hcard

theorem IsVertexConnected.isVertexReachable (h : G.IsVertexConnected k) (u v : V) :
    G.IsVertexReachable k u v :=
  h.2 u v

namespace Iso

/-- Vertex connectivity is invariant under graph isomorphism. -/
theorem isVertexConnected_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    H.IsVertexConnected k ↔ G.IsVertexConnected k := by
  rw [isVertexConnected_def, isVertexConnected_def, ENat.card_congr e.toEquiv]
  simp only [e.isVertexReachable_iff, e.surjective.forall]

end Iso

theorem IsVertexConnected.nonempty (h : G.IsVertexConnected k) : Nonempty V :=
  (ENat.one_le_card_iff_nonempty V).1 (le_add_self.trans h.1)

/-- Vertex connectivity at a smaller threshold follows from vertex connectivity at a larger
one. -/
@[gcongr]
theorem IsVertexConnected.anti (hkl : k ≤ l) (h : G.IsVertexConnected l) :
    G.IsVertexConnected k :=
  ⟨le_trans (by gcongr) h.1, fun u v ↦ (h.2 u v).anti hkl⟩

/-- Vertex connectivity is monotone in the graph. -/
@[gcongr]
theorem IsVertexConnected.mono (hGH : G ≤ H) (h : G.IsVertexConnected k) :
    H.IsVertexConnected k :=
  ⟨h.1, fun u v ↦ (h.2 u v).mono hGH⟩

/-- A graph is `0`-vertex-connected exactly when its vertex type is nonempty. -/
@[simp]
theorem isVertexConnected_zero : G.IsVertexConnected 0 ↔ Nonempty V := by
  simp [isVertexConnected_def, ENat.one_le_card_iff_nonempty]

/-- A graph is `1`-vertex-connected exactly when it is connected and has at least two
vertices. -/
@[simp]
theorem isVertexConnected_one : G.IsVertexConnected 1 ↔ G.Connected ∧ Nontrivial V := by
  rw [isVertexConnected_def, ENat.add_one_le_iff ENat.one_ne_top, ENat.one_lt_card_iff_nontrivial,
    connected_iff]
  simp only [isVertexReachable_one]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨⟨h, inferInstance⟩, inferInstance⟩, fun ⟨⟨h, _⟩, _⟩ ↦ ⟨‹_›, h⟩⟩

/-- A simple graph is 2-vertex-connected exactly when it has at least three vertices, is
connected, and has no cut vertex. -/
theorem isVertexConnected_two_iff : G.IsVertexConnected 2 ↔
    3 ≤ ENat.card V ∧ G.Connected ∧ ∀ v, ¬G.IsCutVertex v := by
  constructor
  · intro h
    have hcard := h.add_one_le_card
    norm_num at hcard
    refine ⟨hcard, (connected_iff G).2 ⟨fun u v ↦ (h.2 u v).reachable (by simp), h.nonempty⟩,
      fun x hx ↦ ?_⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx
    obtain ⟨u, w, hux, hwx, -, hall⟩ := hx
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h.isVertexReachable u w)
      (s := {x}) (by simp) (by simpa) (by simpa)
    exact hp x (hall p) (by simp)
  · rintro ⟨hcard, hconn, hcut⟩
    rw [isVertexConnected_iff]
    refine ⟨by norm_num at hcard ⊢; exact hcard, fun {s} hs ↦ ?_⟩
    have hsle : s.encard ≤ 1 := ENat.lt_two_iff.mp hs
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hsle
    intro u v
    by_cases hsempty : s = ∅
    · obtain ⟨p⟩ := hconn.preconnected u.val v.val
      exact ⟨p.induce sᶜ fun _ _ ↦ by simp [hsempty]⟩
    · obtain ⟨x, hxs⟩ := Set.ne_empty_iff_nonempty.mp hsempty
      have hu : u.val ∉ s := u.property
      have hv : v.val ∉ s := v.property
      obtain ⟨p, hp⟩ :=
        (hconn.preconnected u.val v.val).exists_walk_notMem_support_of_not_isCutVertex (hcut x)
          (fun hux ↦ hu (hux ▸ hxs)) (fun hvx ↦ hv (hvx ▸ hxs))
      exact ⟨p.induce sᶜ fun y hy hys ↦ hp (hsub hys hxs ▸ hy)⟩

theorem IsVertexConnected.preconnected (hk : k ≠ 0) (h : G.IsVertexConnected k) :
    G.Preconnected :=
  fun u v ↦ (h.2 u v).reachable hk

theorem IsVertexConnected.connected (hk : k ≠ 0) (h : G.IsVertexConnected k) : G.Connected :=
  (connected_iff G).2 ⟨h.preconnected hk, h.nonempty⟩

/-- The complete graph is `k`-vertex-connected exactly when it has at least `k + 1` vertices. -/
@[simp]
theorem isVertexConnected_top_iff : (⊤ : SimpleGraph V).IsVertexConnected k ↔
    k + 1 ≤ ENat.card V := by
  refine ⟨And.left, fun h ↦ ⟨h, fun u v ↦ ?_⟩⟩
  obtain rfl | huv := eq_or_ne u v
  · exact .rfl
  · exact ((top_adj u v).2 huv).isVertexReachable

/-! ### Subgraph walks and cycle connectivity -/

/-- Any two vertices in `s : Set K.verts` whose underlying vertices lie on a walk `r` in `G` with
`r.toSubgraph ≤ K` whose support stays in `s` are mutually reachable in `K.coe.induce s`. -/
theorem Walk.reachable_induce_coe_of_mem_support {K : G.Subgraph} {s : Set K.verts}
    {a b : V} {r : G.Walk a b} (hrK : r.toSubgraph ≤ K)
    (hrs : ∀ z : K.verts, z.val ∈ r.support → z ∈ s)
    {p q : s} (hp : p.val.val ∈ r.support) (hq : q.val.val ∈ r.support) :
    (K.coe.induce s).Reachable p q := by
  let rK := r.mapToSubgraph.map (Subgraph.inclusion hrK)
  have hsupp : rK.support.map Subtype.val = r.support := calc
    rK.support.map Subtype.val
      = (r.mapToSubgraph.support.map (Subgraph.inclusion hrK)).map Subtype.val := by
        rw [Walk.support_map]
    _ = r.mapToSubgraph.support.map r.toSubgraph.hom := by rw [List.map_map]; rfl
    _ = (r.mapToSubgraph.map r.toSubgraph.hom).support := (Walk.support_map _ _).symm
    _ = r.support := congrArg Walk.support r.map_mapToSubgraph_hom
  have hmem : ∀ {z : K.verts}, z.val ∈ r.support ↔ z ∈ rK.support := by
    intro z
    rw [← hsupp]
    exact List.mem_map_of_injective Subtype.val_injective
  let r_ind := rK.induce s fun z hz ↦ hrs z (hmem.mpr hz)
  refine r_ind.reachable_of_mem_support ?_ ?_
  · rw [Walk.support_induce, List.mem_attachWith]
    exact hmem.mp hp
  · rw [Walk.support_induce, List.mem_attachWith]
    exact hmem.mp hq

/-- If a walk `r` in `G` has `r.toSubgraph ≤ K` and every vertex of `r` in `K.verts` belongs to
`s`, then every vertex of `r` is reachable from `r`'s start in `K.coe.induce s`. -/
theorem Walk.reachable_start_induce_coe {K : G.Subgraph} {s : Set K.verts}
    {a b : V} (r : G.Walk a b) (hrK : r.toSubgraph ≤ K)
    (hrs : ∀ z : K.verts, z.val ∈ r.support → z ∈ s) {x : K.verts} (hx : x.val ∈ r.support) :
    (K.coe.induce s).Reachable
      ⟨⟨a, hrK.1 r.start_mem_verts_toSubgraph⟩, hrs _ r.start_mem_support⟩
      ⟨x, hrs x hx⟩ :=
  r.reachable_induce_coe_of_mem_support hrK hrs r.start_mem_support hx

/-- If a path `p` with both ends in `L` lies in `K ≥ L` and at most one vertex `s` of `K` is
deleted, every remaining vertex of `p` is still joined in `K` to a remaining vertex of `L`. -/
theorem reachable_induce_compl_of_mem_verts_toSubgraph_of_encard_le_one {K L : G.Subgraph}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hpK : p.toSubgraph ≤ K) (hu : u ∈ L.verts)
    (hv : v ∈ L.verts) (hLK : L ≤ K) {s : Set K.verts} (hs1 : s.encard ≤ 1) {w : K.verts}
    (hws : w ∉ s) (hwp : w.val ∈ p.toSubgraph.verts) :
    ∃ z : L.verts, ∃ hz : (⟨z.val, hLK.1 z.property⟩ : K.verts) ∉ s,
      (K.coe.induce sᶜ).Reachable ⟨w, hws⟩ ⟨⟨z.val, hLK.1 z.property⟩, hz⟩ := by
  classical
  rw [Walk.mem_verts_toSubgraph] at hwp
  obtain ⟨q, r, -, -, hqr⟩ := hp.mem_support_iff_exists_append.mp hwp
  have hqK : q.toSubgraph ≤ K :=
    le_trans le_sup_left (by rw [← Walk.toSubgraph_append, ← hqr]; exact hpK)
  have hrK : r.toSubgraph ≤ K :=
    le_trans le_sup_right (by rw [← Walk.toSubgraph_append, ← hqr]; exact hpK)
  by_cases hqs : ∃ x₀ : K.verts, x₀.val ∈ q.support ∧ x₀ ∈ s
  · obtain ⟨x₀, hx₀q, hx₀s⟩ := hqs
    have hrs : ∀ z : K.verts, z.val ∈ r.support → z ∉ s := by
      intro z hzr hzs
      have hzx₀ : z = x₀ := Set.encard_le_one_iff.mp hs1 z x₀ hzs hx₀s
      have hx₀w : x₀.val ≠ w.val := fun heq ↦ hws (Subtype.ext heq.symm ▸ hx₀s)
      exact (hqr ▸ hp).ne_of_mem_support_of_append hx₀w hx₀q (hzx₀ ▸ hzr) rfl
    have hvs : (⟨v, hLK.1 hv⟩ : K.verts) ∉ s := hrs _ r.end_mem_support
    exact ⟨⟨v, hv⟩, hvs,
      r.reachable_induce_coe_of_mem_support hrK hrs r.start_mem_support r.end_mem_support⟩
  · push Not at hqs
    have hus : (⟨u, hLK.1 hu⟩ : K.verts) ∉ s := hqs _ q.start_mem_support
    exact ⟨⟨u, hu⟩, hus,
      q.reachable_induce_coe_of_mem_support hqK hqs q.end_mem_support q.start_mem_support⟩

/-- Deleting a nonempty set `s` of at most one vertex from the subgraph traced by a cycle leaves the
remaining vertices pairwise reachable. -/
private theorem Walk.IsCycle.reachable_induce_coe_compl_of_encard_le_one {c : G.Walk u u}
    (hc : c.IsCycle) {s : Set c.toSubgraph.verts} {x₀ : c.toSubgraph.verts} (hx₀ : x₀ ∈ s)
    (hs1 : s.encard ≤ 1) (p q' : ↑(sᶜ : Set c.toSubgraph.verts)) :
    (c.toSubgraph.coe.induce sᶜ).Reachable p q' := by
  classical
  have hx₀_supp : x₀.val ∈ c.support := c.mem_verts_toSubgraph.mp x₀.property
  let c' := c.rotate x₀.val hx₀_supp
  have hc' : c'.IsCycle := hc.rotate hx₀_supp
  have hc'sub : c'.toSubgraph = c.toSubgraph := c.toSubgraph_rotate hx₀_supp
  cases hcons : c' with
  | nil => exact (hc'.not_nil (hcons ▸ Walk.Nil.nil)).elim
  | @cons _ y _ hxy q =>
    have hq : q.IsPath := ((Walk.cons_isCycle_iff q hxy).mp (hcons ▸ hc')).1
    cases hqr : q.reverse with
    | nil => exact (hxy.ne rfl).elim
    | @cons _ z _ hxz r =>
      have hxr : x₀.val ∉ r.support := by
        have hp_cons : (Walk.cons hxz r).IsPath := hqr ▸ hq.reverse
        exact ((Walk.cons_isPath_iff hxz r).mp hp_cons).2
      have hr_sub : r.toSubgraph ≤ c.toSubgraph := by
        have h1 : r.toSubgraph ≤ (Walk.cons hxz r).toSubgraph := le_sup_right
        rw [← hqr, Walk.toSubgraph_reverse] at h1
        have h2 : q.toSubgraph ≤ (Walk.cons hxy q).toSubgraph := le_sup_right
        rw [← hcons, hc'sub] at h2
        exact h1.trans h2
      have hrs : ∀ x : c.toSubgraph.verts, x.val ∈ r.support → x ∉ s := fun x hxr' hxs ↦
        hxr (Set.encard_le_one_iff.mp hs1 x x₀ hxs hx₀ ▸ hxr')
      have hmem_r : ∀ p : ↑(sᶜ : Set c.toSubgraph.verts), p.val.val ∈ r.support := by
        intro p
        have hpx : p.val.val ≠ x₀.val := fun heq ↦ p.property (Subtype.ext heq ▸ hx₀)
        have hpc' : p.val.val ∈ c'.support :=
          c'.mem_verts_toSubgraph.mp (hc'sub.symm ▸ p.val.property)
        rw [hcons, Walk.support_cons, List.mem_cons] at hpc'
        have hpq : p.val.val ∈ q.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]
          exact hpc'.resolve_left hpx
        rw [hqr, Walk.support_cons, List.mem_cons] at hpq
        exact hpq.resolve_left hpx
      exact r.reachable_induce_coe_of_mem_support hr_sub hrs (hmem_r p) (hmem_r q')

/-- The subgraph traced by any cycle in a simple graph is `2`-vertex-connected, with no finiteness
assumption. -/
theorem Walk.IsCycle.isVertexConnected_two_toSubgraph {c : G.Walk u u} (hc : c.IsCycle) :
    c.toSubgraph.coe.IsVertexConnected 2 := by
  refine isVertexConnected_iff.mpr ⟨?_, fun s hs ↦ ?_⟩
  · -- A cycle has length at least `3`, so its first three vertices `{u, y, z}` are distinct.
    have hlen := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons _ y _ huy rest =>
      cases rest with
      | nil => simp at hlen
      | @cons _ z _ hyz rest' =>
        have huz : u ≠ z := by
          rintro rfl
          exact ((Walk.cons_isCycle_iff _ huy).mp hc).2 (by simp [Sym2.eq_swap])
        have hsub : ({u, y, z} : Set V) ⊆
            (Walk.cons huy (Walk.cons hyz rest')).toSubgraph.verts := by
          rintro x (rfl | rfl | rfl) <;> simp
        have hnotMem : u ∉ ({y, z} : Set V) := by simp [huy.ne, huz]
        rw [ENat.card_coe_set_eq, ← Set.encard_pair hyz.ne, ← Set.encard_insert_of_notMem hnotMem]
        exact Set.encard_le_encard hsub
  · -- Deleting at most one vertex leaves a spanning subwalk of the rotated cycle.
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · intro p q
      exact c.reachable_induce_coe_of_mem_support le_rfl (fun _ _ h ↦ h)
        (c.mem_verts_toSubgraph.mp p.val.property) (c.mem_verts_toSubgraph.mp q.val.property)
    · exact hc.reachable_induce_coe_compl_of_encard_le_one hx₀ (Order.le_of_lt_add_one hs)

/-! ### The numerical invariant -/

variable (G) in
/-- The vertex connectivity of a simple graph: the supremum in `ℕ∞` of the natural thresholds `k`
at which it is `k`-vertex-connected. It is `0` on the empty vertex type. -/
noncomputable def vertexConnectivity : ℕ∞ :=
  ⨆ (k : ℕ) (_ : G.IsVertexConnected k), (k : ℕ∞)

/-- Vertex connectivity is the supremum of the natural connectivity thresholds. -/
theorem vertexConnectivity_def :
    G.vertexConnectivity = ⨆ (k : ℕ) (_ : G.IsVertexConnected k), (k : ℕ∞) := (rfl)

/-- Vertex connectivity is invariant under graph isomorphism. -/
theorem Iso.vertexConnectivity_eq {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    H.vertexConnectivity = G.vertexConnectivity := by
  simp only [vertexConnectivity, e.isVertexConnected_iff]

/-- On a nonempty vertex type, vertex connectivity records exactly the thresholds at which the
graph is vertex-connected. -/
theorem isVertexConnected_iff_le_vertexConnectivity [Nonempty V] (k : ℕ) :
    G.IsVertexConnected k ↔ k ≤ G.vertexConnectivity :=
  (Antitone.natCast_le_iSup_iff
    (fun _ _ hkl (h : G.IsVertexConnected _) ↦ h.anti (Nat.cast_le.2 hkl))
    (by simpa using ‹Nonempty V›)).symm

@[simp]
theorem vertexConnectivity_of_isEmpty [IsEmpty V] : G.vertexConnectivity = 0 :=
  le_antisymm (iSup₂_le fun _ hk ↦ isEmptyElim hk.nonempty.some) bot_le

/-- Vertex connectivity is monotone in the graph. -/
@[gcongr]
theorem vertexConnectivity_mono (hGH : G ≤ H) : G.vertexConnectivity ≤ H.vertexConnectivity :=
  iSup_mono fun _ ↦ iSup_mono' fun hk ↦ ⟨hk.mono hGH, le_rfl⟩

theorem vertexConnectivity_le_card : G.vertexConnectivity ≤ ENat.card V :=
  iSup₂_le fun _ hk ↦ le_self_add.trans hk.1

/-- The vertex connectivity of a graph on a finite vertex type is finite. -/
@[simp]
theorem vertexConnectivity_ne_top [Finite V] : G.vertexConnectivity ≠ ⊤ :=
  ne_top_of_le_ne_top ENat.card_lt_top_of_finite.ne vertexConnectivity_le_card

/-- On a nonempty vertex type, the vertex connectivity plus one is at most the number of
vertices, so the vertex connectivity is strictly less than it when `V` is finite. -/
theorem vertexConnectivity_add_one_le_card [Nonempty V] :
    G.vertexConnectivity + 1 ≤ ENat.card V := by
  cases finite_or_infinite V
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 G.vertexConnectivity_ne_top
    rw [← hn]
    exact ((isVertexConnected_iff_le_vertexConnectivity n).2 hn.le).1
  · rw [ENat.card_eq_top_of_infinite]
    exact le_top

/-- Vertex connectivity is at most the number of vertices minus one. -/
theorem vertexConnectivity_le_card_sub_one :
    G.vertexConnectivity ≤ ENat.card V - 1 := by
  cases isEmpty_or_nonempty V
  · rw [vertexConnectivity_of_isEmpty]
    exact bot_le
  · exact ((ENat.addLECancellable_of_ne_top ENat.one_ne_top).le_tsub_iff_right
      ((ENat.one_le_card_iff_nonempty V).2 ‹_›)).mpr vertexConnectivity_add_one_le_card

/-- A graph on at most one vertex has vertex connectivity zero. -/
@[simp]
theorem vertexConnectivity_of_subsingleton [Subsingleton V] : G.vertexConnectivity = 0 := by
  cases isEmpty_or_nonempty V
  · exact vertexConnectivity_of_isEmpty
  · exact le_antisymm (vertexConnectivity_le_card_sub_one.trans
      (tsub_eq_zero_of_le ENat.card_le_one).le) bot_le

/-- The complete graph on `V` has vertex connectivity `ENat.card V - 1`. -/
@[simp]
theorem vertexConnectivity_top : (⊤ : SimpleGraph V).vertexConnectivity = ENat.card V - 1 := by
  cases isEmpty_or_nonempty V
  · simp [(ENat.card_eq_zero_iff_empty V).2 ‹_›]
  · refine ENat.eq_of_forall_natCast_le_iff fun k ↦ ?_
    rw [← isVertexConnected_iff_le_vertexConnectivity, isVertexConnected_top_iff,
      (ENat.addLECancellable_of_ne_top ENat.one_ne_top).le_tsub_iff_right
        ((ENat.one_le_card_iff_nonempty V).2 ‹_›)]

/-- A complete bipartite graph is not vertex-connected beyond the size of its first side: deleting
that side leaves the second side without edges. -/
private theorem le_card_left_of_isVertexConnected_completeBipartiteGraph {W : Type*} {k : ℕ}
    (h : (completeBipartiteGraph V W).IsVertexConnected k) : (k : ℕ∞) ≤ ENat.card V := by
  by_contra! hk
  have hfin : Finite V := ENat.card_lt_top.1 (hk.trans_le le_top)
  rw [ENat.card_eq_coe_natCard _, ENat.natCast_lt_natCast] at hk
  have h' := (isVertexConnected_iff.1 (h.anti (Nat.cast_le.2 hk))).2
    (s := Set.range Sum.inl) (by
      rw [Sum.inl_injective.encard_range, ENat.card_eq_coe_natCard _]
      exact_mod_cast Nat.lt_succ_self _)
  have hbot : (completeBipartiteGraph V W).induce (Set.range Sum.inl)ᶜ = ⊥ := by
    ext ⟨x | a, hx⟩ ⟨y | b, hy⟩
    · exact (hx ⟨x, rfl⟩).elim
    · exact (hx ⟨x, rfl⟩).elim
    · exact (hy ⟨y, rfl⟩).elim
    · simp
  rw [hbot, preconnected_bot_iff_subsingleton] at h'
  have hW : Subsingleton W :=
    ⟨fun a b ↦ Sum.inr_injective (congrArg Subtype.val
      (h'.elim (⟨.inr a, by simp⟩ : ↑(Set.range (Sum.inl : V → V ⊕ W))ᶜ) ⟨.inr b, by simp⟩))⟩
  have hcard := (h.anti (Nat.cast_le.2 hk)).add_one_le_card
  rw [ENat.card_sum, ENat.card_eq_coe_natCard V] at hcard
  have : ENat.card W ≤ 1 := ENat.card_le_one
  have := hcard.trans (add_le_add_right this _)
  norm_cast at this
  omega

/-- A complete bipartite graph is `k`-vertex-connected for every positive `k` up to the sizes of
both sides: deleting fewer than `k` vertices leaves a vertex on each side. -/
private theorem isVertexConnected_completeBipartiteGraph_of_le {W : Type*} {k : ℕ}
    (hk : k ≠ 0) (hV : (k : ℕ∞) ≤ ENat.card V) (hW : (k : ℕ∞) ≤ ENat.card W) :
    (completeBipartiteGraph V W).IsVertexConnected k := by
  refine isVertexConnected_iff.2 ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_sum]
    exact add_le_add hV (le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk) hW)
  · have hside {t : Set (V ⊕ W)} (ht : (k : ℕ∞) ≤ t.encard) : ∃ x ∈ t, x ∉ s := by
      by_contra! hall
      exact ((ht.trans (Set.encard_le_encard hall)).trans_lt hs).false
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hside (t := Set.range Sum.inl)
      (by rwa [Sum.inl_injective.encard_range])
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hside (t := Set.range Sum.inr)
      (by rwa [Sum.inr_injective.encard_range])
    have hab : (completeBipartiteGraph V W).induce sᶜ |>.Adj ⟨_, ha⟩ ⟨_, hb⟩ := by simp
    have hreach (x : ↑sᶜ) : ((completeBipartiteGraph V W).induce sᶜ).Reachable ⟨_, ha⟩ x := by
      obtain ⟨x, hx⟩ := x
      cases x with
      | inl c =>
        exact hab.reachable.trans (Adj.reachable (by simp))
      | inr c => exact Adj.reachable (by simp)
    exact fun x y ↦ (hreach x).symm.trans (hreach y)

/-- The vertex connectivity of a complete bipartite graph is the size of its smaller side. -/
@[simp]
theorem vertexConnectivity_completeBipartiteGraph {W : Type*} :
    (completeBipartiteGraph V W).vertexConnectivity = min (ENat.card V) (ENat.card W) := by
  cases isEmpty_or_nonempty (V ⊕ W) with
  | inl h =>
    have : IsEmpty V := ⟨fun v ↦ h.false (.inl v)⟩
    have : IsEmpty W := ⟨fun w ↦ h.false (.inr w)⟩
    simp [(ENat.card_eq_zero_iff_empty V).2 ‹_›, (ENat.card_eq_zero_iff_empty W).2 ‹_›]
  | inr h =>
    refine ENat.eq_of_forall_natCast_le_iff fun k ↦ ?_
    rw [← isVertexConnected_iff_le_vertexConnectivity, le_min_iff]
    refine ⟨fun hk ↦ ⟨le_card_left_of_isVertexConnected_completeBipartiteGraph hk,
      le_card_left_of_isVertexConnected_completeBipartiteGraph
        (Iso.completeBipartiteGraphComm.isVertexConnected_iff.2 hk)⟩, fun ⟨hV, hW⟩ ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using h
    · exact isVertexConnected_completeBipartiteGraph_of_le hk hV hW

/-! ### Menger's theorem -/

/-- **Menger's theorem for vertex reachability.** Two vertices `s` and `t` of
a simple graph on a finite vertex type are `k`-vertex-reachable exactly when there are `k` paths
from `s` to `t` pairwise sharing no vertex other than `s` and `t`. -/
theorem isVertexReachable_iff_exists_paths [Finite V] {s t : V} (k : ℕ) :
    G.IsVertexReachable k s t ↔ ∃ P : Fin k → G.Walk s t, (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) :=
  ⟨fun h ↦ (forall_reachable_induce_iff_exists_paths k).1 fun X hs ht hX ↦
      h (by simpa using hX) hs ht,
    fun ⟨_, _, hP⟩ ↦ isVertexReachable_of_pairwise_internallyDisjoint hP⟩

/-- If `x` and `w` stay reachable after deleting `y` and the vertices of `X`, they stay reachable
after deleting the edge `s(x, y)` and the vertices of `X`. -/
private theorem reachable_induce_deleteEdges_of_isVertexReachable {x y : V} {X : Finset V}
    (h : G.IsVertexReachable k x w) (hk : (#X + 1 : ℕ∞) < k) (hxy : x ≠ y) (hwy : w ≠ y)
    (hx : x ∉ X) (hw : w ∉ X) :
    ((G.deleteEdges {s(x, y)}).induce (X : Set V)ᶜ).Reachable ⟨x, hx⟩ ⟨w, hw⟩ := by
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1 h (s := insert y (X : Set V))
    ((Set.encard_insert_le _ _).trans_lt (by simpa [add_comm] using hk)) (by simp [hxy, hx])
    (by simp [hwy, hw])
  refine reachable_induce_iff.2 ⟨p.toDeleteEdges {s(x, y)} fun e he hey ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hey
    subst hey
    exact hp y (p.snd_mem_support_of_mem_edges he) (Set.mem_insert _ _)
  · rw [Walk.support_transfer] at hz
    exact fun hzX ↦ hp z hz (Set.mem_insert_of_mem _ hzX)

/-- **The global form of Menger's theorem.** A simple graph on a vertex type `V` with
`k < Nat.card V` (which forces `V` to be finite) is `k`-vertex-connected exactly when every two
distinct vertices `s` and `t`, adjacent or not, are joined by `k` distinct paths pairwise sharing
no vertex other than `s` and `t`. -/
theorem isVertexConnected_iff_forall_exists_paths {k : ℕ} (hk : k < Nat.card V) :
    G.IsVertexConnected k ↔ ∀ s t, s ≠ t → ∃ P : Fin k → G.Walk s t, Function.Injective P ∧
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have hcard : (k : ℕ∞) + 1 ≤ ENat.card V := by
    have := Fintype.ofFinite V
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card]
    exact_mod_cast Nat.succ_le_of_lt hk
  refine ⟨fun h s t hst ↦ ?_, fun h ↦ ⟨hcard, fun s t ↦ ?_⟩⟩
  · -- It suffices to find `n ≥ k` such paths; keep the first `k` of them.
    suffices ∃ (n : ℕ) (P : Fin n → G.Walk s t), k ≤ n ∧ Function.Injective P ∧
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) by
      obtain ⟨n, P, hkn, hinj, hP, hdisj⟩ := this
      exact ⟨P ∘ Fin.castLE hkn, hinj.comp (Fin.castLE_injective hkn), fun i ↦ hP _,
        fun i j hij ↦ hdisj ((Fin.castLE_injective hkn).ne hij)⟩
    by_cases hadj : G.Adj s t
    · obtain ⟨n, P, X, hinj, hP, hdisj, -, hs, ht, hX, rfl⟩ :=
        exists_paths_vertexSeparator_card_add_one_eq hadj
      refine ⟨#X + 1, P, ?_, hinj, hP, hdisj⟩
      by_contra! hlt
      -- A vertex `w` outside `X ∪ {s, t}` is separated from `s` or from `t` after deleting `X`
      -- and the edge `s(s, t)`, while deleting the other end and `X` keeps it reachable.
      classical
      have := Fintype.ofFinite V
      obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card (s := insert s (insert t X))
        (t := univ) (by
          rw [card_univ, ← Nat.card_eq_fintype_card]
          exact (card_insert_le _ _).trans_lt
            (Nat.add_lt_of_lt_sub ((card_insert_le _ _).trans_lt (by omega))))
      simp only [mem_insert, not_or] at hw
      obtain ⟨hws, hwt, hwX⟩ := hw
      have hk' : (#X + 1 : ℕ∞) < k := by exact_mod_cast hlt
      refine hX ((reachable_induce_deleteEdges_of_isVertexReachable (h.2 s w) hk' hst hwt hs
        hwX).trans ?_)
      rw [Sym2.eq_swap]
      exact (reachable_induce_deleteEdges_of_isVertexReachable (h.2 t w) hk' hst.symm hws ht
        hwX).symm
    · obtain ⟨n, P, X, hinj, hP, hdisj, hs, ht, hX, rfl⟩ :=
        exists_paths_vertexSeparator_card_eq hst hadj
      refine ⟨#X, P, ?_, hinj, hP, hdisj⟩
      by_contra! hlt
      exact hX (h.2 s t (by simpa using hlt) hs ht)
  · obtain rfl | hst := eq_or_ne s t
    · exact .rfl
    · obtain ⟨P, -, -, hP⟩ := h s t hst
      exact isVertexReachable_of_pairwise_internallyDisjoint hP

/-- **Set-to-set Menger corollary.** In a `k`-vertex-connected finite graph, any two vertex sets
of size at least `k` are joined by `k` pairwise vertex-disjoint paths whose internal vertices
avoid both sets. -/
theorem IsVertexConnected.exists_disjoint_paths [Finite V] {k : ℕ}
    (hG : G.IsVertexConnected k) {A B : Finset V} (hA : k ≤ #A) (hB : k ≤ #B) :
    ∃ (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ x ∈ (P i).support, x ≠ a i → x ≠ b i → x ∉ A ∧ x ∉ B) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  refine (forall_exists_walk_iff_exists_paths A B k).1 fun X hX ↦ ?_
  obtain ⟨a, ha, haX⟩ := Finset.exists_mem_notMem_of_card_lt_card (hX.trans_le hA)
  obtain ⟨b, hb, hbX⟩ := Finset.exists_mem_notMem_of_card_lt_card (hX.trans_le hB)
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1
    (hG.isVertexReachable a b) (s := (X : Set V)) (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hX) (by simpa using haX) (by simpa using hbX)
  exact ⟨a, ha, b, hb, p, fun x hx hxX ↦ hp x hx (by simpa using hxX)⟩

/-- In a `k`-vertex-connected graph, the exterior vertex boundary of any nonempty finite set `S`
that does not cover the whole graph together with its boundary has at least `k` vertices. -/
theorem IsVertexConnected.le_card_vertexBoundary [DecidableEq V] [G.LocallyFinite] {k : ℕ}
    (hG : G.IsVertexConnected k) {S : Finset V} (hS : S.Nonempty)
    {b : V} (hb : b ∉ S ∪ G.vertexBoundary S) :
    k ≤ #(G.vertexBoundary S) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := hS
  have haB : a ∉ (G.vertexBoundary S : Set V) :=
    fun h ↦ (mem_vertexBoundary.1 h).1 ha
  have hbS : b ∉ S := fun h ↦ hb (Finset.mem_union_left _ h)
  have hbB : b ∉ (G.vertexBoundary S : Set V) := fun h ↦ hb (Finset.mem_union_right _ h)
  have hcard : (G.vertexBoundary S : Set V).encard < k := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hlt
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1 (hG.isVertexReachable a b) hcard haB hbB
  obtain ⟨w, hw, hwb⟩ := p.exists_mem_vertexBoundary ha hbS
  exact hp w hw hwb

/-! ### Whitney's inequality -/

/-- For a set `F` of edges and two vertices `u, v`, a set of at most `|F \ {s(u, v)}|` vertices,
none of them `u` or `v`, contains an end of every edge of `G` in `F` other than `s(u, v)`. -/
private theorem exists_endpoints_of_edges (F : Set (Sym2 V)) (u v : V) :
    ∃ S : Set V, u ∉ S ∧ v ∉ S ∧ S.encard ≤ (F \ {s(u, v)}).encard ∧
      ∀ ⦃x y⦄, G.Adj x y → s(x, y) ∈ F → s(x, y) ≠ s(u, v) → x ∈ S ∨ y ∈ S := by
  classical
  let pick : Sym2 V → V := fun e ↦ if h : ∃ z ∈ e, z ≠ u ∧ z ≠ v then h.choose else u
  have hpick {e : Sym2 V} (h : ∃ z ∈ e, z ≠ u ∧ z ≠ v) : pick e ∈ e ∧ pick e ≠ u ∧ pick e ≠ v := by
    simpa [pick, h] using h.choose_spec
  refine ⟨pick '' {e ∈ F \ {s(u, v)} | ∃ z ∈ e, z ≠ u ∧ z ≠ v}, ?_, ?_,
    (Set.encard_image_le _ _).trans (Set.encard_le_encard fun _ he ↦ he.1), ?_⟩
  · rintro ⟨e, ⟨-, he⟩, hu⟩
    exact (hpick he).2.1 hu
  · rintro ⟨e, ⟨-, he⟩, hv⟩
    exact (hpick he).2.2 hv
  · intro x y hxy hF hne
    -- An edge other than `s(u, v)` has an end other than `u` and `v`.
    have he : ∃ z ∈ s(x, y), z ≠ u ∧ z ≠ v := by
      by_contra! h
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at h
      refine hne (Sym2.eq_iff.2 ?_)
      have := hxy.ne
      by_cases hxu : x = u <;> by_cases hyu : y = u <;> grind
    have hmem : pick s(x, y) ∈ pick '' {e ∈ F \ {s(u, v)} | ∃ z ∈ e, z ≠ u ∧ z ≠ v} :=
      ⟨_, ⟨⟨hF, hne⟩, he⟩, rfl⟩
    rcases Sym2.mem_iff.1 (hpick he).1 with h | h <;> rw [h] at hmem
    exacts [.inl hmem, .inr hmem]

/-- A walk avoiding a set `S` of vertices that contains an end of every edge of `G` in `F` other
than `s(u, v)` survives the deletion of `F`, provided it does not use `s(u, v) ∈ F`. -/
private theorem reachable_deleteEdges_of_walk {F : Set (Sym2 V)} {S : Set V} {a b : V}
    (hS : ∀ ⦃x y⦄, G.Adj x y → s(x, y) ∈ F → s(x, y) ≠ s(u, v) → x ∈ S ∨ y ∈ S)
    (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∉ S) (huv : s(u, v) ∈ p.edges → s(u, v) ∉ F) :
    (G.deleteEdges F).Reachable a b := by
  refine ⟨p.toDeleteEdges F fun e he heF ↦ ?_⟩
  induction e with | mk x y => ?_
  by_cases hne : s(x, y) = s(u, v)
  · exact huv (hne ▸ he) (hne ▸ heF)
  · rcases hS (p.adj_of_mem_edges he) heF hne with hx | hy
    · exact hp x (p.fst_mem_support_of_mem_edges he) hx
    · exact hp y (p.snd_mem_support_of_mem_edges he) hy

/-- **Whitney's inequality**, predicate form: a `k`-vertex-connected graph is
`k`-edge-connected. -/
theorem IsVertexConnected.isEdgeConnected (h : G.IsVertexConnected k) : G.IsEdgeConnected k := by
  intro u v F hF
  -- Pick an end other than `u` and `v` of every edge of `F` other than `s(u, v)`; a walk from `u`
  -- to `v` avoiding the set `S` of picked vertices uses no edge of `F` except possibly `s(u, v)`.
  obtain ⟨S, hu, hv, hSF, hS⟩ := exists_endpoints_of_edges (G := G) F u v
  by_cases huv : s(u, v) ∈ F ∧ G.Adj u v
  · -- The edge `s(u, v)` is deleted, so `S` has fewer than `k - 1` vertices. Route through a
    -- vertex `w` outside `S ∪ {u, v}`, avoiding `v` before `w` and `u` after it.
    have hS1 : S.encard + 1 ≤ F.encard :=
      (add_le_add hSF le_rfl).trans_eq (Set.encard_sdiff_singleton_add_one huv.1)
    have hvS : (insert v S).encard < k := ((Set.encard_insert_le _ _).trans hS1).trans_lt hF
    have huS : (insert u S).encard < k := ((Set.encard_insert_le _ _).trans hS1).trans_lt hF
    obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem (insert u (insert v S))).1 fun heq ↦ by
      have := (Set.encard_insert_le (insert v S) u).trans_lt
        ((ENat.add_lt_add_iff_right ENat.one_ne_top).2 hvS)
      rw [heq, Set.encard_univ] at this
      exact this.not_ge h.add_one_le_card
    simp only [Set.mem_insert_iff, not_or] at hw
    obtain ⟨hwu, hwv, hwS⟩ := hw
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1 (h.2 u w) hvS
      (by simp [huv.2.ne, hu]) (by simp [hwv, hwS])
    obtain ⟨q, hq⟩ := isVertexReachable_iff_exists_walk.1 (h.2 w v) huS
      (by simp [hwu, hwS]) (by simp [huv.2.ne', hv])
    refine (reachable_deleteEdges_of_walk hS p (fun x hx hxS ↦ hp x hx (.inr hxS)) fun he _ ↦
      hp v (p.snd_mem_support_of_mem_edges he) (.inl rfl)).trans
      (reachable_deleteEdges_of_walk hS q (fun x hx hxS ↦ hq x hx (.inr hxS)) fun he _ ↦
        hq u (q.fst_mem_support_of_mem_edges he) (.inl rfl))
  · obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1 (h.2 u v)
      ((hSF.trans (Set.encard_le_encard Set.sdiff_subset)).trans_lt hF) hu hv
    exact reachable_deleteEdges_of_walk hS p hp fun he hF ↦ huv ⟨hF, p.adj_of_mem_edges he⟩

/-- **Whitney's inequality**: the vertex connectivity of a simple graph is at most its edge
connectivity. -/
theorem vertexConnectivity_le_edgeConnectivity : G.vertexConnectivity ≤ G.edgeConnectivity :=
  iSup₂_le fun _ hk ↦ isEdgeConnected_iff_le_edgeConnectivity.1 hk.isEdgeConnected

/-- On a nonempty finite vertex type, `k` is at most the vertex connectivity if and only if
there are more than `k` vertices and every nonempty vertex set `F` with nonempty exterior
`(F ∪ G.vertexBoundary F)ᶜ` has at least `k` vertices in its vertex boundary. -/
theorem le_vertexConnectivity_iff_forall_le_card_vertexBoundary [Fintype V] [DecidableEq V]
    [G.LocallyFinite] [Nonempty V] {k : ℕ} :
    (k : ℕ∞) ≤ G.vertexConnectivity ↔
      k + 1 ≤ Fintype.card V ∧
        ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
          k ≤ #(G.vertexBoundary F) := by
  rw [← isVertexConnected_iff_le_vertexConnectivity]
  constructor
  · intro hvc
    refine ⟨by have := hvc.1; rw [ENat.card_eq_coe_fintype_card] at this; exact_mod_cast this,
      fun F ⟨u, hu⟩ ⟨z, hz⟩ ↦ ?_⟩
    simp only [mem_compl, mem_union, not_or] at hz
    by_contra! hlt
    have hNcard : (G.vertexBoundary F : Set V).encard < k := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1 (hvc.2 u z) hNcard
      (by simp [hu]) (by simp [hz.2])
    obtain ⟨d, hd, hdF, hdF'⟩ := p.exists_boundary_dart (F : Set V) hu hz.1
    exact hp d.snd (p.dart_snd_mem_support_of_mem_darts hd)
      (mem_coe.2 (mem_vertexBoundary.2 ⟨hdF', d.fst, hdF, d.adj⟩))
  · rintro ⟨hcard, hmin⟩
    refine isVertexConnected_def.2
      ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard,
        fun u v ↦ isVertexReachable_def.2 fun s hs hu hv ↦ ?_⟩
    classical
    by_contra hnr
    let F : Finset V := {x | ∃ hx : x ∉ s, (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩}
    have hsub : G.vertexBoundary F ⊆ s.toFinset := by
      intro y hy
      obtain ⟨hyF, x, hxF, hxy⟩ := mem_vertexBoundary.1 hy
      rw [Set.mem_toFinset]
      by_contra hys
      obtain ⟨_, hr⟩ : ∃ hx : x ∉ s, (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
        simpa [F] using hxF
      exact hyF (by simp only [F, mem_filter, mem_univ, true_and]; exact
        ⟨hys, hr.trans (Adj.reachable (by simpa using hxy))⟩)
    have hvF : v ∉ F := fun h ↦ hnr (by
      obtain ⟨_, hr⟩ : ∃ hx : v ∉ s, (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hx⟩ := by simpa [F] using h
      exact hr)
    have h1 := hmin F ⟨u, by simp [F, hu]⟩
      ⟨v, mem_compl.2 (mem_union.not.2
        (not_or.2 ⟨hvF, fun hvN ↦ hv (Set.mem_toFinset.1 (hsub hvN))⟩))⟩
    have h2 := card_le_card hsub
    have h3 : #s.toFinset < k := by rw [Set.encard_eq_coe_toFinset_card] at hs; exact_mod_cast hs
    omega

end SimpleGraph
