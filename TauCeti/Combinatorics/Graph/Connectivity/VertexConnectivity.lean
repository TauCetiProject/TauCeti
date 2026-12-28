/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Vertex.Connectivity

/-!
# Vertex connectivity of multigraphs

Vertex connectivity ignores loops and parallel edges. We use the vertex-connectivity predicates
and numerical invariant of `G.toSimpleGraph`, whose carrier consists of the actual vertices of
`G`, not its ambient vertex type. The deletion characterization relates these predicates to
native multigraph reachability after deleting ambient vertex sets. Thus witnesses and separators
can be expressed with the original vertices and edges even when the ambient types are infinite.

The numerical invariant records exactly the natural thresholds on a nonempty actual vertex set.
It is zero on empty and singleton actual vertex sets, and finite whenever the actual vertex set
is finite. The simple-graph comparison uses Mathlib's `Graph.toSimpleGraphOfSimpleGraphIso`.

Deleting at most one vertex leaves every remaining vertex of a path joined to one of the path's
ends. Consequently the graph traced by a cycle is `2`-vertex-connected exactly when the cycle has
at least three edges; this is the base case for open ear decompositions.

The conventions follow R. Diestel, *Graph Theory*, 5th ed., Section 1.4, and the existing
`SimpleGraph.IsVertexConnected` and `SimpleGraph.vertexConnectivity` interfaces.
-/

public section

open Set

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G H : Graph α β} {k l : ℕ}

/-- Actual vertices are `k`-vertex-reachable when deletion of fewer than `k` other vertices
cannot separate them. Loops and parallel edges do not affect this predicate. -/
abbrev IsVertexReachable (G : Graph α β) (k : ℕ) (s t : V(G)) : Prop :=
  G.toSimpleGraph.IsVertexReachable k s t

/-- A multigraph is `k`-vertex-connected when its underlying simple graph is. In particular,
there must be more than `k` actual vertices. -/
abbrev IsVertexConnected (G : Graph α β) (k : ℕ) : Prop :=
  G.toSimpleGraph.IsVertexConnected k

/-- The vertex connectivity of a multigraph is that of its underlying simple graph. -/
noncomputable abbrev vertexConnectivity (G : Graph α β) : ℕ∞ :=
  G.toSimpleGraph.vertexConnectivity

/-- Vertex reachability can be tested by native vertex deletion. Deleted sets may contain
points outside the actual vertex set; those points cannot obstruct reachability. -/
theorem isVertexReachable_iff {s t : V(G)} : G.IsVertexReachable k s t ↔
    ∀ ⦃X : Set α⦄, X.encard < k → (s : α) ∉ X → (t : α) ∉ X →
      (G.deleteVerts X).Reachable s t := by
  rw [IsVertexReachable, SimpleGraph.isVertexReachable_def]
  refine ⟨fun h X hX hs ht ↦ ?_, fun h X hX hs ht ↦ ?_⟩
  · -- The bridge's set builder is definitionally the complement of the preimage of `X`;
    -- its subtype endpoints retain `s` and `t`.
    exact (toSimpleGraph_reachable_induce_compl_iff hs ht).mp
      (h ((encard_preimage_val_le_encard_right V(G) X).trans_lt hX)
        (by simpa using hs) (by simpa using ht))
  · have hs' : (s : α) ∉ Subtype.val '' X := by simpa using hs
    have ht' : (t : α) ∉ Subtype.val '' X := by simpa using ht
    have hr := (toSimpleGraph_reachable_induce_compl_iff hs' ht').mpr
      (h (by simpa [Subtype.val_injective.encard_image] using hX) hs' ht')
    have hsub : {v : V(G) | (v : α) ∉ Subtype.val '' X} ⊆ Xᶜ := by
      intro v hv
      simpa using hv
    -- The induced inclusion keeps the underlying vertices, so its endpoints are
    -- definitionally `⟨s, hs⟩` and `⟨t, ht⟩`; only their membership proofs change.
    exact hr.map (G.toSimpleGraph.induceHomOfLE hsub).toHom

/-- Every pair of actual vertices is `0`-vertex-reachable. -/
protected theorem IsVertexReachable.zero {s t : V(G)} : G.IsVertexReachable 0 s t := by
  simpa only [IsVertexReachable, Nat.cast_zero] using
    (SimpleGraph.IsVertexReachable.zero : G.toSimpleGraph.IsVertexReachable 0 s t)

/-- Vertex reachability is antitone in its threshold. -/
@[gcongr]
theorem IsVertexReachable.anti (hkl : k ≤ l) {s t : V(G)}
    (h : G.IsVertexReachable l s t) : G.IsVertexReachable k s t :=
  SimpleGraph.IsVertexReachable.anti (Nat.cast_le.mpr hkl) h

/-- The threshold `1` for vertex reachability is native multigraph reachability. -/
@[simp]
theorem isVertexReachable_one {s t : V(G)} :
    G.IsVertexReachable 1 s t ↔ G.Reachable s t :=
  SimpleGraph.isVertexReachable_one.trans toSimpleGraph_reachable_iff

/-- A positive vertex-reachability threshold implies native multigraph reachability. -/
theorem IsVertexReachable.reachable (hk : k ≠ 0) {s t : V(G)}
    (h : G.IsVertexReachable k s t) : G.Reachable s t :=
  isVertexReachable_one.mp (h.anti (Nat.one_le_iff_ne_zero.mpr hk))

/-- A multigraph is `k`-vertex-connected exactly when it has more than `k` actual vertices and any
two actual vertices outside a set of fewer than `k` points remain reachable once that set is
deleted. The deleted set may contain points outside the actual vertex set. -/
theorem isVertexConnected_iff : G.IsVertexConnected k ↔
    (k : ℕ∞) + 1 ≤ V(G).encard ∧ ∀ ⦃X : Set α⦄, X.encard < k → ∀ ⦃x y : α⦄, x ∈ V(G) →
      y ∈ V(G) → x ∉ X → y ∉ X → (G.deleteVerts X).Reachable x y := by
  rw [IsVertexConnected, SimpleGraph.isVertexConnected_def, ENat.card_coe_set_eq]
  refine and_congr_right fun _ ↦ ⟨fun h X hX x y hx hy hxX hyX ↦ ?_, fun h u v ↦ ?_⟩
  · exact isVertexReachable_iff.mp (h ⟨x, hx⟩ ⟨y, hy⟩) hX hxX hyX
  · exact isVertexReachable_iff.mpr fun X hX hu hv ↦ h hX u.property v.property hu hv

/-- A `k`-vertex-connected multigraph has more than `k` actual vertices. -/
theorem IsVertexConnected.add_one_le_encard (h : G.IsVertexConnected k) :
    (k : ℕ∞) + 1 ≤ V(G).encard :=
  (isVertexConnected_iff.mp h).1

@[simp]
theorem isVertexConnected_zero : G.IsVertexConnected 0 ↔ V(G).Nonempty :=
  SimpleGraph.isVertexConnected_zero.trans Set.nonempty_coe_sort

/-- A multigraph is `1`-vertex-connected exactly when it is connected and has at least two
actual vertices. In particular, a singleton with any number of loops is not 1-connected. -/
@[simp]
theorem isVertexConnected_one : G.IsVertexConnected 1 ↔ G.Connected ∧ V(G).Nontrivial := by
  rw [IsVertexConnected, Nat.cast_one, SimpleGraph.isVertexConnected_one,
    ← connected_iff_toSimpleGraph_connected, Set.nontrivial_coe_sort]

/-- A positive vertex-connectivity threshold implies native multigraph connectedness. -/
theorem IsVertexConnected.connected (hk : k ≠ 0) (h : G.IsVertexConnected k) :
    G.Connected :=
  (isVertexConnected_one.mp (SimpleGraph.IsVertexConnected.anti
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk) h)).1

/-- Vertex connectivity is antitone in its threshold. -/
@[gcongr]
theorem IsVertexConnected.anti (hkl : k ≤ l) (h : G.IsVertexConnected l) :
    G.IsVertexConnected k :=
  SimpleGraph.IsVertexConnected.anti (Nat.cast_le.mpr hkl) h

/-- Adding edges preserves local vertex reachability, with endpoints included into the larger
graph's actual vertex set. -/
theorem IsVertexReachable.mono (hGH : G ≤ H) {s t : V(G)}
    (h : G.IsVertexReachable k s t) :
    H.IsVertexReachable k ⟨s, hGH.vertexSet_mono s.property⟩
      ⟨t, hGH.vertexSet_mono t.property⟩ := by
  have hf (v : V(G)) : toSimpleGraphHomOfLE hGH v =
      ⟨v, hGH.vertexSet_mono v.property⟩ :=
    Subtype.ext (coe_toSimpleGraphHomOfLE_apply hGH v)
  simpa only [hf] using h.map (toSimpleGraphHomOfLE hGH) (fun _ _ he ↦
    Subtype.ext (by
      simpa only [coe_toSimpleGraphHomOfLE_apply] using congrArg Subtype.val he))

/-- Global vertex connectivity is monotone under graph inclusion with the same actual vertices.
Allowing additional isolated vertices would make this statement false. -/
theorem IsVertexConnected.mono (hGH : G ≤ H) (hV : V(G) = V(H))
    (h : G.IsVertexConnected k) : H.IsVertexConnected k := by
  rw [IsVertexConnected, SimpleGraph.isVertexConnected_def] at h ⊢
  refine ⟨?_, fun s t ↦ ?_⟩
  · simpa only [← hV] using h.1
  · have hs : (s : α) ∈ V(G) := hV.symm ▸ s.property
    have ht : (t : α) ∈ V(G) := hV.symm ▸ t.property
    exact IsVertexReachable.mono hGH (h.2 ⟨s, hs⟩ ⟨t, ht⟩)

/-- On a nonempty actual vertex set, the numerical invariant records exactly the thresholds at
which the multigraph is vertex-connected. No finiteness assumption is needed. -/
theorem isVertexConnected_iff_le_vertexConnectivity [Nonempty V(G)] (k : ℕ) :
    G.IsVertexConnected k ↔ k ≤ G.vertexConnectivity :=
  SimpleGraph.isVertexConnected_iff_le_vertexConnectivity k

/-- Vertex connectivity is monotone when edges are added without changing the actual vertices. -/
@[gcongr]
theorem vertexConnectivity_mono (hGH : G ≤ H) (hV : V(G) = V(H)) :
    G.vertexConnectivity ≤ H.vertexConnectivity := by
  rw [vertexConnectivity, vertexConnectivity, SimpleGraph.vertexConnectivity_def,
    SimpleGraph.vertexConnectivity_def]
  exact iSup_mono fun _ ↦ iSup_mono' fun hk ↦
    ⟨IsVertexConnected.mono hGH hV hk, le_rfl⟩

/-- A multigraph with finitely many actual vertices has finite vertex connectivity, even when
its ambient types or its actual edge set are infinite. -/
theorem vertexConnectivity_ne_top [Finite V(G)] : G.vertexConnectivity ≠ ⊤ :=
  SimpleGraph.vertexConnectivity_ne_top

/-- A multigraph on at most one actual vertex has vertex connectivity zero, independently of
its loops and edge multiplicities. -/
theorem vertexConnectivity_of_subsingleton [Subsingleton V(G)] : G.vertexConnectivity = 0 :=
  SimpleGraph.vertexConnectivity_of_subsingleton

/-- A connected multigraph on exactly two actual vertices has vertex connectivity one. -/
theorem vertexConnectivity_eq_one_of_connected_of_encard_eq_two (hconn : G.Connected)
    (hV : V(G).encard = 2) : G.vertexConnectivity = 1 := by
  have hnt : V(G).Nontrivial := Set.one_lt_encard_iff_nontrivial.mp (by rw [hV]; norm_num)
  let _ : Nonempty V(G) := Set.nonempty_coe_sort.mpr hconn.nonempty
  apply le_antisymm
  · have hu := G.toSimpleGraph.vertexConnectivity_le_card_sub_one
    norm_num [ENat.card_coe_set_eq, hV] at hu
    exact hu
  · have hconn' : G.IsVertexConnected 1 := isVertexConnected_one.mpr ⟨hconn, hnt⟩
    simpa only [ENat.natCast_one] using
      (isVertexConnected_iff_le_vertexConnectivity (G := G) 1).mp hconn'

/-- Two distinct vertices joined by a nonempty set of parallel edges have vertex connectivity
one, independently of the number of edges. -/
@[simp]
theorem vertexConnectivity_banana {u w : α} {F : Set β} (huw : u ≠ w) (hF : F.Nonempty) :
    (banana u w F).vertexConnectivity = 1 := by
  apply vertexConnectivity_eq_one_of_connected_of_encard_eq_two
  · exact componentCount_eq_one_iff.mp (componentCount_banana hF)
  · simpa only [vertexSet_banana] using Set.encard_pair huw

/-! ### Paths and cycles -/

/-- After deleting at most one point, every remaining vertex of a path is still joined to one of
the two ends of the path: the deleted point cannot lie both before and after it. -/
theorem Walk.IsPath.reachable_deleteVerts_or_reachable_deleteVerts {x y a : α}
    {p : G.Walk x y} (hp : p.IsPath) (hx : x ∈ V(G)) (ha : a ∈ p.support) {X : Set α}
    (hX : X.Subsingleton) (haX : a ∉ X) :
    (G.deleteVerts X).Reachable a x ∨ (G.deleteVerts X).Reachable a y := by
  classical
  have haV : a ∈ V(G) := p.support_subset_vertexSet hx a ha
  by_cases h : ∃ z ∈ (p.takeUntil a ha).support, z ∈ X
  · obtain ⟨z, hz, hzX⟩ := h
    refine .inr (reachable_deleteVerts_iff_exists_walk.mpr
      ⟨p.dropUntil a ha, haV, fun w hw hwX ↦ ?_⟩)
    -- The deleted point `w = z` would occur before `a` and strictly after it on the path.
    have hw' : w ∈ (p.dropUntil a ha).support.tail := by
      rw [← (p.dropUntil a ha).cons_tail_support] at hw
      exact (List.mem_cons.mp hw).resolve_left fun h ↦ haX (h ▸ hwX)
    have hnodup := (Walk.isPath_def p).mp hp
    rw [← p.takeUntil_append_dropUntil ha, Walk.support_append] at hnodup
    exact List.disjoint_of_nodup_append hnodup hz (hX hwX hzX ▸ hw')
  · refine .inl (reachable_deleteVerts_iff_exists_walk.mpr
      ⟨(p.takeUntil a ha).reverse, haV, fun z hz hzX ↦ h ⟨z, ?_, hzX⟩⟩)
    simpa only [Walk.support_reverse, List.mem_reverse] using hz

/-- The graph traced by a cycle has exactly as many actual vertices as the cycle has edges. -/
theorem Walk.IsCycle.encard_vertexSet_walkGraph {x : α} {c : G.Walk x x} (hc : c.IsCycle) :
    V(G.walkGraph c).encard = c.length := by
  classical
  cases c with
  | nil => exact absurd hc.length_pos (by simp)
  | cons e h q =>
    have hq : q.support.Nodup := by simpa using hc.support_tail_nodup
    have hV : V(G.walkGraph (.cons e h q)) = (q.support.toFinset : Set α) := by
      ext z
      simp only [Walk.vertexSet_walkGraph, Walk.support_cons, List.mem_cons, Set.mem_ofPred_eq,
        List.coe_toFinset, or_iff_right_iff_imp]
      rintro rfl
      exact q.end_mem_support
    rw [hV, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hq,
      Walk.length_support, Walk.length_cons]

/-- The graph traced by a cycle is `2`-vertex-connected exactly when the cycle has at least three
edges. A loop and two parallel edges trace cycles on fewer than three vertices. -/
theorem Walk.IsCycle.isVertexConnected_two_walkGraph_iff {x : α} {c : G.Walk x x}
    (hc : c.IsCycle) : (G.walkGraph c).IsVertexConnected 2 ↔ 3 ≤ c.length := by
  rw [isVertexConnected_iff, hc.encard_vertexSet_walkGraph]
  refine ⟨fun h ↦ by exact_mod_cast h.1, fun h3 ↦ ⟨by exact_mod_cast h3, ?_⟩⟩
  intro X hX u v hu hv huX hvX
  have hXs : X.Subsingleton :=
    Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp (by exact_mod_cast hX))
  cases c with
  | nil => exact absurd hc.length_pos (by simp)
  | @cons x y z e h q =>
    set K := G.walkGraph (.cons e h q)
    have hq : q.IsPath := by simpa [Walk.isPath_def] using hc.support_tail_nodup
    let qK : K.Walk y x := q.transfer hc.walkGraph_le fun f hf ↦
      (Walk.mem_edgeSet_walkGraph _ f).mpr (by simp [hf])
    have hqK : qK.IsPath := (Walk.isPath_transfer _ q _).mpr hq
    have hyK : y ∈ V(K) := by simp [K, q.start_mem_support]
    -- Every remaining vertex reaches one of the two ends `x` and `y` of the first edge.
    have key : ∀ w ∈ V(K), w ∉ X →
        (K.deleteVerts X).Reachable w y ∨ (K.deleteVerts X).Reachable w x := by
      intro w hw hwX
      have hw' : w ∈ qK.support := by
        simp only [K, Walk.vertexSet_walkGraph, Walk.support_cons, List.mem_cons,
          Set.mem_ofPred_eq] at hw
        rw [Walk.support_transfer]
        exact hw.elim (fun h ↦ h ▸ q.end_mem_support) id
      exact hqK.reachable_deleteVerts_or_reachable_deleteVerts hyK hw' hXs hwX
    -- If neither end of the first edge is deleted, that edge joins them.
    have hxy : ∀ {a b : α}, (K.deleteVerts X).Reachable a y → (K.deleteVerts X).Reachable b x →
        (K.deleteVerts X).Reachable y x := fun hay hbx ↦
      IsLink.reachable ((deleteVerts_isLink K X).mpr
        ⟨(Walk.walkGraph_isLink _ e y x).mpr ⟨h.symm, by simp⟩,
          (notMem_of_reachable_deleteVerts hay).2, (notMem_of_reachable_deleteVerts hbx).2⟩)
    rcases key u hu huX with hu' | hu' <;> rcases key v hv hvX with hv' | hv'
    · exact hu'.trans hv'.symm
    · exact hu'.trans ((hxy hu' hv').trans hv'.symm)
    · exact hu'.trans ((hxy hv' hu').symm.trans hv'.symm)
    · exact hu'.trans hv'.symm

/-- Local vertex reachability agrees with the simple-graph predicate on
`Graph.ofSimpleGraph`. -/
@[simp]
theorem isVertexReachable_ofSimpleGraph_iff (H : SimpleGraph α) (k : ℕ)
    (s t : V(Graph.ofSimpleGraph H)) :
    (Graph.ofSimpleGraph H).IsVertexReachable k s t ↔ H.IsVertexReachable k s t := by
  rw [isVertexReachable_iff, SimpleGraph.isVertexReachable_iff_exists_walk]
  constructor
  · intro h X hX hs ht
    obtain ⟨p, -, hp⟩ := reachable_deleteVerts_iff_exists_walk.mp (h hX hs ht)
    exact ⟨p.toSimpleGraph, by simpa only [Walk.support_toSimpleGraph] using hp⟩
  · intro h X hX hs ht
    obtain ⟨p, hp⟩ := h hX hs ht
    exact reachable_deleteVerts_iff_exists_walk.mpr
      ⟨p.toGraph, by simp, by simpa only [SimpleGraph.Walk.support_toGraph] using hp⟩

/-- The vertex-connectivity predicates agree with the simple-graph predicates on
`Graph.ofSimpleGraph`. -/
@[simp]
theorem isVertexConnected_ofSimpleGraph_iff (H : SimpleGraph α) (k : ℕ) :
    (Graph.ofSimpleGraph H).IsVertexConnected k ↔ H.IsVertexConnected k :=
  (toSimpleGraphOfSimpleGraphIso H).isVertexConnected_iff.symm

/-- Passing from a simple graph to a multigraph preserves numerical vertex connectivity,
including the empty graph. -/
@[simp]
theorem vertexConnectivity_ofSimpleGraph (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).vertexConnectivity = H.vertexConnectivity :=
  (toSimpleGraphOfSimpleGraphIso H).vertexConnectivity_eq.symm

end Graph

namespace SimpleGraph.Subgraph

variable {α : Type u} {H : SimpleGraph α} {S : H.Subgraph}

@[simp]
theorem isVertexConnected_toGraph_iff (k : ℕ) :
    S.toGraph.IsVertexConnected k ↔ S.coe.IsVertexConnected k :=
  S.toSimpleGraphToGraphIso.isVertexConnected_iff.symm

@[simp]
theorem vertexConnectivity_toGraph :
    S.toGraph.vertexConnectivity = S.coe.vertexConnectivity :=
  S.toSimpleGraphToGraphIso.vertexConnectivity_eq.symm

end SimpleGraph.Subgraph
