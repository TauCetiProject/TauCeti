/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Set.Finite.Lattice

/-!
# Connectedness and connected components

A graph on a well-founded order in which every vertex other than a fixed root has a neighbour
below it is connected: well-founded induction walks every vertex down to the root. Numbering the
vertices of a diagram by `Fin n` so that every nonzero vertex has a neighbour with a smaller
number is what makes connectedness of the Dynkin diagrams, finite and affine alike, a short check.

Graphs with the same reachability relation have canonically equivalent connected components.
The equivalence does not change the vertex set of a component.
Every vertex of a connected component with at least two vertices has a neighbour inside it.
A graph homomorphism maps the support of a component into the support of its image, so an
injective one takes components with infinite support to components with infinite support.
For a graph on a subset `s` of the vertices, the supports of distinct components have disjoint
images in `V`, and for the subgraph induced on `s` a neighbour in `s` of a vertex of a component
lies in the same component. If no edge joins `s` to the rest of a larger set `t`, the components
of the subgraph induced on `t` that meet `s` are those of the subgraph induced on `s`. On a finite
vertex type these images are also given as finsets.
When there are at least two components, each misses some vertex of `s`.
In a preconnected graph, every set of vertices other than the empty set and the whole vertex set
has an edge leaving it.
Deleting any vertex leaves each connected component not containing it as a single component.
Removing finitely many edges from a graph with an infinite connected component leaves an infinite
component: a vertex of the old component is still joined to one of the finitely many endpoints of
the removed edges, or to the old base point.
The functions on the connected components are the functions on the vertices that are constant
along the edges; with finitely many components they number `Nat.card β` raised to the number of
components. If values are prescribed at some of the vertices, equal at vertices of the same
component, then only the components containing none of these vertices count.
A preconnected graph spanned by finitely many edges has finitely many vertices.
A preconnected graph with no edges has at most one vertex, so any two connected graphs without
edges are isomorphic; in a preconnected graph with an edge, a set containing all endpoints of
every edge contains every vertex.

## Main results

* `SimpleGraph.Reachable.apply_eq_apply`: a function constant along the edges is constant along
  reachability.
* `SimpleGraph.Reachable.imp_of_adj`: a predicate preserved along the edges is preserved along
  reachability.
* `SimpleGraph.reachable_iff_of_forall_adj_iff`: the vertices reachable from `v` depend only on
  the edges at those vertices.
* `SimpleGraph.Reachable.of_forall_adj_reachable`: reachability transfers from `G₁` to `G₂` when
  the ends of every edge of `G₁` are joined in `G₂`.
* `SimpleGraph.reachable_of_reachable_of_adj`: if every edge of `H` away from `x` is an edge of
  `K` and `u` is the only neighbour of `x` in `H`, another vertex joined to `x` in `H` is joined to
  `u` in `K`.
* `SimpleGraph.Preconnected.exists_adj_of_mem_of_notMem`: in a preconnected graph, a set
  containing one vertex and missing another has an edge leaving it.
* `SimpleGraph.Preconnected.supp_connectedComponentMk_sup_spanningCoe`: a nonempty
  preconnected graph forms a component of its union with a graph on a disjoint vertex set.
* `SimpleGraph.infinite_setOf_connected`: an infinite vertex type admits infinitely many
  connected graphs.
* `SimpleGraph.exists_supp_infinite_of_finite_edgeSet_sdiff`: removing finitely many edges from a
  graph with an infinite connected component, and adding any, leaves an infinite component.
* `SimpleGraph.ConnectedComponent.funEquiv`: the functions on the connected components are the
  functions on the vertices that are constant along the edges.
* `SimpleGraph.natCard_subtype_forall_adj_eq`: with finitely many components, those functions
  number `Nat.card β` raised to the number of components.
* `SimpleGraph.Iso.bijOn_supp`: a graph isomorphism restricts to bijections between the vertex sets
  of corresponding components.
* `SimpleGraph.exists_supp_eq_iff`: a set of vertices is the vertex set of a connected component
  exactly when it induces a connected subgraph and no edge leaves it.
* `SimpleGraph.exists_biUnion_supp_eq_iff`: a set of vertices is a union of supports of connected
  components exactly when no edge leaves it.
* `SimpleGraph.natCard_connectedComponent_bot`: the graph without edges has one component for
  each vertex.
* `SimpleGraph.natCard_subtype_forall_adj_eq_and_forall_apply_eq`: given values at some vertices,
  equal at vertices of the same component, the functions constant along the edges that take these
  values number `Nat.card β` raised to the number of components containing none of these vertices,
  if there are finitely many such components.
* `SimpleGraph.numComponents`: the number of components of the graph on all of `V` with a given
  edge set, and `SimpleGraph.numComponents_empty`: with no edges it is the number of vertices.
* `SimpleGraph.connected_of_exists_adj_lt`: a graph on a type with a well-founded `<`, in which
  every vertex other than `v₀` has an adjacent vertex below it, is connected.
* `SimpleGraph.ConnectedComponent.mem_supp_connectedComponentMk_iff`: the component of `v` consists
  of the vertices reachable from `v`.
* `SimpleGraph.ConnectedComponent.exists_adj_toSimpleGraph`: in a nontrivial connected component,
  every vertex is adjacent to another vertex of the component.
* `SimpleGraph.exists_mem_ne_reachable`: a finite set with an even number of points in the
  component of one of its points has another point in this component.
* `SimpleGraph.nontrivial_supp_connectedComponentMk_iff`: the component of a vertex is nontrivial
  exactly when the vertex lies in the support of the graph.
* `SimpleGraph.Dart.nontrivialComponent`: the component containing a dart, unchanged by reversal.
* `SimpleGraph.ConnectedComponent.infinite_supp_map`: an injective homomorphism maps a component
  with infinite support to a component with infinite support.
* `SimpleGraph.ConnectedComponent.sdiff_image_val_supp_nonempty_of_ne`: given distinct components
  of a graph on `s`, some vertex of `s` lies outside the first component.
* `SimpleGraph.ConnectedComponent.mem_image_val_supp_of_adj`: a neighbour in `s` of a vertex of
  a component of the subgraph induced on `s` lies in that component.
* `SimpleGraph.ConnectedComponent.mem_of_mem_image_val_supp_of_adj`: every edge of `G` leaving
  a connected component of `G − U` ends in `U`.
* `SimpleGraph.ConnectedComponent.image_val_supp_connectedComponentMk_induce_inclusion`: if no
  edge of `G` joins `s ⊆ t` to the rest of `t`, the component in `G[t]` of a vertex of `s` has the
  vertices of its component in `G[s]`.
* `SimpleGraph.ConnectedComponent.vertsFinset`: the vertices of a component of a graph on a
  subset `s` of a finite vertex type, as a finset of vertices of the ambient type, and
  `SimpleGraph.ConnectedComponent.not_adj_of_mem_vertsFinset`: for the subgraph induced on `s`,
  no vertex of `s` outside the component is adjacent to one inside it.
* `SimpleGraph.ConnectedComponent.natCard_fiber_map_induce_compl_singleton_eq_one`: deleting a
  vertex leaves each other connected component intact.
* `SimpleGraph.connected_iff_forall_transGen_adj`: on at least two vertices, a graph is connected
  exactly when every vertex reaches every vertex, itself included, by a nonempty chain of edges.
* `SimpleGraph.Preconnected.subsingleton_of_edgeSet_eq_empty`: a preconnected graph with no edges
  has at most one vertex.
* `SimpleGraph.finite_of_preconnected_fromEdgeSet`: a preconnected graph spanned by a finite edge
  set has finitely many vertices.
* `SimpleGraph.Preconnected.mem_of_forall_edge_endpoints_mem`: in a preconnected graph with an
  edge, every vertex lies in any set containing the endpoints of all edges.
* `SimpleGraph.nonempty_iso_of_edgeSet_eq_empty`: connected graphs without edges are isomorphic.
* `SimpleGraph.infinite_connectedComponent_of_infinite_compl_support`: a graph whose support has
  an infinite complement has infinitely many components.
* `SimpleGraph.numComponents_eq_zero`: on an infinite vertex type, a finite set of edges gives
  `numComponents A = 0`, because `Nat.card` of an infinite type is `0`.
-/

public section

namespace SimpleGraph

/-- Graphs on the same vertices with equal reachability have equivalent connected components,
with the equivalence preserving the component of each vertex. -/
def connectedComponentEquivOfReachableEq {V : Type*} (G : SimpleGraph V)
    {H : SimpleGraph V} (h : G.Reachable = H.Reachable) :
    G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := ConnectedComponent.lift H.connectedComponentMk fun _ _ p _ =>
    ConnectedComponent.sound (h ▸ p.reachable)
  invFun := ConnectedComponent.lift G.connectedComponentMk fun _ _ p _ =>
    ConnectedComponent.sound (h.symm ▸ p.reachable)
  left_inv c := c.ind fun _ => by simp
  right_inv c := c.ind fun _ => by simp

@[simp] theorem connectedComponentEquivOfReachableEq_mk {V : Type*} (G : SimpleGraph V)
    {H : SimpleGraph V} (h : G.Reachable = H.Reachable) (v : V) :
    G.connectedComponentEquivOfReachableEq h (G.connectedComponentMk v) =
      H.connectedComponentMk v := (rfl)

@[simp] theorem connectedComponentEquivOfReachableEq_symm_mk {V : Type*} (G : SimpleGraph V)
    {H : SimpleGraph V} (h : G.Reachable = H.Reachable) (v : V) :
    (G.connectedComponentEquivOfReachableEq h).symm (H.connectedComponentMk v) =
      G.connectedComponentMk v := (rfl)

/-- The equivalence of connected components between graphs with equal reachability does not change
the vertex set of a component. -/
@[simp] theorem supp_connectedComponentEquivOfReachableEq {V : Type*} (G : SimpleGraph V)
    {H : SimpleGraph V} (h : G.Reachable = H.Reachable) (C : G.ConnectedComponent) :
    (G.connectedComponentEquivOfReachableEq h C).supp = C.supp := by
  ext v
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
    ← connectedComponentEquivOfReachableEq_mk G h, Equiv.apply_eq_iff_eq]

/-- The inverse equivalence of connected components between graphs with equal reachability does not
change the vertex set of a component. -/
@[simp] theorem supp_connectedComponentEquivOfReachableEq_symm {V : Type*} (G : SimpleGraph V)
    {H : SimpleGraph V} (h : G.Reachable = H.Reachable) (D : H.ConnectedComponent) :
    ((G.connectedComponentEquivOfReachableEq h).symm D).supp = D.supp := by
  rw [← supp_connectedComponentEquivOfReachableEq G h, Equiv.apply_symm_apply]

/-- **No vertex of a nontrivial connected component is isolated in it.** In a connected component
with at least two vertices, every vertex is adjacent to another vertex of the component. -/
theorem ConnectedComponent.exists_adj_toSimpleGraph {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Nontrivial C] (i : C) : ∃ j, C.toSimpleGraph.Adj i j :=
  C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial i

/-- A vertex lies in the connected component of `v` exactly when it is reachable from `v`. -/
theorem ConnectedComponent.mem_supp_connectedComponentMk_iff {V : Type*} {G : SimpleGraph V}
    {v w : V} : w ∈ (G.connectedComponentMk v).supp ↔ G.Reachable v w := by
  rw [mem_supp_iff, ConnectedComponent.eq, reachable_comm]

open scoped Finset in
/-- A finite set with an even number of points in the connected component of one of its points `x`
has another point in this component. -/
theorem exists_mem_ne_reachable {V : Type*} {G : SimpleGraph V} [DecidableEq G.ConnectedComponent]
    {D : Finset V} {x : V} (hx : x ∈ D)
    (hD : Even #{y ∈ D | G.connectedComponentMk y = G.connectedComponentMk x}) :
    ∃ y ∈ D, y ≠ x ∧ G.Reachable x y := by
  have hpos : 0 < #{y ∈ D | G.connectedComponentMk y = G.connectedComponentMk x} :=
    Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hcard : 1 < #{y ∈ D | G.connectedComponentMk y = G.connectedComponentMk x} := by
    grind
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hcard x
  rw [Finset.mem_filter] at hy
  exact ⟨y, hy.1, hyx, (ConnectedComponent.exact hy.2).symm⟩

/-- The connected component of `v` has at least two vertices exactly when `v` has a neighbour. -/
@[simp]
theorem nontrivial_supp_connectedComponentMk_iff {V : Type*} {G : SimpleGraph V} {v : V} :
    (G.connectedComponentMk v).supp.Nontrivial ↔ v ∈ G.support := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦
    ⟨v, rfl, w, (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm, hw.ne⟩⟩
  have : Nontrivial (G.connectedComponentMk v) := h.coe_sort
  obtain ⟨w, hw⟩ := (G.connectedComponentMk v).exists_adj_toSimpleGraph ⟨v, rfl⟩
  exact ⟨w, (ConnectedComponent.toSimpleGraph_adj _ rfl w.property).mp hw⟩

section

variable {V : Type*} {G : SimpleGraph V}

/-- The nontrivial component containing a dart. -/
def Dart.nontrivialComponent (d : G.Dart) :
    {C : G.ConnectedComponent // C.supp.Nontrivial} :=
  ⟨G.connectedComponentMk d.fst, nontrivial_supp_connectedComponentMk_iff.mpr ⟨_, d.adj⟩⟩

@[simp]
theorem Dart.nontrivialComponent_val (d : G.Dart) :
    d.nontrivialComponent.val = G.connectedComponentMk d.fst := (rfl)

@[simp]
theorem Dart.nontrivialComponent_symm (d : G.Dart) :
    d.symm.nontrivialComponent = d.nontrivialComponent := by
  apply Subtype.ext
  exact ConnectedComponent.connectedComponentMk_eq_of_adj d.adj.symm

end

/-- A function that is constant along the edges of a graph is constant along reachability. -/
theorem Reachable.apply_eq_apply {V β : Type*} {G : SimpleGraph V} {f : V → β}
    (hf : ∀ ⦃i j : V⦄, G.Adj i j → f i = f j) {i j : V} (h : G.Reachable i j) : f i = f j := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf hadj).trans ih

/-- A predicate preserved along the edges of a graph is preserved along reachability. -/
theorem Reachable.imp_of_adj {V : Type*} {G : SimpleGraph V} {p : V → Prop}
    (hp : ∀ ⦃a b : V⦄, G.Adj a b → p a → p b) {u v : V} (h : G.Reachable u v) : p u → p v :=
  Eq.mp (h.apply_eq_apply (f := p) (fun _ _ hab ↦ propext ⟨hp hab, hp hab.symm⟩))

/-- If `G` and `H` have the same edges at each vertex reachable from `v` in `G`, then the same
vertices are reachable from `v` in both graphs. -/
theorem reachable_iff_of_forall_adj_iff {V : Type*} {G H : SimpleGraph V} {v : V}
    (h : ∀ x, G.Reachable v x → ∀ y, H.Adj x y ↔ G.Adj x y) (w : V) :
    H.Reachable v w ↔ G.Reachable v w := by
  refine ⟨fun hw ↦ hw.imp_of_adj (fun a b hab ha ↦ ha.trans ((h a ha b).1 hab).reachable) .rfl,
    fun hw ↦ ?_⟩
  exact (hw.imp_of_adj (p := fun x ↦ G.Reachable v x ∧ H.Reachable v x) (fun a b hab ha ↦
    ⟨ha.1.trans hab.reachable, ha.2.trans ((h a ha.1 b).2 hab).reachable⟩) ⟨.rfl, .rfl⟩).2

/-! ### Supports of components under graph homomorphisms -/

/-- A graph homomorphism maps the support of a connected component into the support of the
image component. -/
theorem ConnectedComponent.mapsTo_supp_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G →g G') (C : G.ConnectedComponent) : Set.MapsTo φ C.supp (C.map φ).supp := by
  rintro v rfl
  exact ConnectedComponent.map_mk φ v

/-- Under an injective graph homomorphism, the image of a connected component with infinite
support has infinite support. -/
theorem ConnectedComponent.infinite_supp_map {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} {φ : G →g G'} (hφ : Function.Injective φ) {C : G.ConnectedComponent}
    (hC : C.supp.Infinite) : (C.map φ).supp.Infinite :=
  Set.infinite_of_injOn_mapsTo hφ.injOn (C.mapsTo_supp_map φ) hC

/-- A graph isomorphism restricts to a bijection from the vertex set of each connected component
onto that of the corresponding component. -/
theorem Iso.bijOn_supp {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (C : G.ConnectedComponent) : Set.BijOn φ C.supp (φ.connectedComponentEquiv C).supp :=
  ⟨C.mapsTo_supp_map φ.toHom, φ.injective.injOn, fun w hw ↦
    ⟨φ.symm w, ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hw, φ.apply_symm_apply w⟩⟩

/-! ### Components of a graph on a subset -/

/-- A vertex lies in the image in `V` of the support of a component `c` of a graph on `s` exactly
when it lies in `s` and its component is `c`. -/
theorem ConnectedComponent.mem_image_val_supp_iff {V : Type*} {s : Set V} {H : SimpleGraph s}
    {c : H.ConnectedComponent} {v : V} :
    v ∈ Subtype.val '' c.supp ↔ ∃ h : v ∈ s, H.connectedComponentMk ⟨v, h⟩ = c := by
  simp [ConnectedComponent.mem_supp_iff]

/-- Two components of a graph on `s` whose supports have a common image in `V` are equal. -/
theorem ConnectedComponent.eq_of_mem_image_val_supp {V : Type*} {s : Set V} {H : SimpleGraph s}
    {c d : H.ConnectedComponent} {v : V} (hc : v ∈ Subtype.val '' c.supp)
    (hd : v ∈ Subtype.val '' d.supp) : c = d := by
  obtain ⟨_, rfl⟩ := mem_image_val_supp_iff.mp hc
  obtain ⟨_, rfl⟩ := mem_image_val_supp_iff.mp hd
  rfl

/-- Given distinct components `c` and `d` of a graph on `s`, some vertex of `s` lies outside `c`. -/
theorem ConnectedComponent.sdiff_image_val_supp_nonempty_of_ne {V : Type*} {s : Set V}
    {H : SimpleGraph s} {c d : H.ConnectedComponent} (h : c ≠ d) :
    (s \ Subtype.val '' c.supp).Nonempty := by
  obtain ⟨v, hv⟩ := d.nonempty_supp
  exact ⟨v, v.property, fun hc ↦ h (eq_of_mem_image_val_supp hc (Set.mem_image_of_mem _ hv))⟩

/-- A `G`-neighbour in `s` of a vertex of a component `c` of the subgraph induced on `s` lies
in `c`. -/
theorem ConnectedComponent.mem_image_val_supp_of_adj {V : Type*} {G : SimpleGraph V} {s : Set V}
    {c : (G.induce s).ConnectedComponent} {u v : V} (hu : u ∈ Subtype.val '' c.supp)
    (huv : G.Adj u v) (hv : v ∈ s) : v ∈ Subtype.val '' c.supp := by
  obtain ⟨hus, rfl⟩ := mem_image_val_supp_iff.mp hu
  exact mem_image_val_supp_iff.mpr ⟨hv, ConnectedComponent.eq.mpr
    (Adj.reachable (G := G.induce s) (u := ⟨v, hv⟩) (v := ⟨u, hus⟩) huv.symm)⟩

/-- An induced graph fails to be preconnected exactly when its vertices split into two
nonempty sets with no edge between them. -/
theorem not_preconnected_induce_iff_exists_split {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ¬(G.induce s).Preconnected ↔
      ∃ L R : Set V, L.Nonempty ∧ R.Nonempty ∧ s = L ∪ R ∧ Gᶜ.IsCompleteBetween L R := by
  constructor
  · intro hd
    rw [← subsingleton_connectedComponent_iff, not_subsingleton_iff_nontrivial] at hd
    obtain ⟨C, D, hCD⟩ := nontrivial_iff.mp hd
    let L := Subtype.val '' C.supp
    refine ⟨L, s \ L, C.nonempty_supp.image _,
      ConnectedComponent.sdiff_image_val_supp_nonempty_of_ne hCD, ?_, ?_⟩
    · have : L ⊆ s := Subtype.coe_image_subset _ _
      rw [Set.union_sdiff_self, Set.union_eq_self_of_subset_left this]
    · intro u hu v hv
      exact ⟨ne_of_mem_of_not_mem hu hv.2, fun ha ↦
        hv.2 (ConnectedComponent.mem_image_val_supp_of_adj hu ha hv.1)⟩
  · rintro ⟨L, R, ⟨x, hx⟩, ⟨y, hy⟩, rfl, hLR⟩ hp
    have hr := hp ⟨x, .inl hx⟩ ⟨y, .inr hy⟩
    apply Set.disjoint_right.mp hLR.disjoint hy
    exact hr.imp_of_adj (p := fun v ↦ v.val ∈ L)
      (fun _ v huv hu ↦ v.property.resolve_right fun hv ↦ (hLR hu hv).2 (induce_adj.mp huv)) hx

/-- Every edge of `G` leaving a connected component of `G − U` ends in `U`. -/
theorem ConnectedComponent.mem_of_mem_image_val_supp_of_adj {V : Type*} {G : SimpleGraph V}
    {U : Set V} {c : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent} {x y : V}
    (hx : x ∈ Subtype.val '' c.supp) (hy : y ∉ Subtype.val '' c.supp) (hxy : G.Adj x y) :
    y ∈ U := by
  by_contra hyU
  have hxU : x ∉ U := by
    obtain ⟨⟨_, hx'H⟩, _, rfl⟩ := hx
    simpa using hx'H
  exact hy (ConnectedComponent.mem_coe_supp_of_adj hx (by simpa using hyU)
    (by simpa [hxU, hyU] using hxy))

/-- Let `s ⊆ t` be sets of vertices such that every `G`-neighbour in `t` of a vertex of `s` lies in
`s`. Then a vertex of `s` reaches in `G[t]` exactly the vertices of `s` it reaches in `G[s]`. -/
theorem reachable_induce_inclusion_iff {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hst : s ⊆ t) (h : ∀ ⦃x y⦄, x ∈ s → y ∈ t → G.Adj x y → y ∈ s) {v : s} {w : t} :
    (G.induce t).Reachable (Set.inclusion hst v) w ↔
      ∃ hw : (w : V) ∈ s, (G.induce s).Reachable v ⟨w, hw⟩ := by
  refine ⟨fun hvw ↦ ?_, fun ⟨hw, hvw⟩ ↦ hvw.map (G.induceHomOfLE hst).toHom⟩
  -- Reaching a vertex within `G[s]` propagates along the edges of `G[t]`.
  exact hvw.imp_of_adj (p := fun b : t ↦ ∃ hb : (b : V) ∈ s, (G.induce s).Reachable v ⟨b, hb⟩)
    (fun a b hab ⟨ha, hva⟩ ↦ ⟨h ha b.property hab,
      hva.trans (Adj.reachable (G := G.induce s) (u := ⟨a, ha⟩) (v := ⟨b, _⟩) hab)⟩)
    ⟨v.property, .rfl⟩

/-- Let `s ⊆ t` be sets of vertices such that every `G`-neighbour in `t` of a vertex of `s` lies in
`s`. Then the component in `G[t]` of a vertex of `s` has the same vertices as its component in
`G[s]`. -/
theorem ConnectedComponent.image_val_supp_connectedComponentMk_induce_inclusion {V : Type*}
    {G : SimpleGraph V} {s t : Set V} (hst : s ⊆ t)
    (h : ∀ ⦃x y⦄, x ∈ s → y ∈ t → G.Adj x y → y ∈ s) (v : s) :
    Subtype.val '' ((G.induce t).connectedComponentMk (Set.inclusion hst v)).supp =
      Subtype.val '' ((G.induce s).connectedComponentMk v).supp := by
  ext x
  simp only [mem_image_val_supp_iff, ConnectedComponent.eq]
  constructor
  · rintro ⟨hxt, hxv⟩
    obtain ⟨hx, hvx⟩ := (reachable_induce_inclusion_iff hst h (w := ⟨x, hxt⟩)).mp hxv.symm
    exact ⟨hx, hvx.symm⟩
  · rintro ⟨hx, hxv⟩
    exact ⟨hst hx, ((reachable_induce_inclusion_iff hst h (w := ⟨x, hst hx⟩)).mpr
      ⟨hx, hxv.symm⟩).symm⟩

/-- The vertices of a component `c` of a graph on a subset `s` of a finite vertex type, as a finset
of vertices of `V`: the image in `V` of the support of `c`. -/
noncomputable def ConnectedComponent.vertsFinset {V : Type*} [Finite V] {s : Set V}
    {H : SimpleGraph s} (c : H.ConnectedComponent) : Finset V :=
  (Subtype.val '' c.supp).toFinite.toFinset

/-- A vertex lies in `c.vertsFinset` exactly when it lies in the image of the support of `c`. -/
@[simp]
theorem ConnectedComponent.mem_vertsFinset {V : Type*} [Finite V] {s : Set V} {H : SimpleGraph s}
    {c : H.ConnectedComponent} {v : V} : v ∈ c.vertsFinset ↔ v ∈ Subtype.val '' c.supp :=
  Set.Finite.mem_toFinset _

/-- As a set, `c.vertsFinset` is the image in `V` of the support of `c`. -/
@[simp]
theorem ConnectedComponent.coe_vertsFinset {V : Type*} [Finite V] {s : Set V} {H : SimpleGraph s}
    (c : H.ConnectedComponent) : (c.vertsFinset : Set V) = Subtype.val '' c.supp :=
  Set.Finite.coe_toFinset _

/-- The vertices of a component of a graph on `s` lie in `s`. -/
theorem ConnectedComponent.coe_vertsFinset_subset {V : Type*} [Finite V] {s : Set V}
    {H : SimpleGraph s} (c : H.ConnectedComponent) : (c.vertsFinset : Set V) ⊆ s := by
  rw [coe_vertsFinset]
  exact Subtype.coe_image_subset _ _

/-- The vertices of a component of a graph on a finset `s` lie in `s`, as an inclusion of
finsets. -/
theorem ConnectedComponent.vertsFinset_subset {V : Type*} [Finite V] {s : Finset V}
    {H : SimpleGraph (s : Set V)} (c : H.ConnectedComponent) : c.vertsFinset ⊆ s :=
  Finset.coe_subset.mp c.coe_vertsFinset_subset

/-- The number of vertices in `c.vertsFinset` is the size of the support of `c`. -/
theorem ConnectedComponent.card_vertsFinset {V : Type*} [Finite V] {s : Set V}
    {H : SimpleGraph s} (c : H.ConnectedComponent) : c.vertsFinset.card = c.supp.ncard := by
  rw [← Set.ncard_coe_finset, coe_vertsFinset,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- A vertex of `s` outside a component `c` of the subgraph induced on `s` has no `G`-neighbour
in `c`. -/
theorem ConnectedComponent.not_adj_of_mem_vertsFinset {V : Type*} [Finite V] {G : SimpleGraph V}
    {s : Set V} {c : (G.induce s).ConnectedComponent} {v w : V} (hv : v ∈ s)
    (hvc : v ∉ c.vertsFinset) (hw : w ∈ c.vertsFinset) : ¬G.Adj v w := fun hvw ↦
  hvc (mem_vertsFinset.mpr (mem_image_val_supp_of_adj (mem_vertsFinset.mp hw) hvw.symm hv))

/-! ### Components after deleting a vertex -/

/-- Deleting a vertex leaves every other connected component intact: exactly one component of the
graph with `v` deleted maps onto each component not containing `v`. -/
theorem ConnectedComponent.natCard_fiber_map_induce_compl_singleton_eq_one
    {V : Type*} {G : SimpleGraph V} {v : V} {C : G.ConnectedComponent}
    (hC : C ≠ G.connectedComponentMk v) :
    Nat.card {D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent //
      D.map (Embedding.induce ({v}ᶜ : Set V)).toHom = C} = 1 := by
  classical
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · constructor
    intro D E
    obtain ⟨x, hxD⟩ := D.val.exists_rep
    obtain ⟨y, hyE⟩ := E.val.exists_rep
    have hxC : G.connectedComponentMk (x : V) = C :=
      (ConnectedComponent.map_mk (Embedding.induce ({v}ᶜ : Set V)).toHom x).symm.trans
        ((congrArg (ConnectedComponent.map
          (Embedding.induce ({v}ᶜ : Set V)).toHom) hxD).trans D.property)
    have hyC : G.connectedComponentMk (y : V) = C :=
      (ConnectedComponent.map_mk (Embedding.induce ({v}ᶜ : Set V)).toHom y).symm.trans
        ((congrArg (ConnectedComponent.map
          (Embedding.induce ({v}ᶜ : Set V)).toHom) hyE).trans E.property)
    obtain ⟨p⟩ := ConnectedComponent.exact (hxC.trans hyC.symm)
    have hvp : v ∉ p.support := by
      intro hv
      have hxv : G.connectedComponentMk (x : V) = G.connectedComponentMk v :=
        ConnectedComponent.sound (p.takeUntil v hv).reachable
      exact hC (hxC.symm.trans hxv)
    have hxy : (G.induce ({v}ᶜ : Set V)).Reachable x y :=
      (p.induce ({v}ᶜ : Set V) fun z hz ↦
        Set.mem_compl_singleton_iff.mpr fun hzv ↦ hvp (hzv ▸ hz)).reachable
    apply Subtype.ext
    exact hxD.symm.trans ((ConnectedComponent.sound hxy).trans hyE)
  · obtain ⟨x, hxC⟩ := C.exists_rep
    have hxv : x ≠ v := by
      intro h
      subst x
      exact hC hxC.symm
    let x' : ↑({v}ᶜ : Set V) := ⟨x, Set.mem_compl_singleton_iff.mpr hxv⟩
    refine ⟨⟨(G.induce ({v}ᶜ : Set V)).connectedComponentMk x', ?_⟩⟩
    rw [ConnectedComponent.map_mk]
    exact hxC

/-- If the ends of every edge of `G₁` are joined in `G₂`, then so are any two vertices joined in
`G₁`. -/
theorem Reachable.of_forall_adj_reachable {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : ∀ ⦃a b⦄, G₁.Adj a b → G₂.Reachable a b) {u v : V} (huv : G₁.Reachable u v) :
    G₂.Reachable u v := by
  rw [reachable_iff_reflTransGen] at huv ⊢
  exact Relation.ReflTransGen.lift' id
    (fun a b hab ↦ (reachable_iff_reflTransGen a b).mp (h hab)) _ _ huv

/-- In a preconnected graph, a set of vertices that contains one vertex and misses another has a
vertex with a neighbour outside it. -/
theorem Preconnected.exists_adj_of_mem_of_notMem {V : Type*} {G : SimpleGraph V}
    (hG : G.Preconnected) {s : Set V} {a b : V} (ha : a ∈ s) (hb : b ∉ s) :
    ∃ v ∈ s, ∃ w ∉ s, G.Adj v w := by
  obtain ⟨p⟩ := hG a b
  obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart s ha hb
  exact ⟨d.fst, hd, d.snd, hd', d.adj⟩

/-- In the union of a preconnected graph on `s` and a graph on a disjoint vertex set,
the component of any vertex of `s` has vertex set `s`. -/
theorem Preconnected.supp_connectedComponentMk_sup_spanningCoe {V : Type*} {s t : Set V}
    {G : SimpleGraph s} (hG : G.Preconnected) (H : SimpleGraph t) (h : Disjoint s t)
    {v : V} (hv : v ∈ s) :
    ((G.spanningCoe ⊔ H.spanningCoe).connectedComponentMk v).supp = s := by
  ext w
  rw [ConnectedComponent.mem_supp_connectedComponentMk_iff]
  constructor
  · intro hr
    refine hr.imp_of_adj (p := (· ∈ s)) (fun x y hxy hx ↦ ?_) hv
    rw [sup_adj] at hxy
    rcases hxy with hGxy | hHxy
    · exact Subgraph.mem_of_adj_spanningCoe G hGxy.symm
    · exact (Set.disjoint_left.mp h hx (Subgraph.mem_of_adj_spanningCoe H hHxy)).elim
  · intro hw
    apply Reachable.mono le_sup_left
    simpa only [Embedding.coe_toHom, Embedding.spanningCoe, Embedding.map_apply,
      Function.Embedding.subtype_apply] using
      (hG ⟨v, hv⟩ ⟨w, hw⟩).map (Embedding.spanningCoe G).toHom

/-- If every edge of `G` at a vertex outside `W` is an edge of `H`, then a vertex joined in `G` to
a vertex of `W` is joined in `H` to a vertex of `W`, possibly a different one: the walk in `G` runs
in `H` until it first enters `W`. -/
theorem Reachable.exists_mem_reachable_of_adj {V : Type*} {G H : SimpleGraph V} {W : Set V}
    (hW : ∀ ⦃x y⦄, G.Adj x y → x ∉ W → H.Adj x y) {v w : V} (h : G.Reachable v w)
    (hw : w ∈ W) : ∃ w' ∈ W, H.Reachable v w' := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨_, hw, .rfl⟩
  | @cons x _ _ hxy _ ih =>
    by_cases hx : x ∈ W
    · exact ⟨x, hx, .rfl⟩
    · obtain ⟨w', hw', hw'H⟩ := ih hw
      exact ⟨w', hw', (hW hxy hx).reachable.trans hw'H⟩

/-- If every edge of `H` away from `x` is an edge of `K`, and `u` is the only neighbour of `x` in
`H`, then a vertex `y ≠ x` joined to `x` in `H` is joined to `u` in `K`: the walk in `H` runs in
`K` until it reaches `x`, and its last step into `x` leaves from `u`. -/
theorem reachable_of_reachable_of_adj {V : Type*} {H K : SimpleGraph V} {x u y : V}
    (hHK : ∀ v w, H.Adj v w → v ≠ x → w ≠ x → K.Adj v w) (hx : ∀ v, H.Adj v x → v = u)
    (hy : y ≠ x) (h : H.Reachable y x) : K.Reachable y u := by
  suffices H' : ∀ {a b : V}, H.Walk a b → b = x → a ≠ x → K.Reachable a u from
    H' h.some rfl hy
  intro a b p
  induction p with
  | nil => exact fun h₁ h₂ ↦ absurd h₁ h₂
  | @cons a b _ hab _ ih =>
    intro hc ha
    by_cases hb : b = x
    · subst hb
      obtain rfl := hx a hab
      exact Reachable.refl _
    · exact (hHK a b hab ha hb).reachable.trans (ih hc hb)

/-- **Finitely many edges do not matter for an infinite component.** If `G` has an infinite
connected component and all but finitely many edges of `G` are edges of `H`, then `H` has an
infinite connected component. -/
theorem exists_supp_infinite_of_finite_edgeSet_sdiff {V : Type*} {G H : SimpleGraph V}
    (hGH : (G.edgeSet \ H.edgeSet).Finite)
    (hG : ∃ u, (G.connectedComponentMk u).supp.Infinite) :
    ∃ u, (H.connectedComponentMk u).supp.Infinite := by
  classical
  obtain ⟨u, hu⟩ := hG
  -- `W` is `u` together with the endpoints of the finitely many edges of `G` missing from `H`.
  let W : Set V := insert u (⋃ e ∈ G.edgeSet \ H.edgeSet, (e.toFinset : Set V))
  have hWfin : W.Finite := (hGH.biUnion fun e _ => e.toFinset.finite_toSet).insert u
  have hW : ∀ ⦃x y⦄, G.Adj x y → x ∉ W → H.Adj x y := fun x y hxy hx => by
    by_contra hH
    exact hx <| Set.mem_insert_of_mem u <| Set.mem_biUnion (x := s(x, y)) ⟨hxy, hH⟩ <|
      Sym2.mem_toFinset.2 (Sym2.mem_mk_left x y)
  -- Every vertex of the component of `u` in `G` lies in the component in `H` of a vertex of `W`.
  have hsub : (G.connectedComponentMk u).supp ⊆ ⋃ w ∈ W, (H.connectedComponentMk w).supp := by
    intro v hv
    obtain ⟨w, hw, hvw⟩ := (ConnectedComponent.mem_supp_connectedComponentMk_iff.1 hv).symm
      |>.exists_mem_reachable_of_adj hW (Set.mem_insert u _)
    exact Set.mem_biUnion hw (ConnectedComponent.mem_supp_connectedComponentMk_iff.2 hvw.symm)
  by_contra! h
  exact hu <| (hWfin.biUnion fun w _ => h w).subset hsub

/-- The functions on the connected components of a graph are the functions on its vertices that
are constant along its edges. -/
def ConnectedComponent.funEquiv {V : Type*} (G : SimpleGraph V) (β : Type*) :
    (G.ConnectedComponent → β) ≃ {f : V → β // ∀ ⦃v w : V⦄, G.Adj v w → f v = f w} where
  toFun g := ⟨fun v ↦ g (G.connectedComponentMk v), fun _ _ h ↦
    congrArg g (ConnectedComponent.connectedComponentMk_eq_of_adj h)⟩
  invFun f := ConnectedComponent.lift f.val fun _ _ p _ ↦ p.reachable.apply_eq_apply f.property
  left_inv _ := funext fun c ↦ c.ind fun _ ↦ rfl
  right_inv _ := rfl

/-- `ConnectedComponent.funEquiv` evaluates a function on components at the component of a
vertex. -/
@[simp]
theorem ConnectedComponent.funEquiv_apply_coe {V : Type*} (G : SimpleGraph V) {β : Type*}
    (g : G.ConnectedComponent → β) (v : V) :
    (ConnectedComponent.funEquiv G β g).val v = g (G.connectedComponentMk v) := (rfl)

/-- **Counting the extensions that are constant along the edges.** Prescribe a value `o x` at the
vertex `i x` of a graph for each `x`, the same value at any two of these vertices joined by a walk,
and suppose that only finitely many connected components contain none of these vertices. The
functions on all vertices that are constant along the edges and have the prescribed values number
`Nat.card β` raised to the number of those components. For an infinite `β` both sides are `1` when
there is no such component and `0`, the value of `Nat.card` on infinite types, when there is one. -/
theorem natCard_subtype_forall_adj_eq_and_forall_apply_eq {V ι β : Type*} (G : SimpleGraph V)
    (i : ι → V) {o : ι → β}
    [Finite {C : G.ConnectedComponent // ∀ x, G.connectedComponentMk (i x) ≠ C}]
    (ho : ∀ ⦃x y⦄, G.Reachable (i x) (i y) → o x = o y) :
    Nat.card {f : V → β // (∀ ⦃v w : V⦄, G.Adj v w → f v = f w) ∧ ∀ x, f (i x) = o x} =
      Nat.card β ^
        Nat.card {C : G.ConnectedComponent // ∀ x, G.connectedComponentMk (i x) ≠ C} := by
  classical
  have hC (C : {C : G.ConnectedComponent // ¬∀ x, G.connectedComponentMk (i x) ≠ C}) :
      ∃ x, G.connectedComponentMk (i x) = C.val := not_forall_not.mp C.property
  choose x hx using hC
  rw [← Nat.card_fun]
  -- A function constant along the edges is a function on the components, and its prescribed values
  -- are those on the components that contain some `i x`.
  let e := ConnectedComponent.funEquiv G β
  refine Nat.card_congr (((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (e.subtypeEquiv fun g ↦ ?_).symm).trans
    ((Equiv.subtypePreimage (fun C ↦ ¬∀ x, G.connectedComponentMk (i x) ≠ C) (o ∘ x)).trans
      (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ not_not) (.refl β))))
  simp only [e, ConnectedComponent.funEquiv_apply_coe]
  refine ⟨fun h y ↦ ?_, fun h ↦ funext fun C ↦ ?_⟩
  · have hy : ¬∀ x, G.connectedComponentMk (i x) ≠ G.connectedComponentMk (i y) :=
      fun hy ↦ hy y rfl
    exact (congrFun h ⟨_, hy⟩).trans (ho (ConnectedComponent.exact (hx ⟨_, hy⟩)))
  · rw [Function.comp_apply, Function.comp_apply, ← hx C, h]

/-- The inverse of `ConnectedComponent.funEquiv` takes at the component of a vertex the value at
that vertex. -/
@[simp]
theorem ConnectedComponent.funEquiv_symm_apply_mk {V : Type*} (G : SimpleGraph V) {β : Type*}
    (f : {f : V → β // ∀ ⦃v w : V⦄, G.Adj v w → f v = f w}) (v : V) :
    (ConnectedComponent.funEquiv G β).symm f (G.connectedComponentMk v) = f.val v := (rfl)

/-- A set of vertices is the vertex set of a connected component exactly when it induces a connected
subgraph and no edge leaves it. -/
theorem exists_supp_eq_iff {V : Type*} {G : SimpleGraph V} {s : Set V} :
    (∃ C : G.ConnectedComponent, C.supp = s) ↔
      (G.induce s).Connected ∧ ∀ ⦃v w : V⦄, G.Adj v w → v ∈ s → w ∈ s := by
  refine ⟨?_, fun ⟨hconn, hadj⟩ ↦ ?_⟩
  · rintro ⟨C, rfl⟩
    exact ⟨C.maximal_connected_induce_supp.prop, fun _ _ h hv ↦ C.mem_supp_of_adj_mem_supp hv h⟩
  · obtain ⟨v, hv⟩ := hconn.nonempty
    refine ⟨G.connectedComponentMk v, Set.Subset.antisymm (fun w hw ↦ ?_) fun w hw ↦ ?_⟩
    · exact (ConnectedComponent.mem_supp_connectedComponentMk_iff.1 hw).imp_of_adj hadj hv
    · exact ConnectedComponent.mem_supp_connectedComponentMk_iff.2
        ((hconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩).map (Embedding.induce s).toHom)

/-- **Unions of connected components are the sets closed under adjacency.** -/
theorem exists_biUnion_supp_eq_iff {V : Type*} {G : SimpleGraph V} {A : Set V} :
    (∃ 𝒞 : Set G.ConnectedComponent, ⋃ C ∈ 𝒞, C.supp = A) ↔
      ∀ ⦃v w : V⦄, G.Adj v w → v ∈ A → w ∈ A := by
  refine ⟨?_, fun h ↦ ⟨G.connectedComponentMk '' A, Set.ext fun w ↦ ?_⟩⟩
  · rintro ⟨𝒞, rfl⟩ v w hvw hv
    simp only [Set.mem_iUnion, exists_prop] at hv ⊢
    obtain ⟨C, hC, hvC⟩ := hv
    exact ⟨C, hC, C.mem_supp_of_adj_mem_supp hvC hvw⟩
  · simp only [Set.mem_iUnion, exists_prop, Set.exists_mem_image,
      ConnectedComponent.mem_supp_connectedComponentMk_iff]
    exact ⟨fun ⟨_, hv, hvw⟩ ↦ hvw.imp_of_adj h hv, fun hw ↦ ⟨w, hw, .rfl⟩⟩

/-- If a graph has finitely many connected components, the functions on its vertices that are
constant along its edges number `Nat.card β` raised to the number of components. -/
theorem natCard_subtype_forall_adj_eq {V : Type*} (G : SimpleGraph V) (β : Type*)
    [Finite G.ConnectedComponent] :
    Nat.card {f : V → β // ∀ ⦃v w : V⦄, G.Adj v w → f v = f w} =
      Nat.card β ^ Nat.card G.ConnectedComponent := by
  simpa using G.natCard_subtype_forall_adj_eq_and_forall_apply_eq (Empty.elim : Empty → V)
    (o := (Empty.elim : Empty → β)) (by simp)

/-- The graph without edges has one connected component for each vertex. -/
theorem natCard_connectedComponent_bot {V : Type*} :
    Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V :=
  (Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
    ⟨fun _ _ h ↦ reachable_bot.mp (ConnectedComponent.exact h),
      fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩⟩)).symm

/-- A graph whose support has an infinite complement has infinitely many connected components,
because distinct vertices outside the support are not reachable from each other. -/
theorem infinite_connectedComponent_of_infinite_compl_support {V : Type*} (G : SimpleGraph V)
    (h : G.supportᶜ.Infinite) : Infinite G.ConnectedComponent := by
  have := h.to_subtype
  refine Infinite.of_injective (fun v : (G.supportᶜ : Set V) ↦ G.connectedComponentMk v)
    fun v w hvw ↦ Subtype.ext ?_
  by_contra hne
  exact absurd (mem_support_of_reachable hne (ConnectedComponent.exact hvw))
    ((Set.mem_compl_iff G.support (v : V)).mp v.property)

/-- On an infinite vertex type there are infinitely many connected graphs. -/
theorem infinite_setOf_connected {V : Type*} [Infinite V] :
    {G : SimpleGraph V | G.Connected}.Infinite := by
  intro h
  -- Every disconnected graph is the complement of a connected graph.
  apply h.infinite_compl
  refine (h.image compl).subset fun G hG ↦ ?_
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hG
  exact ⟨Gᶜ, Set.mem_ofPred.mpr (G.connected_or_connected_compl.resolve_left hG), compl_compl G⟩

section NumComponents

variable {V : Type*}

/-- The number of connected components of the graph on all of `V` with edge set `A`. Isolated
vertices count, so `numComponents ∅` is the number of vertices. The argument is a set of
`Sym2 V`, not a graph, because the subsets of `Sym2 V` are the edge sets of the cycle matroid;
`fromEdgeSet` ignores the diagonal elements of `A`. -/
noncomputable def numComponents (A : Set (Sym2 V)) : ℕ :=
  Nat.card (fromEdgeSet A).ConnectedComponent

/-- `numComponents A` is the number of components of `fromEdgeSet A`. -/
theorem numComponents_def (A : Set (Sym2 V)) :
    numComponents A = Nat.card (fromEdgeSet A).ConnectedComponent := (rfl)

/-- With no edges, every vertex is its own component. -/
@[simp]
theorem numComponents_empty : numComponents (∅ : Set (Sym2 V)) = Nat.card V := by
  rw [numComponents, fromEdgeSet_empty, natCard_connectedComponent_bot]

/-- On an infinite vertex type, a finite set of edges leaves infinitely many components, so
`numComponents A`, a `Nat.card`, is `0`. -/
@[simp]
theorem numComponents_eq_zero [Infinite V] {A : Set (Sym2 V)} (hA : A.Finite) :
    numComponents A = 0 := by
  have hS : (fromEdgeSet A).support.Finite := by
    rw [← finite_edgeSet_iff_finite_support, edgeSet_fromEdgeSet]
    exact hA.sdiff
  have := (fromEdgeSet A).infinite_connectedComponent_of_infinite_compl_support hS.infinite_compl
  rw [numComponents_def, Nat.card_eq_zero_of_infinite]

/-- The number of components is invariant under a relabelling of the vertices. -/
theorem numComponents_image_map {W : Type*} (e : V ≃ W) (A : Set (Sym2 V)) :
    numComponents (Sym2.map e '' A) = numComponents A := by
  have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  let φ : fromEdgeSet A ≃g fromEdgeSet (Sym2.map e '' A) :=
    { toEquiv := e
      map_rel_iff' := by
        intro v w
        simp only [fromEdgeSet_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
          ← Sym2.map_mk, hinj.mem_set_image] }
  exact (Nat.card_congr φ.connectedComponentEquiv).symm

end NumComponents

section

variable {V : Type*} [LT V] [WellFoundedLT V] {G : SimpleGraph V}

/-- **A graph on a well-founded order in which every vertex other than `v₀` has a neighbour below
it is connected.** Every vertex reaches `v₀` by descending along such neighbours. -/
theorem connected_of_exists_adj_lt (v₀ : V) (h : ∀ v ≠ v₀, ∃ w < v, G.Adj w v) :
    G.Connected := by
  refine (connected_iff_exists_forall_reachable G).2 ⟨v₀, fun v ↦ ?_⟩
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases eq_or_ne v v₀ with rfl | hv
    · rfl
    · obtain ⟨w, hwv, hadj⟩ := h v hv
      exact (ih w hwv).trans hadj.reachable

end

/-- **Connectedness through nonempty chains of edges.** On a vertex type with at least two
elements, a graph is connected exactly when every vertex reaches every vertex, itself included,
by a nonempty chain of edges. In a connected graph a vertex reaches itself through any neighbour,
which exists because there is a second vertex. -/
theorem connected_iff_forall_transGen_adj {V : Type*} [Nontrivial V] {G : SimpleGraph V} :
    G.Connected ↔ ∀ u v, Relation.TransGen G.Adj u v := by
  refine ⟨fun h u v ↦ ?_, fun h ↦ (connected_iff G).2
    ⟨fun u v ↦ (reachable_iff_reflTransGen u v).2 (h u v).to_reflTransGen, inferInstance⟩⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.1
    ((reachable_iff_reflTransGen u v).1 (h.preconnected u v)) with rfl | huv
  · obtain ⟨w, hvw⟩ := h.preconnected.exists_adj_of_nontrivial v
    exact .head hvw (.single hvw.symm)
  · exact huv


/-- A preconnected graph with no edges has at most one vertex. -/
theorem Preconnected.subsingleton_of_edgeSet_eq_empty {V : Type*} {G : SimpleGraph V}
    (hG : G.Preconnected) (h : G.edgeSet = ∅) : Subsingleton V := by
  obtain rfl := edgeSet_eq_empty.1 h
  exact preconnected_bot_iff_subsingleton.1 hG

/-- A preconnected graph spanned by a finite edge set has finitely many vertices. -/
theorem finite_of_preconnected_fromEdgeSet {V : Type*} {A : Set (Sym2 V)} (hA : A.Finite)
    (h : (fromEdgeSet A).Preconnected) : Finite V :=
  h.finite_edgeSet_iff_finite.1 (by
    rw [edgeSet_fromEdgeSet]
    exact hA.sdiff)

/-- In a preconnected graph with an edge, if every edge has all its endpoints in `S`, then every
vertex lies in `S`. -/
theorem Preconnected.mem_of_forall_edge_endpoints_mem {V : Type*} {G : SimpleGraph V}
    (hG : G.Preconnected) (hE : G.edgeSet.Nonempty) {S : Set V}
    (hS : ∀ e : G.edgeSet, ∀ x ∈ (e : Sym2 V), x ∈ S) (x : V) : x ∈ S := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.inductionOn with
  | mk a b =>
  have : Nontrivial V := nontrivial_of_ne a b (G.ne_of_adj he)
  obtain ⟨y, hy⟩ := hG.exists_adj_of_nontrivial x
  exact hS ⟨s(x, y), hy⟩ x (Sym2.mem_mk_left x y)

/-- Connected graphs without edges are isomorphic. -/
theorem nonempty_iso_of_edgeSet_eq_empty {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (h : G.edgeSet = ∅) (h' : H.edgeSet = ∅) :
    Nonempty (G ≃g H) := by
  have := hG.preconnected.subsingleton_of_edgeSet_eq_empty h
  have := hH.preconnected.subsingleton_of_edgeSet_eq_empty h'
  let e : V ≃ W :=
    equivOfSubsingletonOfSubsingleton (fun _ => hH.nonempty.some) (fun _ => hG.nonempty.some)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  obtain rfl := edgeSet_eq_empty.1 h
  obtain rfl := edgeSet_eq_empty.1 h'
  intro a b
  simp [bot_adj]

end SimpleGraph
