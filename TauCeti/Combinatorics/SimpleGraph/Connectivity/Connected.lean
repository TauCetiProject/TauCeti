/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectedness and connected components

A graph on a well-founded order in which every vertex other than a fixed root has a neighbour
below it is connected: well-founded induction walks every vertex down to the root. Numbering the
vertices of a diagram by `Fin n` so that every nonzero vertex has a neighbour with a smaller
number is what makes connectedness of the Dynkin diagrams, finite and affine alike, a short check.

Graphs with the same reachability relation have canonically equivalent connected components.
The equivalence does not change the vertex set of a component.
Every vertex of a connected component with at least two vertices has a neighbour inside it.
For a graph on a subset `s` of the vertices, the supports of distinct components have disjoint
images in `V`, and for the subgraph induced on `s` a neighbour in `s` of a vertex of a component
lies in the same component.
Deleting any vertex leaves each connected component not containing it as a single component.
The functions on the connected components are the functions on the vertices that are constant
along the edges; with finitely many components they number `Nat.card β` raised to the number of
components.

## Main results

* `SimpleGraph.Reachable.apply_eq_apply`: a function constant along the edges is constant along
  reachability.
* `SimpleGraph.Reachable.of_forall_adj_reachable`: reachability transfers from `G₁` to `G₂` when
  the ends of every edge of `G₁` are joined in `G₂`.
* `SimpleGraph.ConnectedComponent.funEquiv`: the functions on the connected components are the
  functions on the vertices that are constant along the edges.
* `SimpleGraph.natCard_subtype_forall_adj_eq`: with finitely many components, those functions
  number `Nat.card β` raised to the number of components.
* `SimpleGraph.natCard_connectedComponent_bot`: the graph without edges has one component for
  each vertex.
* `SimpleGraph.numComponents`: the number of components of the graph on all of `V` with a given
  edge set, and `SimpleGraph.numComponents_empty`: with no edges it is the number of vertices.
* `SimpleGraph.connected_of_exists_adj_lt`: a graph on a type with a well-founded `<`, in which
  every vertex other than `v₀` has an adjacent vertex below it, is connected.
* `SimpleGraph.ConnectedComponent.exists_adj_toSimpleGraph`: in a nontrivial connected component,
  every vertex is adjacent to another vertex of the component.
* `SimpleGraph.ConnectedComponent.mem_image_val_supp_of_adj`: a neighbour in `s` of a vertex of
  a component of the subgraph induced on `s` lies in that component.
* `SimpleGraph.ConnectedComponent.natCard_fiber_map_induce_compl_singleton_eq_one`: deleting a
  vertex leaves each other connected component intact.
* `SimpleGraph.connected_iff_forall_transGen_adj`: on at least two vertices, a graph is connected
  exactly when every vertex reaches every vertex, itself included, by a nonempty chain of edges.
* `SimpleGraph.natCard_connectedComponent_lt_of_adj`: on a finite vertex type, a graph with an
  edge has fewer components than vertices.
* `SimpleGraph.infinite_connectedComponent_of_infinite_compl_support`: a graph whose support has
  an infinite complement has infinitely many components.
* `SimpleGraph.numComponents_lt_natCard`: on a finite vertex type, a set of edges with a
  non-diagonal element gives fewer components than vertices.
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

/-- A `G`-neighbour in `s` of a vertex of a component `c` of the subgraph induced on `s` lies
in `c`. -/
theorem ConnectedComponent.mem_image_val_supp_of_adj {V : Type*} {G : SimpleGraph V} {s : Set V}
    {c : (G.induce s).ConnectedComponent} {u v : V} (hu : u ∈ Subtype.val '' c.supp)
    (huv : G.Adj u v) (hv : v ∈ s) : v ∈ Subtype.val '' c.supp := by
  obtain ⟨hus, rfl⟩ := mem_image_val_supp_iff.mp hu
  exact mem_image_val_supp_iff.mpr ⟨hv, ConnectedComponent.eq.mpr
    (Adj.reachable (G := G.induce s) (u := ⟨v, hv⟩) (v := ⟨u, hus⟩) huv.symm)⟩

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

/-- A function that is constant along the edges of a graph is constant along reachability. -/
theorem Reachable.apply_eq_apply {V β : Type*} {G : SimpleGraph V} {f : V → β}
    (hf : ∀ ⦃i j : V⦄, G.Adj i j → f i = f j) {i j : V} (h : G.Reachable i j) : f i = f j := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf hadj).trans ih

/-- If the ends of every edge of `G₁` are joined in `G₂`, then so are any two vertices joined in
`G₁`. -/
theorem Reachable.of_forall_adj_reachable {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : ∀ ⦃a b⦄, G₁.Adj a b → G₂.Reachable a b) {u v : V} (huv : G₁.Reachable u v) :
    G₂.Reachable u v := by
  rw [reachable_iff_reflTransGen] at huv ⊢
  exact Relation.ReflTransGen.lift' id
    (fun a b hab ↦ (reachable_iff_reflTransGen a b).mp (h hab)) _ _ huv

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

/-- The inverse of `ConnectedComponent.funEquiv` takes at the component of a vertex the value at
that vertex. -/
@[simp]
theorem ConnectedComponent.funEquiv_symm_apply_mk {V : Type*} (G : SimpleGraph V) {β : Type*}
    (f : {f : V → β // ∀ ⦃v w : V⦄, G.Adj v w → f v = f w}) (v : V) :
    (ConnectedComponent.funEquiv G β).symm f (G.connectedComponentMk v) = f.val v := (rfl)

/-- If a graph has finitely many connected components, the functions on its vertices that are
constant along its edges number `Nat.card β` raised to the number of components. -/
theorem natCard_subtype_forall_adj_eq {V : Type*} (G : SimpleGraph V) (β : Type*)
    [Finite G.ConnectedComponent] :
    Nat.card {f : V → β // ∀ ⦃v w : V⦄, G.Adj v w → f v = f w} =
      Nat.card β ^ Nat.card G.ConnectedComponent := by
  rw [← Nat.card_congr (ConnectedComponent.funEquiv G β), Nat.card_fun]

/-- The graph without edges has one connected component for each vertex. -/
theorem natCard_connectedComponent_bot {V : Type*} :
    Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V :=
  (Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
    ⟨fun _ _ h ↦ reachable_bot.mp (ConnectedComponent.exact h),
      fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩⟩)).symm

/-- Every connected component of a graph is the component of a vertex. -/
theorem connectedComponentMk_surjective {V : Type*} (G : SimpleGraph V) :
    Function.Surjective G.connectedComponentMk :=
  Quot.mk_surjective

/-- On a finite vertex type, a graph with an edge has fewer connected components than vertices. -/
theorem natCard_connectedComponent_lt_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {v w : V} (h : G.Adj v w) : Nat.card G.ConnectedComponent < Nat.card V := by
  cases nonempty_fintype V
  have := Fintype.ofFinite G.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective G.connectedComponentMk
    G.connectedComponentMk_surjective
    fun hinj ↦ h.ne (hinj (ConnectedComponent.connectedComponentMk_eq_of_adj h))

/-- A graph whose support has an infinite complement has infinitely many connected components,
because distinct vertices outside the support are not reachable from each other. -/
theorem infinite_connectedComponent_of_infinite_compl_support {V : Type*} (G : SimpleGraph V)
    (h : G.supportᶜ.Infinite) : Infinite G.ConnectedComponent := by
  have := h.to_subtype
  refine Infinite.of_injective (fun v : (G.supportᶜ : Set V) ↦ G.connectedComponentMk v)
    fun v w hvw ↦ Subtype.ext ?_
  by_contra hne
  exact absurd (mem_support_of_reachable hne (ConnectedComponent.exact hvw)) v.property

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

/-- On a finite vertex type, a set of edges with a non-diagonal element has fewer components
than there are vertices. -/
theorem numComponents_lt_natCard [Finite V] {A : Set (Sym2 V)} {e : Sym2 V} (he : e ∈ A)
    (hd : ¬e.IsDiag) : numComponents A < Nat.card V := by
  induction e using Sym2.ind with
  | mk v w =>
    rw [numComponents_def]
    exact natCard_connectedComponent_lt_of_adj ((fromEdgeSet_adj A).2 ⟨he, by simpa using hd⟩)

/-- On an infinite vertex type, a finite set of edges leaves infinitely many components, so
`numComponents A`, a `Nat.card`, is `0`. -/
@[simp]
theorem numComponents_eq_zero [Infinite V] {A : Set (Sym2 V)} (hA : A.Finite) :
    numComponents A = 0 := by
  have hS : (fromEdgeSet A).support.Finite := by
    rw [← finite_edgeSet_iff_finite_support, edgeSet_fromEdgeSet]
    exact hA.subset Set.sdiff_subset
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

end SimpleGraph
