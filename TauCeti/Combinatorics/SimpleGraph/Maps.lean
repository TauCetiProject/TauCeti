/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Pulling simple graphs back and pushing them forward

Pulling a simple graph back along a map `f : V → W` forgets everything outside the window
`Set.range f`, and pushing the result forward again recovers the intersection of the graph with
the complete graph supported on that window (`SimpleGraph.map_comap_eq_inf`). Since pushing
forward along an embedding is injective, for an embedding prescribing a pullback is therefore the
same as prescribing that intersection — a condition on an induced subgraph turned into a condition
on edges.

The window of a graph on `ℕ` spanned by the first `n` labels is the pullback along `Fin.val`; it
is how a graph on an infinite label set is read as a finite sample. A graph is also recorded by
its Boolean adjacency array. The automorphism group `G ≃g G` acts on the edges of `G` by
`SimpleGraph.Iso.mapEdgeSet` and on its darts by `SimpleGraph.Hom.mapDart`. When `G` has finitely
many edges, an injective endomorphism of `G` reflects adjacency, so a bijective one is an
automorphism (`SimpleGraph.Hom.isoOfBijective`).

## Main definitions

* `SimpleGraph.restrictFin` — the initial `n`-label window of a graph on `ℕ`;
* `SimpleGraph.adjArray` — the Boolean adjacency array of a graph;
* `SimpleGraph.Hom.isoOfBijective` — a bijective endomorphism of a graph with finitely many edges,
  as an automorphism;
* `SimpleGraph.Iso.compl` — a graph isomorphism as an isomorphism of the complements;
* `SimpleGraph.Iso.dartEquiv` — the bijection of darts induced by a graph isomorphism;
* `SimpleGraph.Iso.deleteEdges` — a graph isomorphism as an isomorphism between the graphs with a
  set of edges and its image deleted;
* `SimpleGraph.Iso.instMulActionEdgeSet` — the action of `G ≃g G` on `G.edgeSet`, with
  `SimpleGraph.Iso.smul_eq_mapEdgeSet` evaluating it;
* `SimpleGraph.Iso.instMulActionDart` — the action of `G ≃g G` on `G.Dart`, with
  `SimpleGraph.Iso.smul_dart_eq_mapDart` evaluating it.

## Main results

* `SimpleGraph.comap_eq_iff_inf_map_top` — prescribing a pullback along an embedding is
  prescribing the intersection with the window;
* `SimpleGraph.commonNeighbors_comap`: the common neighbours in a pullback are the preimage of
  the common neighbours in the graph;
* `SimpleGraph.map_sup` — pushing forward along any map commutes with joins;
* `SimpleGraph.induce_compl` — inducing on a set of vertices commutes with complements;
* `SimpleGraph.induce_eq_bot_of_subsingleton` — the subgraph induced on a set with at most one
  vertex is the empty graph.
* `SimpleGraph.comap_compl`: pulling back along an injective map commutes with complements;
* `SimpleGraph.compl_comap_compl_adj`: adjacency in `(Gᶜ.comap f)ᶜ`, the graph that replaces
  each vertex of `G` by a clique on its fibre;
* `SimpleGraph.isIsolated_comap_iff`: along a surjective map, a vertex of the pullback is isolated
  exactly when its image is;
* `SimpleGraph.deleteIncidenceSet_comap`: erasing the edges at a vertex commutes with pulling back
  along an injective map;
* `SimpleGraph.restrictFin_adj` — two labels are joined in a window exactly when they are joined
  in the graph;
* `SimpleGraph.comap_restrictFin_castLE` — a window of a longer window is the shorter window;
* `SimpleGraph.adjArray_injective` — a graph is determined by its adjacency array;
* `SimpleGraph.Iso.bijOn_edgeSet` — a graph isomorphism maps the edges of one graph bijectively
  onto the edges of the other;
* `SimpleGraph.Hom.mapDart_symm` — a graph homomorphism commutes with reversing a dart;
* `SimpleGraph.Hom.mapDart_injective` — an injective graph homomorphism acts injectively on darts;
* `SimpleGraph.Hom.mapDart_id`, `SimpleGraph.Hom.mapDart_comp` — mapping darts is functorial;
* `SimpleGraph.Iso.symm_mapDart_mapDart`, `SimpleGraph.Iso.comp_symm_mapDart` — mapping darts
  along an isomorphism is inverted by its inverse and compatible with composition;
* `SimpleGraph.Hom.map_adj_iff_of_injective` — an injective endomorphism of a graph with finitely
  many edges reflects adjacency;
* `SimpleGraph.Embedding.isoInduceRange_apply` — evaluating `isoInduceRange` at a vertex gives the
  corresponding range subtype vertex;
* `SimpleGraph.Embedding.isoInduceImage` — the graph induced on a subset is isomorphic to the
  graph induced on its image under an embedding;
* `SimpleGraph.Iso.card_filter_dart_fst_apply` — automorphisms preserve the number of darts at a
  vertex with an automorphism-invariant property;
* `SimpleGraph.Iso.nonempty_iso_of_iso_induce_compl_singleton` — two graphs are isomorphic once
  their vertex-deleted subgraphs at a common vertex `v` are isomorphic by an isomorphism matching
  the neighbours of `v`;
* `SimpleGraph.nonempty_iso_of_forall_iso` — a graph is isomorphic to `G` once every relabelled
  copy of it on another vertex type is;
* `SimpleGraph.nonempty_iso_of_edgeSet_eq_singleton`,
  `SimpleGraph.nonempty_iso_of_ncard_edgeSet_eq_one` — any two graphs on the same vertex type
  with exactly one edge each are isomorphic;
* `SimpleGraph.nonempty_iso_of_edgeSet_eq_pair` — any two graphs on the same vertex type whose
  edges are two distinct edges at a common vertex are isomorphic;
* `SimpleGraph.induce_spanningCoe_sup_eq_left` — adding a graph to one spanned by a graph on `s` and
  restricting back to `s` recovers the graph exactly when no edge is added inside `s`;
  `SimpleGraph.induce_spanningCoe_sup_of_disjoint` is the case of graphs on disjoint vertex sets;
* `SimpleGraph.iSup_spanningCoe_induce_eq_iff` — a graph is the union of the graphs induced on a
  family of vertex sets exactly when each edge lies inside one of these sets;
* `SimpleGraph.iSup_spanningCoe_adj_iff`, `SimpleGraph.induce_iSup_spanningCoe` — the union of a
  family of graphs on pairwise disjoint vertex sets agrees on each of these sets with the graph
  given there;
* `SimpleGraph.neighborSet_spanningCoe_sup_edge`, `SimpleGraph.induce_spanningCoe_sup_edge` —
  adding an edge `ℓu` to a graph spanned by a graph on a set `s` not containing `ℓ` makes `u` the
  only neighbour of `ℓ`, and restricting back to `s` recovers the graph;
* `SimpleGraph.spanningCoe_induce_sup_edge` — deleting a vertex `ℓ` whose only neighbour is `u`
  and adding it back at `u` recovers the graph.
-/

public section

namespace SimpleGraph

variable {V W : Type*}

/-- A pullback along an embedding is prescribed exactly by prescribing the intersection of the
graph with the window seen by the embedding. -/
theorem comap_eq_iff_inf_map_top (f : V ↪ W) (G : SimpleGraph W) (H : SimpleGraph V) :
    G.comap ⇑f = H ↔ G ⊓ (⊤ : SimpleGraph V).map ⇑f = H.map ⇑f := by
  rw [← (map_injective f).eq_iff, G.map_comap_eq_inf f]

/-- The common neighbours of `v` and `w` in `G.comap f` are the preimage under `f` of the common
neighbours of `f v` and `f w` in `G`. -/
theorem commonNeighbors_comap (G : SimpleGraph W) (f : V → W) (v w : V) :
    (G.comap f).commonNeighbors v w = f ⁻¹' G.commonNeighbors (f v) (f w) :=
  rfl

/-- Pushing a graph forward along any map commutes with joins: an edge of the image of `G ⊔ H`
is the image of an edge of `G` or of an edge of `H`. -/
@[simp]
theorem map_sup (f : V → W) (G H : SimpleGraph V) : (G ⊔ H).map f = G.map f ⊔ H.map f := by
  ext
  grind

/-- Pulling a graph back along an injective map commutes with taking complements. -/
@[simp]
theorem comap_compl (G : SimpleGraph W) {f : V → W} (hf : f.Injective) :
    Gᶜ.comap f = (G.comap f)ᶜ := by
  ext
  simp [hf.ne_iff]

/-- Inducing on a set of vertices commutes with taking complements. -/
@[simp]
theorem induce_compl (G : SimpleGraph V) (s : Set V) : Gᶜ.induce s = (G.induce s)ᶜ :=
  comap_compl G Subtype.val_injective

/-- The subgraph induced on a set with at most one vertex is the empty graph. -/
theorem induce_eq_bot_of_subsingleton (G : SimpleGraph V) {s : Set V} (hs : s.Subsingleton) :
    G.induce s = ⊥ :=
  have := hs.coe_sort
  Subsingleton.elim _ _

/-- Two vertices of `(Gᶜ.comap f)ᶜ` are adjacent exactly when they are distinct and their images
are equal or adjacent in `G`: this graph replaces each vertex of `G` by a clique on its fibre.
This lemma has a higher priority than `SimpleGraph.compl_adj`, so that `simp` reaches this
form. -/
@[simp high]
theorem compl_comap_compl_adj (G : SimpleGraph W) {f : V → W} {a b : V} :
    (Gᶜ.comap f)ᶜ.Adj a b ↔ a ≠ b ∧ (f a = f b ∨ G.Adj (f a) (f b)) := by
  simp only [compl_adj, comap_adj, not_and_not_right, imp_iff_not_or, not_not]

/-- A vertex of the pullback of `G` along a surjective map `f` is isolated exactly when its image
is isolated in `G`. -/
@[simp]
theorem isIsolated_comap_iff (G : SimpleGraph W) {f : V → W} (hf : f.Surjective) {v : V} :
    (G.comap f).IsIsolated v ↔ G.IsIsolated (f v) := by
  simp only [IsIsolated, comap_adj, hf.forall]

/-- Erasing the edges at `v` commutes with pulling back along an injective map `f`, which carries
`v` to `f v`. -/
theorem deleteIncidenceSet_comap (G : SimpleGraph W) {f : V → W} (hf : f.Injective) (v : V) :
    (G.comap f).deleteIncidenceSet v = (G.deleteIncidenceSet (f v)).comap f := by
  ext a b
  simp [deleteIncidenceSet_adj, hf.ne_iff]

/-- The window of a graph on `ℕ` spanned by the first `n` labels. -/
def restrictFin (G : SimpleGraph ℕ) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.comap (fun i => (i : ℕ)) G

/-- Two labels are joined in a window exactly when they are joined in the graph. -/
@[simp]
theorem restrictFin_adj {n : ℕ} (G : SimpleGraph ℕ) (a b : Fin n) :
    (G.restrictFin n).Adj a b ↔ G.Adj a b := Iff.rfl

/-- Pulling a window back along a map into its labels is pulling the graph back along the
composite labels. -/
theorem comap_restrictFin {α : Type*} {n : ℕ} (G : SimpleGraph ℕ) (f : α → Fin n) :
    SimpleGraph.comap f (G.restrictFin n) = SimpleGraph.comap (fun i => (f i : ℕ)) G := by
  ext; simp

/-- The first of two consecutive windows of a window is the window. -/
@[simp]
theorem comap_restrictFin_castAdd (G : SimpleGraph ℕ) (k l : ℕ) :
    SimpleGraph.comap (Fin.castAdd l) (G.restrictFin (k + l)) = G.restrictFin k := by
  ext; simp

/-- The second of two consecutive windows of a window is the window at the offset. -/
@[simp]
theorem comap_restrictFin_natAdd (G : SimpleGraph ℕ) (k l : ℕ) :
    SimpleGraph.comap (Fin.natAdd k) (G.restrictFin (k + l))
      = SimpleGraph.comap (fun i : Fin l => k + (i : ℕ)) G := by
  rw [comap_restrictFin]; simp

/-- Pulling back along the coercion of finite labels is taking the window. -/
@[simp]
theorem comap_val (G : SimpleGraph ℕ) (n : ℕ) :
    SimpleGraph.comap (fun i : Fin n => (i : ℕ)) G = G.restrictFin n := by
  ext; simp

/-- A window of a longer window is the shorter window: pulling the length-`n` window back along
the inclusion of `Fin m` in `Fin n` is the length-`m` window. -/
@[simp]
theorem comap_restrictFin_castLE {m n : ℕ} (G : SimpleGraph ℕ) (h : m ≤ n) :
    SimpleGraph.comap (Fin.castLE h) (G.restrictFin n) = G.restrictFin m := by
  ext; simp

open Classical in
/-- The adjacency array of a graph: `true` exactly on edges. -/
noncomputable def adjArray (G : SimpleGraph V) : V × V → Bool :=
  fun p => decide (G.Adj p.1 p.2)

open Classical in
/-- The adjacency array is `true` exactly on edges. -/
@[simp]
theorem adjArray_apply (G : SimpleGraph V) (i j : V) :
    G.adjArray (i, j) = decide (G.Adj i j) :=
  (rfl)

/-- A graph is determined by its adjacency array. -/
theorem adjArray_injective :
    Function.Injective (adjArray : SimpleGraph V → V × V → Bool) := fun G G' h => by
  ext i j
  simpa only [adjArray_apply, decide_eq_decide] using congrFun h (i, j)

namespace Hom

/-- A graph homomorphism commutes with reversing a dart. -/
theorem mapDart_symm {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (d : G.Dart) :
    f.mapDart d.symm = (f.mapDart d).symm := by
  ext <;> simp

/-- An injective graph homomorphism acts injectively on darts. -/
theorem mapDart_injective {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) : Function.Injective f.mapDart := fun _ _ h =>
  Dart.ext _ _ (hf.prodMap hf (by simpa only [Hom.mapDart_apply] using congrArg Dart.toProd h))

/-- Mapping the dart from a vertex to a neighbor gives the dart to the mapped neighbor. -/
theorem mapDart_dartOfNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (v : V) (w : G.neighborSet v) :
    f.mapDart (G.dartOfNeighborSet v w) = H.dartOfNeighborSet (f v) (f.mapNeighborSet v w) := by
  apply Dart.ext
  simp only [Hom.mapDart_apply, dartOfNeighborSet_toProd, Hom.mapNeighborSet_coe, Prod.map_apply]

/-- The identity homomorphism fixes every dart. -/
theorem mapDart_id {G : SimpleGraph V} (d : G.Dart) : (Hom.id : G →g G).mapDart d = d :=
  (rfl)

/-- Mapping a dart along a composite homomorphism maps it along each factor in turn. -/
theorem mapDart_comp {X : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {I : SimpleGraph X}
    (g : H →g I) (f : G →g H) (d : G.Dart) :
    (g.comp f).mapDart d = g.mapDart (f.mapDart d) :=
  (rfl)

/-- An injective endomorphism of a graph with finitely many edges reflects adjacency. -/
@[simp]
theorem map_adj_iff_of_injective {G : SimpleGraph V} [Finite G.edgeSet] (f : G →g G)
    (hf : Function.Injective f) {u v : V} : G.Adj (f u) (f v) ↔ G.Adj u v := by
  refine ⟨fun h => ?_, f.map_adj⟩
  -- `f` maps the finite edge set injectively into itself, so every edge is an image.
  obtain ⟨e, he⟩ := Finite.injective_iff_surjective.mp (mapEdgeSet.injective f hf)
    ⟨s(f u, f v), h⟩
  have hev : (e : Sym2 V) = s(u, v) :=
    Sym2.map.injective hf (by simpa using congrArg Subtype.val he)
  simpa [hev] using e.property

/-- A bijective endomorphism of a graph with finitely many edges, as an automorphism. -/
noncomputable def isoOfBijective {G : SimpleGraph V} [Finite G.edgeSet] (f : G →g G)
    (hf : Function.Bijective f) : G ≃g G :=
  .ofBijective f hf fun _ _ => f.map_adj_iff_of_injective hf.injective

/-- The automorphism `f.isoOfBijective hf` acts on vertices as `f`. -/
@[simp, grind =]
theorem coe_isoOfBijective {G : SimpleGraph V} [Finite G.edgeSet] (f : G →g G)
    (hf : Function.Bijective f) : ⇑(f.isoOfBijective hf) = f :=
  (rfl)

/-- The automorphism `f.isoOfBijective hf` maps a vertex `x` to `f x`. -/
@[grind =]
theorem isoOfBijective_apply {G : SimpleGraph V} [Finite G.edgeSet] (f : G →g G)
    (hf : Function.Bijective f) (x : V) : f.isoOfBijective hf x = f x :=
  (rfl)

end Hom

namespace Embedding

/-- Evaluating `SimpleGraph.Embedding.isoInduceRange` at a vertex `v` gives the range subtype
vertex `⟨f v, ⟨v, rfl⟩⟩`. -/
@[simp]
theorem isoInduceRange_apply {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (v : V) :
    f.isoInduceRange v = ⟨f v, ⟨v, rfl⟩⟩ :=
  Equiv.ofInjective_apply f f.injective v

/-- The inclusion of an induced graph sends each vertex to its underlying vertex. -/
theorem coe_induce {G : SimpleGraph V} {s : Set V} :
    ⇑(Embedding.induce (G := G) s) = Subtype.val :=
  (rfl)

/-- The range of the inclusion of an induced graph is its defining set. -/
@[simp]
theorem range_induce {G : SimpleGraph V} {s : Set V} :
    Set.range (Embedding.induce (G := G) s) = s := by
  rw [coe_induce, Subtype.range_coe]

/-- A graph embedding identifies the graph induced on a set with the graph induced on its image.
The target vertex type is the subtype of the set image `f '' s`. -/
noncomputable def isoInduceImage {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (s : Set V) : G.induce s ≃g H.induce (f '' s) where
  toEquiv := Equiv.Set.image f s f.injective
  map_rel_iff' := by
    intro u v
    simpa only [induce_adj, Equiv.Set.image_apply] using
      (f.map_adj_iff (v := (u : V)) (w := (v : V)))

/-- On underlying vertices, the induced image isomorphism applies the original embedding. -/
@[simp]
theorem isoInduceImage_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {s : Set V} (v : s) : (f.isoInduceImage s v).val = f v := by
  unfold isoInduceImage
  exact congrArg Subtype.val (Equiv.Set.image_apply f s f.injective v)

/-- Applying the embedding to the inverse image of a vertex recovers that vertex. -/
@[simp]
theorem apply_isoInduceImage_symm {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {s : Set V} (w : f '' s) : f ((f.isoInduceImage s).symm w).val = w.val := by
  rw [← isoInduceImage_apply_val, RelIso.apply_symm_apply]

end Embedding

namespace Iso

/-- Relabelling the dart from a vertex to a neighbor gives the dart to the relabelled neighbor. -/
theorem mapDart_dartOfNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (w : G.neighborSet v) :
    e.toHom.mapDart (G.dartOfNeighborSet v w) = H.dartOfNeighborSet (e v) (e.mapNeighborSet v w) :=
  calc
    _ = H.dartOfNeighborSet (e.toHom v) (e.toHom.mapNeighborSet v w) :=
      e.toHom.mapDart_dartOfNeighborSet v w
    _ = _ := congrArg (H.dartOfNeighborSet (e v)) (by
      apply Subtype.ext
      simp only [Hom.mapNeighborSet_coe, Iso.mapNeighborSet_apply_coe, Embedding.coe_toHom,
        RelIso.coe_toRelEmbedding])

/-- Mapping a dart along a graph isomorphism and then along its inverse recovers the dart. -/
theorem symm_mapDart_mapDart {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    e.symm.toHom.mapDart (e.toHom.mapDart d) = d := by
  rw [← Hom.mapDart_comp, e.symm_toHom_comp_toHom]
  exact Hom.mapDart_id d

/-- The bijection of darts induced by an isomorphism of simple graphs. -/
def dartEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun := e.toHom.mapDart
  invFun := e.symm.toHom.mapDart
  left_inv := e.symm_mapDart_mapDart
  right_inv := e.symm.symm_mapDart_mapDart

@[simp]
theorem dartEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    e.dartEquiv d = e.toHom.mapDart d :=
  (rfl)

@[simp]
theorem dartEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e.dartEquiv.symm = e.symm.dartEquiv :=
  (rfl)

@[simp]
theorem dartEquiv_refl {G : SimpleGraph V} : (Iso.refl : G ≃g G).dartEquiv = Equiv.refl _ :=
  Equiv.ext fun d ↦ by
    have h : (Iso.refl : G ≃g G).toHom = Hom.id := by
      ext v
      simp
    rw [dartEquiv_apply, h, Hom.mapDart_id, Equiv.refl_apply]

@[simp]
theorem dartEquiv_comp {X : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {I : SimpleGraph X}
    (e : G ≃g H) (f : H ≃g I) : (f.comp e).dartEquiv = e.dartEquiv.trans f.dartEquiv :=
  Equiv.ext fun d ↦ by
    have h : (f.comp e).toHom = f.toHom.comp e.toHom := by
      ext v
      simp
    rw [dartEquiv_apply, h, Hom.mapDart_comp, Equiv.trans_apply, dartEquiv_apply, dartEquiv_apply]

/-- The tail of the image of a dart under an isomorphism. -/
theorem fst_dartEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (e.dartEquiv d).fst = e d.fst := by
  simp

/-- The bijection of darts induced by an isomorphism commutes with reversing darts. -/
@[simp]
theorem permCongr_dartReversal {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e.dartEquiv.permCongr G.dartReversal = H.dartReversal :=
  (Equiv.permCongr_eq_iff_semiconj _).2 fun d ↦ by
    simp only [dartEquiv_apply, dartReversal_apply, Hom.mapDart_symm]

/-- Mapping a dart along the inverse of a composite isomorphism maps it along the inverse of each
factor in turn. -/
theorem comp_symm_mapDart {X : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {I : SimpleGraph X} (e : G ≃g H) (f : H ≃g I) (d : I.Dart) :
    (f.comp e).symm.toHom.mapDart d = e.symm.toHom.mapDart (f.symm.toHom.mapDart d) := by
  have h : (f.comp e).symm.toHom = e.symm.toHom.comp f.symm.toHom := by
    ext v
    simp
  rw [h]
  exact Hom.mapDart_comp _ _ d

/-- The underlying unordered pair of the image of an edge under a graph isomorphism. -/
theorem coe_mapEdgeSet {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') (e : G.edgeSet) :
    ((φ.mapEdgeSet e : G'.edgeSet) : Sym2 W) = Sym2.map φ e :=
  (rfl)

/-- The underlying unordered pair of the image of an edge under the inverse of a graph
isomorphism. -/
theorem coe_mapEdgeSet_symm {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (e : G'.edgeSet) : ((φ.mapEdgeSet.symm e : G.edgeSet) : Sym2 V) = Sym2.map φ.symm e :=
  (rfl)

/-- The isomorphism of complete graphs induced by an equivalence of vertex types is that
equivalence. -/
@[simp]
theorem coe_completeGraph (f : V ≃ W) : ⇑(Iso.completeGraph f) = f :=
  (rfl)

/-- A graph isomorphism is also an isomorphism of the complements. -/
protected def compl {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : G ≃g G') : Gᶜ ≃g G'ᶜ where
  toEquiv := ψ.toEquiv
  map_rel_iff' := and_congr ψ.injective.ne_iff (not_congr ψ.map_adj_iff)

@[simp]
theorem compl_apply {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : G ≃g G') (v : V) :
    ψ.compl v = ψ v :=
  (rfl)

@[simp]
theorem compl_symm {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : G ≃g G') :
    ψ.compl.symm = ψ.symm.compl :=
  (rfl)

/-- A graph isomorphism `φ` maps the edges of `G` bijectively onto the edges of `G'` by
`Sym2.map φ`. -/
theorem bijOn_edgeSet {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    Set.BijOn (Sym2.map φ) G.edgeSet G'.edgeSet :=
  ⟨fun _ he => φ.map_mem_edgeSet_iff.2 he, (Sym2.map.injective φ.injective).injOn,
    fun e he => ⟨Sym2.map φ.symm e, φ.symm.map_mem_edgeSet_iff.2 he, by simp [Sym2.map_map]⟩⟩

/-- A graph isomorphism `φ` restricts to an isomorphism between the graph obtained from `G` by
deleting a set `s` of edges and the graph obtained from `G'` by deleting the image of `s`. -/
protected def deleteEdges {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (s : Set (Sym2 V)) : G.deleteEdges s ≃g G'.deleteEdges (Sym2.map φ '' s) where
  toEquiv := φ.toEquiv
  map_rel_iff' {a b} := by
    simp [φ.map_adj_iff, ← Sym2.map_mk, (Sym2.map.injective φ.injective).mem_set_image]

@[simp]
theorem deleteEdges_apply {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (s : Set (Sym2 V)) (v : V) : φ.deleteEdges s v = φ v :=
  (rfl)

@[simp]
theorem deleteEdges_symm_apply {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (s : Set (Sym2 V)) (w : W) : (φ.deleteEdges s).symm w = φ.symm w :=
  (rfl)

variable {G : SimpleGraph V}

/-- An automorphism of `G` moves its edges by `SimpleGraph.Iso.mapEdgeSet`. -/
instance instSMulEdgeSet : SMul (G ≃g G) G.edgeSet :=
  ⟨fun φ e => φ.mapEdgeSet e⟩

/-- An automorphism acts on an edge by `SimpleGraph.Iso.mapEdgeSet`. -/
@[simp]
theorem smul_eq_mapEdgeSet (φ : G ≃g G) (e : G.edgeSet) : φ • e = φ.mapEdgeSet e :=
  (rfl)

/-- The underlying unordered pair of the image of an edge under an automorphism. -/
theorem coe_smul_edgeSet (φ : G ≃g G) (e : G.edgeSet) :
    ((φ • e : G.edgeSet) : Sym2 V) = Sym2.map φ e :=
  (rfl)

/-- The automorphism group of `G` acts on its edges by `SimpleGraph.Iso.mapEdgeSet`. -/
instance instMulActionEdgeSet : MulAction (G ≃g G) G.edgeSet where
  one_smul e := Subtype.ext <| by simp only [coe_smul_edgeSet, RelIso.coe_one, Sym2.map_id, id]
  mul_smul φ ψ e := Subtype.ext <| by simp only [coe_smul_edgeSet, RelIso.coe_mul, Sym2.map_map]

/-- The action of the automorphism group on the edges is through graph automorphisms. -/
theorem exists_smul_eq_mapEdgeSet (φ : G ≃g G) : ∃ ψ : G ≃g G, ∀ e, φ • e = ψ.mapEdgeSet e :=
  ⟨φ, fun _ => rfl⟩

/-- A homomorphism `τ : Γ →* (G ≃g G)` makes `Γ` act on the edges of `G` through graph
automorphisms, by `MulAction.compHom`. -/
theorem exists_compHom_smul_eq_mapEdgeSet {Γ : Type*} [Monoid Γ] (τ : Γ →* (G ≃g G)) :
    letI := MulAction.compHom G.edgeSet τ
    ∀ g : Γ, ∃ φ : G ≃g G, ∀ e, g • e = φ.mapEdgeSet e :=
  fun g => ⟨τ g, fun _ => rfl⟩

/-- An automorphism of `G` moves its darts by `SimpleGraph.Hom.mapDart`. -/
instance instSMulDart : SMul (G ≃g G) G.Dart :=
  ⟨fun φ d => φ.toHom.mapDart d⟩

/-- An automorphism acts on a dart by `SimpleGraph.Hom.mapDart`. -/
theorem smul_dart_eq_mapDart (φ : G ≃g G) (d : G.Dart) : φ • d = φ.toHom.mapDart d :=
  (rfl)

/-- The tail of the image of a dart under an automorphism. -/
@[simp]
theorem fst_smul_dart (φ : G ≃g G) (d : G.Dart) : (φ • d).fst = φ d.fst :=
  (rfl)

/-- The head of the image of a dart under an automorphism. -/
@[simp]
theorem snd_smul_dart (φ : G ≃g G) (d : G.Dart) : (φ • d).snd = φ d.snd :=
  (rfl)

/-- Automorphisms commute with reversing a dart. -/
@[simp]
theorem symm_smul_dart (φ : G ≃g G) (d : G.Dart) : (φ • d).symm = φ • d.symm :=
  (rfl)

/-- The edge of the image of a dart under an automorphism is the image of its edge. -/
@[simp]
theorem edge_smul_dart (φ : G ≃g G) (d : G.Dart) : (φ • d).edge = Sym2.map φ d.edge :=
  (rfl)

/-- The automorphism group of `G` acts on its darts by `SimpleGraph.Hom.mapDart`. -/
instance instMulActionDart : MulAction (G ≃g G) G.Dart where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

open Finset in
/-- For a property of darts invariant under automorphisms, the number of darts with that property
starting at a vertex is unchanged when an automorphism moves the vertex. -/
theorem card_filter_dart_fst_apply [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (P : G.Dart → Prop) [DecidablePred P] (hP : ∀ (φ : G ≃g G) d, P (φ • d) ↔ P d)
    (φ : G ≃g G) (x : V) :
    #{d : G.Dart | d.fst = φ x ∧ P d} = #{d : G.Dart | d.fst = x ∧ P d} := by
  refine (card_equiv (MulAction.toPerm φ) fun d => ?_).symm
  simp [hP]

/-- If an isomorphism `ψ` between the vertex-deleted subgraphs of `G` and `H` at the same vertex
`v` matches the neighbours of `v`, that is each vertex `x ≠ v` is adjacent to `v` in `G` exactly
when `ψ x` is adjacent to `v` in `H`, then `G` and `H` are isomorphic. -/
theorem nonempty_iso_of_iso_induce_compl_singleton {G H : SimpleGraph V} {v : V}
    (ψ : G.induce ({v}ᶜ : Set V) ≃g H.induce ({v}ᶜ : Set V))
    (h : ∀ x : ({v}ᶜ : Set V), G.Adj v x ↔ H.Adj v (ψ x)) : Nonempty (G ≃g H) := by
  classical
  -- Extend `ψ` by the identity on `{v}`, the complement of the vertex set it permutes.
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype ψ.toEquiv
  have hσv : σ v = v := Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)
  have hσ (x : ({v}ᶜ : Set V)) : σ x = ψ x := Equiv.Perm.ofSubtype_apply_coe _ x
  refine ⟨⟨σ, fun {a b} => ?_⟩⟩
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha hb
    simp
  · subst ha
    rw [hσv, hσ ⟨b, hb⟩]
    exact (h ⟨b, hb⟩).symm
  · subst hb
    rw [hσv, hσ ⟨a, ha⟩, G.adj_comm, H.adj_comm]
    exact (h ⟨a, ha⟩).symm
  · rw [hσ ⟨a, ha⟩, hσ ⟨b, hb⟩]
    simpa only [induce_adj] using ψ.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)

end Iso

/-! ### Isomorphisms through a relabelled copy -/

/-- To show that a graph `H` on `W` is isomorphic to `G`, it suffices, given a bijection
`f : X ≃ W`, to show that every graph on `X` isomorphic to `H` is isomorphic to `G`. -/
theorem nonempty_iso_of_forall_iso {X U : Type*} (f : X ≃ W) {G : SimpleGraph U}
    {H : SimpleGraph W} (h : ∀ K : SimpleGraph X, (K ≃g H) → Nonempty (K ≃g G)) :
    Nonempty (H ≃g G) :=
  (h _ (Iso.comap f H)).map (Iso.comap f H).symm.trans

/-! ### Graphs with one edge and with two edges at a common vertex -/

section FewEdges

variable {G H : SimpleGraph V}

/-- A graph whose only edge is `s(a, b)` is isomorphic to a graph on the same vertex type whose
only edge is `s(c, d)`: some permutation of the vertices carries `a, b` to `c, d`. -/
theorem nonempty_iso_of_edgeSet_eq_singleton {a b c d : V} (hG : G.edgeSet = {s(a, b)})
    (hH : H.edgeSet = {s(c, d)}) : Nonempty (G ≃g H) := by
  have hab : a ≠ b := (G.mem_edgeSet.1 (by simp [hG])).ne
  have hcd : c ≠ d := (H.mem_edgeSet.1 (by simp [hH])).ne
  -- The symmetric group acts `2`-transitively, so some `σ` carries `a, b` to `c, d`.
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm V, σ a = c ∧ σ b = d := by
    simpa only [Equiv.Perm.smul_def] using
      MulAction.is_two_pretransitive_iff.1 (Equiv.Perm.isMultiplyPretransitive V 2) hab hcd
  -- `Sym2.map σ` is injective, so `s(σ x, σ y) = s(σ a, σ b)` exactly when `s(x, y) = s(a, b)`.
  refine ⟨⟨σ, fun {x y} => ?_⟩⟩
  simp [← mem_edgeSet, hG, hH, ← Sym2.map_mk, (Sym2.map.injective σ.injective).eq_iff]

/-- Any two graphs on the same vertex type with exactly one edge each are isomorphic. -/
theorem nonempty_iso_of_ncard_edgeSet_eq_one (hG : G.edgeSet.ncard = 1)
    (hH : H.edgeSet.ncard = 1) : Nonempty (G ≃g H) := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 hG
  obtain ⟨e', he'⟩ := Set.ncard_eq_one.1 hH
  induction e with | _ a b => ?_
  induction e' with | _ c d => ?_
  exact nonempty_iso_of_edgeSet_eq_singleton he he'

/-- A graph whose only edges are `s(a, b)` and `s(a, c)`, two distinct edges at the vertex `a`, is
isomorphic to a graph on the same vertex type whose only edges are `s(a', b')` and `s(a', c')`,
two distinct edges at `a'`: some permutation of the vertices carries `a, b, c` to `a', b', c'`. -/
theorem nonempty_iso_of_edgeSet_eq_pair {a b c a' b' c' : V} (hbc : b ≠ c) (hbc' : b' ≠ c')
    (hG : G.edgeSet = {s(a, b), s(a, c)}) (hH : H.edgeSet = {s(a', b'), s(a', c')}) :
    Nonempty (G ≃g H) := by
  -- The three endpoints of two distinct edges at a common vertex are distinct.
  have hinj {K : SimpleGraph V} {x y z : V} (hyz : y ≠ z) (hK : K.edgeSet = {s(x, y), s(x, z)}) :
      Function.Injective ![x, y, z] := by
    have hxy : x ≠ y := (K.mem_edgeSet.1 (by simp [hK])).ne
    have hxz : x ≠ z := (K.mem_edgeSet.1 (by simp [hK])).ne
    simp [Function.Injective, Fin.forall_fin_succ, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj hbc hG) (hinj hbc' hH)
  obtain rfl : σ a = a' := by simpa using hσ 0
  obtain rfl : σ b = b' := by simpa using hσ 1
  obtain rfl : σ c = c' := by simpa using hσ 2
  -- `Sym2.map σ` is injective, so `σ` carries the edges of `G` exactly onto those of `H`.
  refine ⟨⟨σ, fun {x y} => ?_⟩⟩
  simp [← mem_edgeSet, hG, hH, ← Sym2.map_mk, (Sym2.map.injective σ.injective).eq_iff]

end FewEdges

/-- Adding a graph `K` to a graph `G` spanned by a graph on `s` and restricting back to `s` recovers
`G` exactly when `K` adds no new edge inside `s`. -/
theorem induce_spanningCoe_sup_eq_left {s : Set V} (G : SimpleGraph s) (K : SimpleGraph V) :
    (G.spanningCoe ⊔ K).induce s = G ↔ K.induce s ≤ G := by
  have h : (G.spanningCoe ⊔ K).induce s = G ⊔ K.induce s := by
    ext x y
    rw [induce_adj, sup_adj, sup_adj, ← induce_adj, induce_spanningCoe, induce_adj]
  rw [h, sup_eq_left]

/-- Inducing on the first vertex set recovers the first summand of a union
of graphs on disjoint sets of vertices. -/
theorem induce_spanningCoe_sup_of_disjoint {s t : Set V} (G : SimpleGraph s)
    (H : SimpleGraph t) (h : Disjoint s t) : (G.spanningCoe ⊔ H.spanningCoe).induce s = G :=
  (induce_spanningCoe_sup_eq_left G _).2 fun x _ ha ↦
    (Set.disjoint_left.mp h x.property (Subgraph.mem_of_adj_spanningCoe H ha)).elim

section Family

variable {ι : Type*} {s : ι → Set V}

/-- A graph is the union of the graphs induced on the sets `s i` exactly when each edge has both
ends in some `s i`. -/
theorem iSup_spanningCoe_induce_eq_iff {G : SimpleGraph V} :
    ⨆ i, (G.induce (s i)).spanningCoe = G ↔ ∀ ⦃v w⦄, G.Adj v w → ∃ i, v ∈ s i ∧ w ∈ s i := by
  rw [← (iSup_le fun i ↦ G.spanningCoe_induce_le (s i)).ge_iff_eq, le_iff_adj]
  refine forall₂_congr fun v w ↦ imp_congr_right fun h ↦ ?_
  simp [iSup_adj, map_adj, h]

/-- In the union of graphs on pairwise disjoint vertex sets, the edges at a vertex of `s i` are
those of the graph on `s i`. -/
theorem iSup_spanningCoe_adj_iff (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (H : ∀ i, SimpleGraph (s i)) {i : ι} {v w : V} (hv : v ∈ s i) :
    (⨆ j, (H j).spanningCoe).Adj v w ↔ (H i).spanningCoe.Adj v w := by
  refine ⟨fun h ↦ ?_, fun h ↦ iSup_adj.2 ⟨i, h⟩⟩
  obtain ⟨j, hj⟩ := iSup_adj.1 h
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (hdisj hij) hv (Subgraph.mem_of_adj_spanningCoe _ hj)
  exact hj

/-- The union of graphs on pairwise disjoint vertex sets induces on each of these sets the graph
given there. -/
theorem induce_iSup_spanningCoe (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (H : ∀ i, SimpleGraph (s i)) (i : ι) : (⨆ j, (H j).spanningCoe).induce (s i) = H i := by
  ext v w
  rw [induce_adj, iSup_spanningCoe_adj_iff hdisj H v.property, ← induce_adj, induce_spanningCoe]

end Family

/-! ### Adding a vertex of degree one to a graph spanned by a graph on a set -/

section Leaf

variable {s : Set V} {ℓ u : V}

/-- Adding the edge `ℓu` to a graph spanned by a graph on a set `s` not containing `ℓ` makes `u`
the only neighbour of `ℓ`. -/
theorem neighborSet_spanningCoe_sup_edge (T : SimpleGraph s) (hℓ : ℓ ∉ s) (hu : u ≠ ℓ) :
    (T.spanningCoe ⊔ edge ℓ u).neighborSet ℓ = {u} := by
  ext x
  have hx : ¬T.spanningCoe.Adj ℓ x := fun h => hℓ (Subgraph.mem_of_adj_spanningCoe T h)
  simp only [mem_neighborSet, sup_adj, edge_adj, Set.mem_singleton_iff, hx, false_or]
  grind

/-- Adding an edge at a vertex `ℓ` outside `s` to a graph spanned by a graph on `s`, and
restricting back to `s`, gives back the graph. -/
theorem induce_spanningCoe_sup_edge (T : SimpleGraph s) (hℓ : ℓ ∉ s) :
    (T.spanningCoe ⊔ edge ℓ u).induce s = T := by
  refine (induce_spanningCoe_sup_eq_left T _).2 fun a b hab ↦ ?_
  rw [induce_adj, edge_adj] at hab
  grind [a.property, b.property]

/-- Deleting a vertex `ℓ` whose only neighbour is `u` and adding it back as a leaf at `u`
recovers the graph. -/
theorem spanningCoe_induce_sup_edge {T : SimpleGraph V} (hℓ : T.neighborSet ℓ = {u}) :
    (T.induce ({ℓ}ᶜ : Set V)).spanningCoe ⊔ edge ℓ u = T := by
  have hadj : ∀ x, T.Adj ℓ x ↔ x = u := fun x => by
    rw [← mem_neighborSet, hℓ, Set.mem_singleton_iff]
  ext x y
  simp only [sup_adj, edge_adj, map_adj, comap_adj, Function.Embedding.coe_subtype,
    Subtype.exists, Set.mem_compl_singleton_iff]
  constructor
  · rintro (⟨a, -, b, -, h, rfl, rfl⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -⟩)
    · exact h
    · exact (hadj _).2 rfl
    · exact ((hadj _).2 rfl).symm
  · intro h
    by_cases hx : x = ℓ
    · subst hx
      exact Or.inr ⟨Or.inl ⟨rfl, (hadj y).1 h⟩, h.ne⟩
    by_cases hy : y = ℓ
    · subst hy
      exact Or.inr ⟨Or.inr ⟨(hadj x).1 h.symm, rfl⟩, h.ne⟩
    exact Or.inl ⟨x, hx, y, hy, h, rfl, rfl⟩

end Leaf

end SimpleGraph
