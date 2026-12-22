/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Slice
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

/-!
# Finite uniform hypergraphs

An `r`-uniform hypergraph on a vertex type `V` is a finite set of unordered edges, each an
`r`-element finset of vertices. This finite representation carries the counting and density API.
Mathlib's set-based `Hypergraph` has neither uniformity nor finiteness, and `toHypergraph` relates
the two carriers.

The edge density of an `r`-uniform hypergraph on a finite vertex type is its number of edges over
`(card V).choose r`, the number of possible edges, as a rational number. When `card V < r` there
are no possible edges, the denominator is `0`, and the density is `0`. When `r = 0` the only
possible edge is the empty set, which is an edge of the complete hypergraph even on an empty
vertex type.

## Main definitions

* `TauCeti.UniformHypergraph r V`: a finite set of `r`-element edges.
* `TauCeti.UniformHypergraph.toHypergraph`: the corresponding Mathlib `Hypergraph`, with the whole
  vertex type as its vertex set.
* `TauCeti.UniformHypergraph.empty` and `TauCeti.UniformHypergraph.complete`.
* `TauCeti.UniformHypergraph.map`: the image along a vertex embedding, which relabels the vertices
  along an equivalence.
* `TauCeti.UniformHypergraph.edgeDensity`: the rational edge density.
* `TauCeti.UniformHypergraph.blockDensity`: the rational density of the edges inside a finite
  block of vertices.
* `TauCeti.UniformHypergraph.IsHom`: a vertex map sending every edge onto an edge.
* `SimpleGraph.toUniformHypergraph`: the edges of a simple graph as a `2`-uniform hypergraph.

## Main results

* `TauCeti.UniformHypergraph.toHypergraph_vertexSet` and
  `TauCeti.UniformHypergraph.toHypergraph_edgeSet`: the two carriers agree.
* `TauCeti.UniformHypergraph.edgeDensity_nonneg` and `TauCeti.UniformHypergraph.edgeDensity_le_one`.
* `TauCeti.UniformHypergraph.edgeDensity_empty` and
  `TauCeti.UniformHypergraph.edgeDensity_complete`.
* `TauCeti.UniformHypergraph.blockDensity_nonneg`, `TauCeti.UniformHypergraph.blockDensity_le_one`
  and `TauCeti.UniformHypergraph.blockDensity_univ`: block densities lie in `[0, 1]` and agree
  with the edge density on the whole vertex type.
* `TauCeti.UniformHypergraph.IsHom.injOn`: homomorphisms are injective on edges.
* `TauCeti.UniformHypergraph.isHom_map_left_iff` and
  `TauCeti.UniformHypergraph.isHom_map_right_iff`: homomorphisms out of and into images along
  embeddings.
* `SimpleGraph.isHom_toUniformHypergraph_iff`: hypergraph homomorphisms between simple graphs are
  the adjacency-preserving maps.

## References

* Adapted from `RegularityLemmata/Hypergraph/Uniform.lean` in `cameronfreer/regularity-lemmata` at
  commit `315ef979f55f31cc43cd791302519d9a34cc2dc0`. Divergences from that source: the edge density
  is rational rather than real, the edge-cardinality field is `edge_card`, the complete hypergraph
  needs no decidable equality on vertices, and the bridge to `Hypergraph` states its edge set as
  the coerced edges.
-/

public section

open Finset

namespace TauCeti

/-- An **`r`-uniform hypergraph** on `V`: a finite set of unordered edges, each an `r`-element
finset of vertices. It is determined by its edges (`UniformHypergraph.ext`). -/
@[ext]
structure UniformHypergraph (r : ℕ) (V : Type*) where
  /-- The edges. -/
  edges : Finset (Finset V)
  /-- Every edge has exactly `r` vertices. -/
  edge_card : ∀ e ∈ edges, e.card = r

namespace UniformHypergraph

variable {r : ℕ} {V : Type*}

/-- The edges form an `r`-sized family of finsets, so Mathlib's `Set.Sized` API applies to them. -/
theorem sized_edges (H : UniformHypergraph r V) : (H.edges : Set (Finset V)).Sized r :=
  fun e he => H.edge_card e he

/-! ### Mathlib's set-based carrier -/

/-- The corresponding Mathlib `Hypergraph`: the whole vertex type as vertex set, and the edges
coerced to sets. -/
def toHypergraph (H : UniformHypergraph r V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e | ∃ f ∈ H.edges, (f : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

/-- The bridge keeps the whole vertex type as its vertex set. -/
@[simp]
theorem toHypergraph_vertexSet (H : UniformHypergraph r V) :
    H.toHypergraph.vertexSet = Set.univ := (rfl)

/-- The edges of the bridge are exactly the coerced edges. -/
theorem toHypergraph_edgeSet (H : UniformHypergraph r V) :
    H.toHypergraph.edgeSet = {e | ∃ f ∈ H.edges, (f : Set V) = e} := (rfl)

/-- A finset is an edge of the bridge exactly when it is an edge. -/
@[simp]
theorem coe_mem_toHypergraph_edgeSet {H : UniformHypergraph r V} {e : Finset V} :
    (e : Set V) ∈ H.toHypergraph.edgeSet ↔ e ∈ H.edges := by
  simp [toHypergraph_edgeSet]

/-! ### Empty and complete hypergraphs -/

/-- The **empty** `r`-uniform hypergraph, with no edges. -/
def empty (r : ℕ) (V : Type*) : UniformHypergraph r V :=
  ⟨∅, fun _ he => absurd he (Finset.notMem_empty _)⟩

/-- The empty hypergraph has no edges. -/
@[simp]
theorem edges_empty : (empty r V).edges = ∅ := (rfl)

/-- The **complete** `r`-uniform hypergraph on a finite vertex type: every `r`-element finset is an
edge. -/
def complete (r : ℕ) (V : Type*) [Fintype V] : UniformHypergraph r V :=
  ⟨univ.powersetCard r, fun _ he => Set.sized_powersetCard univ r he⟩

/-- The edges of the complete hypergraph are exactly the `r`-element finsets. -/
@[simp]
theorem mem_edges_complete [Fintype V] {e : Finset V} :
    e ∈ (complete r V).edges ↔ e.card = r := by
  simp [complete, Finset.mem_powersetCard]

/-- Every edge set lies in the edge set of the complete hypergraph. -/
theorem edges_subset_powersetCard [Fintype V] (H : UniformHypergraph r V) :
    H.edges ⊆ univ.powersetCard r :=
  H.sized_edges.subset_powersetCard_univ

/-- An `r`-uniform hypergraph has at most `(card V).choose r` edges. -/
theorem card_edges_le [Fintype V] (H : UniformHypergraph r V) :
    #H.edges ≤ (Fintype.card V).choose r :=
  H.sized_edges.card_le

/-- The complete hypergraph has `(card V).choose r` edges. -/
theorem card_edges_complete [Fintype V] :
    #(complete r V).edges = (Fintype.card V).choose r := by
  rw [complete, Finset.card_powersetCard, Finset.card_univ]

/-! ### Images along vertex embeddings -/

section Map

variable {W X : Type*}

/-- The **image** of `H` under a vertex embedding `f : V ↪ W`: its edges are the images of the
edges of `H`. Along an equivalence this relabels the vertices of `H`. -/
def map (f : V ↪ W) (H : UniformHypergraph r V) : UniformHypergraph r W where
  edges := H.edges.map (mapEmbedding f).toEmbedding
  edge_card e he := by
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    simpa using H.edge_card e' he'

/-- The edges of the image are the images of the edges. -/
theorem edges_map (f : V ↪ W) (H : UniformHypergraph r V) :
    (H.map f).edges = H.edges.map (mapEmbedding f).toEmbedding := (rfl)

/-- A finset is an edge of the image exactly when it is the image of an edge. -/
@[simp]
theorem mem_map_edges {f : V ↪ W} {H : UniformHypergraph r V} {e : Finset W} :
    e ∈ (H.map f).edges ↔ ∃ e' ∈ H.edges, e'.map f = e := by
  simp [edges_map]

/-- The image of a finset is an edge of the image exactly when the finset is an edge. -/
@[simp 1100]
theorem map_mem_map_edges {f : V ↪ W} {H : UniformHypergraph r V} {e : Finset V} :
    e.map f ∈ (H.map f).edges ↔ e ∈ H.edges := by
  simp [edges_map]

/-- A finset is an edge of the relabelling along an equivalence `σ` exactly when its relabelling
back along `σ.symm` is an edge. -/
@[simp 1100]
theorem mem_map_toEmbedding_edges {σ : V ≃ W} {H : UniformHypergraph r V} {e : Finset W} :
    e ∈ (H.map σ.toEmbedding).edges ↔ e.map σ.symm.toEmbedding ∈ H.edges := by
  rw [← map_mem_map_edges (f := σ.toEmbedding), Finset.map_map]
  simp

/-- An embedding does not change the number of edges. -/
@[simp]
theorem card_edges_map (f : V ↪ W) (H : UniformHypergraph r V) : #(H.map f).edges = #H.edges :=
  card_map _

/-- The image along the identity is the hypergraph itself. -/
@[simp]
theorem map_refl (H : UniformHypergraph r V) : H.map (Function.Embedding.refl V) = H := by
  ext e
  simp [mem_map_edges]

/-- Taking images along two embeddings in turn is taking the image along their composite. -/
@[simp]
theorem map_map (f : V ↪ W) (g : W ↪ X) (H : UniformHypergraph r V) :
    (H.map f).map g = H.map (f.trans g) := by
  ext e
  simp [edges_map, Finset.map_map]

/-- Relabelling along an equivalence and then back along its inverse gives the hypergraph back. -/
@[simp 1100]
theorem map_symm_map (e : V ≃ W) (H : UniformHypergraph r V) :
    (H.map e.toEmbedding).map e.symm.toEmbedding = H := by
  rw [map_map, Function.Embedding.equiv_toEmbedding_trans_symm_toEmbedding, map_refl]

/-- Relabelling along the inverse of an equivalence and then along the equivalence gives the
hypergraph back. -/
@[simp 1100]
theorem map_map_symm (e : V ≃ W) (H : UniformHypergraph r W) :
    (H.map e.symm.toEmbedding).map e.toEmbedding = H := by
  rw [map_map, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding, map_refl]

/-- The image of the empty hypergraph is empty. -/
@[simp]
theorem map_empty (f : V ↪ W) : (empty r V).map f = empty r W := by
  ext e
  simp [mem_map_edges]

/-- Relabelling the complete hypergraph along an equivalence gives the complete hypergraph. -/
@[simp]
theorem map_complete [Fintype V] [Fintype W] (e : V ≃ W) :
    (complete r V).map e.toEmbedding = complete r W := by
  ext s
  simp [mem_edges_complete]

end Map

/-! ### Edge density -/

/-- The **edge density** of an `r`-uniform hypergraph on a finite vertex type: its number of edges
over the number `(card V).choose r` of possible edges. It is `0` when `card V < r`. -/
def edgeDensity [Fintype V] (H : UniformHypergraph r V) : ℚ :=
  (#H.edges : ℚ) / ((Fintype.card V).choose r : ℚ)

/-- The edge density is the number of edges over the number of possible edges. -/
theorem edgeDensity_def [Fintype V] (H : UniformHypergraph r V) :
    H.edgeDensity = (#H.edges : ℚ) / ((Fintype.card V).choose r : ℚ) := (rfl)

/-- The edge density is nonnegative. -/
theorem edgeDensity_nonneg [Fintype V] (H : UniformHypergraph r V) : 0 ≤ H.edgeDensity := by
  rw [edgeDensity_def]
  positivity

/-- The edge density is at most `1`. -/
theorem edgeDensity_le_one [Fintype V] (H : UniformHypergraph r V) : H.edgeDensity ≤ 1 := by
  rw [edgeDensity_def]
  exact div_le_one_of_le₀ (by exact_mod_cast H.card_edges_le) (by positivity)

/-- The empty hypergraph has density `0`. -/
@[simp]
theorem edgeDensity_empty [Fintype V] : (empty r V).edgeDensity = 0 := by
  simp [edgeDensity]

/-- The complete hypergraph has density `1` when there are possible edges, `r ≤ card V`. -/
theorem edgeDensity_complete [Fintype V] (hr : r ≤ Fintype.card V) :
    (complete r V).edgeDensity = 1 := by
  simp [edgeDensity_def, card_edges_complete, (Nat.choose_pos hr).ne']

/-- With no possible edges, `card V < r`, every density is `0`. -/
theorem edgeDensity_eq_zero_of_card_lt [Fintype V] (H : UniformHypergraph r V)
    (hr : Fintype.card V < r) : H.edgeDensity = 0 := by
  simp [edgeDensity, Nat.choose_eq_zero_of_lt hr]

/-! ### Block density -/

section BlockDensity

variable [DecidableEq V]

/-- The **block density** of an `r`-uniform hypergraph in a finite block `s` of vertices: the
number of edges inside `s` over the number `(#s).choose r` of possible edges inside `s`. It is
`0` when `#s < r`. -/
def blockDensity (H : UniformHypergraph r V) (s : Finset V) : ℚ :=
  (#(H.edges.filter (· ⊆ s)) : ℚ) / ((#s).choose r : ℚ)

/-- The block density is the number of edges inside the block over the number of possible edges
inside it. -/
theorem blockDensity_def (H : UniformHypergraph r V) (s : Finset V) :
    H.blockDensity s = (#(H.edges.filter (· ⊆ s)) : ℚ) / ((#s).choose r : ℚ) := (rfl)

/-- The edges inside a block are `r`-element subsets of the block. -/
theorem filter_edges_subset_powersetCard (H : UniformHypergraph r V) (s : Finset V) :
    H.edges.filter (· ⊆ s) ⊆ s.powersetCard r := fun e he =>
  Finset.mem_powersetCard.2 ⟨(Finset.mem_filter.1 he).2, H.edge_card e (Finset.mem_filter.1 he).1⟩

/-- A block `s` contains at most `(#s).choose r` edges. -/
theorem card_filter_edges_le (H : UniformHypergraph r V) (s : Finset V) :
    #(H.edges.filter (· ⊆ s)) ≤ (#s).choose r :=
  (Finset.card_le_card (H.filter_edges_subset_powersetCard s)).trans_eq
    (Finset.card_powersetCard r s)

/-- The block density is nonnegative. -/
theorem blockDensity_nonneg (H : UniformHypergraph r V) (s : Finset V) : 0 ≤ H.blockDensity s := by
  rw [blockDensity_def]
  positivity

/-- The block density is at most `1`. -/
theorem blockDensity_le_one (H : UniformHypergraph r V) (s : Finset V) : H.blockDensity s ≤ 1 := by
  rw [blockDensity_def]
  exact div_le_one_of_le₀ (by exact_mod_cast H.card_filter_edges_le s) (by positivity)

/-- In a block with fewer than `r` vertices there are no possible edges, and the block density is
`0`. -/
theorem blockDensity_eq_zero_of_card_lt (H : UniformHypergraph r V) {s : Finset V}
    (hs : #s < r) : H.blockDensity s = 0 := by
  simp [blockDensity_def, Nat.choose_eq_zero_of_lt hs]

/-- The empty hypergraph has block density `0` in every block. -/
@[simp]
theorem blockDensity_empty (s : Finset V) : (empty r V).blockDensity s = 0 := by
  simp [blockDensity_def]

/-- The complete hypergraph has block density `1` in every block with at least `r` vertices. -/
theorem blockDensity_complete [Fintype V] {s : Finset V} (hs : r ≤ #s) :
    (complete r V).blockDensity s = 1 := by
  have hfilter : (complete r V).edges.filter (· ⊆ s) = s.powersetCard r := by
    ext e
    simp [Finset.mem_powersetCard, and_comm]
  simp [blockDensity_def, hfilter, (Nat.choose_pos hs).ne']

/-- On the whole vertex type, the block density is the edge density. -/
@[simp]
theorem blockDensity_univ [Fintype V] (H : UniformHypergraph r V) :
    H.blockDensity Finset.univ = H.edgeDensity := by
  rw [blockDensity_def, edgeDensity_def, Finset.card_univ,
    Finset.filter_true_of_mem fun e _ => Finset.subset_univ e]

end BlockDensity

/-! ### Homomorphisms -/

section IsHom

variable {U W : Type*} [DecidableEq V]

/-- A vertex map `f : U → V` is a **homomorphism** from `F` to `H` when the image of every edge of
`F` is an edge of `H`. An edge of `F` and its image both have `r` vertices, so `f` is injective
on every edge of `F` (`IsHom.injOn`). -/
def IsHom (F : UniformHypergraph r U) (H : UniformHypergraph r V) (f : U → V) : Prop :=
  ∀ e ∈ F.edges, e.image f ∈ H.edges

variable {F F' : UniformHypergraph r U} {H H' : UniformHypergraph r V} {f : U → V}

/-- The defining property of a homomorphism. -/
theorem isHom_iff : F.IsHom H f ↔ ∀ e ∈ F.edges, e.image f ∈ H.edges := Iff.rfl

instance (F : UniformHypergraph r U) (H : UniformHypergraph r V) : DecidablePred (F.IsHom H) :=
  fun _ ↦ decidable_of_iff' _ isHom_iff

/-- A homomorphism maps every edge onto an edge. -/
theorem IsHom.image_mem (h : F.IsHom H f) {e : Finset U} (he : e ∈ F.edges) :
    e.image f ∈ H.edges :=
  h e he

/-- A homomorphism is injective on every edge: the image of an edge has `r` vertices, as many as
the edge itself. -/
theorem IsHom.injOn (h : F.IsHom H f) {e : Finset U} (he : e ∈ F.edges) : Set.InjOn f e := by
  rw [← card_image_iff, H.edge_card _ (h e he), F.edge_card e he]

/-- A homomorphism into `H` is a homomorphism into every hypergraph with more edges. -/
theorem IsHom.mono_right (h : F.IsHom H f) (hH : H.edges ⊆ H'.edges) : F.IsHom H' f :=
  fun e he ↦ hH (h e he)

/-- A homomorphism from `F` is a homomorphism from every hypergraph with fewer edges. -/
theorem IsHom.mono_left (h : F.IsHom H f) (hF : F'.edges ⊆ F.edges) : F'.IsHom H f :=
  fun e he ↦ h e (hF he)

/-- The identity is a homomorphism. -/
theorem isHom_id [DecidableEq U] (F : UniformHypergraph r U) : F.IsHom F id :=
  fun e he ↦ by rwa [image_id]

/-- Homomorphisms compose. -/
theorem IsHom.comp [DecidableEq W] {G : UniformHypergraph r W} {g : V → W} (hg : H.IsHom G g)
    (hf : F.IsHom H f) : F.IsHom G (g ∘ f) :=
  fun e he ↦ by
    rw [← image_image]
    exact hg _ (hf e he)

/-- A vertex map is a homomorphism out of the image of `F` along an embedding `g` exactly when its
composite with `g` is a homomorphism out of `F`. -/
@[simp]
theorem isHom_map_left_iff {U' : Type*} {g : U ↪ U'} {f : U' → V} :
    (F.map g).IsHom H f ↔ F.IsHom H (f ∘ g) := by
  classical
  simp [isHom_iff, mem_map_edges, map_eq_image, image_image]

/-- Composing with an embedding `g` makes a vertex map a homomorphism into the image of `H` along
`g` exactly when it is a homomorphism into `H`. -/
@[simp]
theorem isHom_map_right_iff [DecidableEq W] {g : V ↪ W} :
    F.IsHom (H.map g) (g ∘ f) ↔ F.IsHom H f := by
  simp only [isHom_iff, ← image_image, ← map_eq_image, map_mem_map_edges]

/-- A vertex map is a homomorphism into the relabelling of `H` along an equivalence `e` exactly when
its composite with `e.symm` is a homomorphism into `H`. -/
theorem isHom_map_toEmbedding_right_iff [DecidableEq W] {e : V ≃ W} {f : U → W} :
    F.IsHom (H.map e.toEmbedding) f ↔ F.IsHom H (e.symm ∘ f) := by
  have hf : ⇑e.toEmbedding ∘ (e.symm ∘ f) = f := by
    ext
    simp
  rw [← isHom_map_right_iff (g := e.toEmbedding), hf]

/-- Every vertex map is a homomorphism out of the empty hypergraph. -/
@[simp]
theorem isHom_empty_left : (empty r U).IsHom H f :=
  fun _ he ↦ by simp at he

/-- A vertex map is a homomorphism into the empty hypergraph exactly when the pattern has no
edges. -/
@[simp]
theorem isHom_empty_right_iff : F.IsHom (empty r V) f ↔ F.edges = ∅ := by
  simp [isHom_iff, eq_empty_iff_forall_notMem]

/-- A vertex map is a homomorphism into the complete hypergraph exactly when it is injective on
every edge. -/
theorem isHom_complete_right_iff [Fintype V] :
    F.IsHom (complete r V) f ↔ ∀ e ∈ F.edges, Set.InjOn f e := by
  refine forall₂_congr fun e he ↦ ?_
  rw [mem_edges_complete, ← F.edge_card e he, card_image_iff]

/-- Every injective vertex map is a homomorphism into the complete hypergraph. -/
theorem isHom_complete_right_of_injective [Fintype V] (hf : Function.Injective f) :
    F.IsHom (complete r V) f :=
  isHom_complete_right_iff.2 fun _ _ ↦ hf.injOn

/-- A homomorphism out of a single edge, the complete `r`-uniform hypergraph on `r` vertices, is
injective. -/
theorem injective_of_isHom_complete [Fintype U] (hU : Fintype.card U = r)
    (h : (complete r U).IsHom H f) : Function.Injective f := by
  rw [← Set.injOn_univ, ← coe_univ]
  exact h.injOn (by rw [mem_edges_complete, card_univ, hU])

end IsHom

end UniformHypergraph

/-! ### Simple graphs as `2`-uniform hypergraphs -/

section SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges of a simple graph on a finite vertex type as a `2`-uniform hypergraph: the
`2`-cliques `G.cliqueFinset 2` of `G`. -/
def _root_.SimpleGraph.toUniformHypergraph : UniformHypergraph 2 V where
  edges := G.cliqueFinset 2
  edge_card _ he := (G.mem_cliqueFinset_iff.1 he).card_eq

variable {G}

/-- The edges of `G.toUniformHypergraph` are the `2`-cliques of `G`. -/
theorem _root_.SimpleGraph.mem_toUniformHypergraph_edges {e : Finset V} :
    e ∈ G.toUniformHypergraph.edges ↔ G.IsNClique 2 e :=
  G.mem_cliqueFinset_iff

/-- A pair `{u, v}` is an edge of `G.toUniformHypergraph` exactly when `u` and `v` are adjacent
in `G`. -/
@[simp]
theorem _root_.SimpleGraph.insert_mem_toUniformHypergraph_edges {u v : V} :
    {u, v} ∈ G.toUniformHypergraph.edges ↔ G.Adj u v := by
  rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff, coe_pair,
    SimpleGraph.isClique_pair, card_pair_eq_two_iff]
  exact ⟨fun ⟨hadj, hne⟩ ↦ hadj hne, fun h ↦ ⟨fun _ ↦ h, h.ne⟩⟩

variable {U : Type*} [Fintype U] [DecidableEq U] {F : SimpleGraph U} [DecidableRel F.Adj]

/-- A vertex map is a homomorphism between the `2`-uniform hypergraphs of two simple graphs
exactly when it maps adjacent vertices to adjacent vertices. -/
theorem _root_.SimpleGraph.isHom_toUniformHypergraph_iff {f : U → V} :
    F.toUniformHypergraph.IsHom G.toUniformHypergraph f ↔
      ∀ a b, F.Adj a b → G.Adj (f a) (f b) := by
  refine ⟨fun h a b hab ↦ ?_, fun h ↦ UniformHypergraph.isHom_iff.2 fun e he ↦ ?_⟩
  · simpa using h.image_mem (SimpleGraph.insert_mem_toUniformHypergraph_edges.2 hab)
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 (F.toUniformHypergraph.edge_card e he)
    simpa using h a b (SimpleGraph.insert_mem_toUniformHypergraph_edges.1 he)

end SimpleGraph

end TauCeti
