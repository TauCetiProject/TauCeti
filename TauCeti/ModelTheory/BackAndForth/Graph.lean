/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.AtomicType
public import Mathlib.ModelTheory.Graph
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Simple graphs as relational structures

A simple graph `G` is a structure in the language of graphs through Mathlib's `G.structure`; the
language has a single relation symbol (`FirstOrder.Language.finite_sigma_relations_graph`).
A graph isomorphism is then an isomorphism of these structures, graph embeddings correspond to
embeddings of them (`SimpleGraph.Embedding.toLanguageEmbedding` and
`SimpleGraph.Embedding.ofLanguageEmbedding`, which respect identities, composition and restriction
to substructures), two graphs are isomorphic exactly when their
structures are (`SimpleGraph.nonempty_languageEquiv_iff`), and two tuples of vertices
have the same atomic type exactly when they have the same pattern of equalities and the same pattern
of adjacencies. These facts reduce back-and-forth computations on concrete graphs to
statements about vertices and edges.

An embedding out of the graph `FirstOrder.Language.simpleGraphOfStructure V` of a model of the
theory of simple graphs likewise gives an embedding in the language of graphs
(`SimpleGraph.Embedding.toLanguageEmbeddingOfModel`).

An equivalence relation `r` is presented as the graph `SimpleGraph.fromRel r`, and
`Setoid.sameAtomicType_fromRel_iff` describes atomic types there by equalities and
`r`-relations. Two such graphs are isomorphic structures exactly when the equivalence relations
are isomorphic (`Setoid.nonempty_equiv_fromRel_iff`).
-/

public section

universe u u' u''

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {V : Type u} {W : Type u'} {X : Type u''}

/-- The language of graphs has a single relation symbol, the adjacency symbol. -/
instance FirstOrder.Language.finite_sigma_relations_graph :
    Finite (Σ n, Language.graph.Relations n) :=
  Finite.of_surjective (fun _ : Unit => ⟨2, .adj⟩) fun ⟨_, r⟩ => by cases r; exact ⟨(), rfl⟩

namespace SimpleGraph

variable {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

/-- A graph isomorphism, as an isomorphism of the corresponding structures in the language of
graphs. -/
def Iso.toLanguageEquiv (e : G ≃g H) :
    letI := G.structure
    letI := H.structure
    V ≃[Language.graph] W :=
  letI := G.structure
  letI := H.structure
  { toEquiv := e.toEquiv
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun
      | .adj, _ => e.map_rel_iff }

/-- A graph embedding, as an embedding of the corresponding structures in the language of
graphs. -/
def Embedding.toLanguageEmbedding (e : G ↪g H) :
    letI := G.structure
    letI := H.structure
    V ↪[Language.graph] W :=
  letI := G.structure
  letI := H.structure
  { toEmbedding := e.toEmbedding
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun
      | .adj, _ => e.map_rel_iff }

/-- An embedding of the structures of two graphs in the language of graphs, as a graph embedding. -/
def Embedding.ofLanguageEmbedding
    (e : letI := G.structure; letI := H.structure; V ↪[Language.graph] W) : G ↪g H :=
  letI := G.structure
  letI := H.structure
  { toEmbedding := e.toEmbedding
    -- In `SimpleGraph.structure` the adjacency symbol on `![a, b]` is interpreted as `Adj a b`.
    map_rel_iff' := fun {a b} => e.map_rel Language.adj ![a, b] }

/-- In the structure of a simple graph, the adjacency symbol holds of a pair `xs` exactly when its
entries `xs 0` and `xs 1` are adjacent. -/
@[simp]
theorem relMap_adj (G : SimpleGraph V) (xs : Fin 2 → V) :
    letI := G.structure
    RelMap Language.adj xs ↔ G.Adj (xs 0) (xs 1) :=
  Iff.rfl

/-- The isomorphism of structures induced by a graph isomorphism acts as the graph isomorphism. -/
@[simp]
theorem Iso.toLanguageEquiv_apply (e : G ≃g H) (v : V) :
    letI := G.structure
    letI := H.structure
    e.toLanguageEquiv v = e v := (rfl)

/-- The embedding of structures induced by a graph embedding acts as the graph embedding. -/
@[simp]
theorem Embedding.toLanguageEmbedding_apply (e : G ↪g H) (v : V) :
    letI := G.structure
    letI := H.structure
    e.toLanguageEmbedding v = e v := (rfl)

/-- An embedding of structures in the language of graphs preserves and reflects adjacency of
pairs. -/
@[simp]
theorem _root_.FirstOrder.Language.Embedding.relMap_adj_pair_iff {X Y : Type*}
    [Language.graph.Structure X] [Language.graph.Structure Y]
    (u : X ↪[Language.graph] Y) (a b : X) :
    RelMap Language.adj ![u a, u b] ↔ RelMap Language.adj ![a, b] := by
  have h : ⇑u ∘ ![a, b] = ![u a, u b] := (FinVec.map_eq u ![a, b]).symm
  rw [← h]
  exact u.map_rel Language.adj ![a, b]

/-- Convert an embedding of the graph underlying a model of the theory of simple graphs into an
embedding in the language of graphs. -/
def Embedding.toLanguageEmbeddingOfModel {V W : Type*} [Language.graph.Structure V]
    [V ⊨ Language.Theory.simpleGraph] {H : SimpleGraph W}
    (e : Language.simpleGraphOfStructure V ↪g H) :
    letI := H.structure
    V ↪[Language.graph] W :=
  letI := H.structure
  { toEmbedding := e.toEmbedding
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun
      | .adj, x => by
        have hx : x = ![x 0, x 1] := (FinVec.etaExpand_eq x).symm
        rw [SimpleGraph.relMap_adj]
        -- Function composition evaluates the composite at either index.
        refine e.map_rel_iff.trans ?_
        rw [simpleGraphOfStructure_adj, ← hx] }

/-- The language embedding induced by an embedding of the underlying graph acts as that graph
embedding. -/
@[simp]
theorem Embedding.toLanguageEmbeddingOfModel_apply {V W : Type*} [Language.graph.Structure V]
    [V ⊨ Language.Theory.simpleGraph] {H : SimpleGraph W}
    (e : Language.simpleGraphOfStructure V ↪g H) (v : V) :
    letI := H.structure
    e.toLanguageEmbeddingOfModel v = e v := (rfl)

/-- The graph embedding induced by an embedding of structures acts as the embedding of
structures. -/
@[simp]
theorem Embedding.ofLanguageEmbedding_apply
    (e : letI := G.structure; letI := H.structure; V ↪[Language.graph] W) (v : V) :
    letI := G.structure
    letI := H.structure
    ofLanguageEmbedding e v = e v := (rfl)

/-- Passing from a graph embedding to structures and back gives the same graph embedding. -/
@[simp]
theorem Embedding.ofLanguageEmbedding_toLanguageEmbedding (e : G ↪g H) :
    ofLanguageEmbedding e.toLanguageEmbedding = e := (rfl)

/-- Passing from an embedding of structures to graphs and back gives the same embedding of
structures. -/
@[simp]
theorem Embedding.toLanguageEmbedding_ofLanguageEmbedding
    (e : letI := G.structure; letI := H.structure; V ↪[Language.graph] W) :
    (ofLanguageEmbedding e : G ↪g H).toLanguageEmbedding = e := (rfl)

/-- The identity embedding of a graph is the identity embedding of its structure. -/
@[simp]
theorem Embedding.toLanguageEmbedding_refl :
    letI := G.structure
    (Embedding.refl : G ↪g G).toLanguageEmbedding =
      Language.Embedding.refl Language.graph V := (rfl)

/-- A composite of graph embeddings induces the composite of the embeddings of structures. -/
@[simp]
theorem Embedding.toLanguageEmbedding_comp (f : H ↪g K) (e : G ↪g H) :
    letI := G.structure
    letI := H.structure
    letI := K.structure
    (f.comp e).toLanguageEmbedding = f.toLanguageEmbedding.comp e.toLanguageEmbedding := (rfl)

/-- The identity embedding of the structure of a graph is the identity embedding of the graph. -/
@[simp]
theorem Embedding.ofLanguageEmbedding_refl :
    letI := G.structure
    ofLanguageEmbedding (Language.Embedding.refl Language.graph V) =
      (Embedding.refl : G ↪g G) := (rfl)

/-- A composite of embeddings of structures induces the composite of the graph embeddings. -/
@[simp]
theorem Embedding.ofLanguageEmbedding_comp
    (f : letI := H.structure; letI := K.structure; W ↪[Language.graph] X)
    (e : letI := G.structure; letI := H.structure; V ↪[Language.graph] W) :
    letI := G.structure
    letI := H.structure
    letI := K.structure
    (ofLanguageEmbedding (f.comp e) : G ↪g K) =
      (ofLanguageEmbedding f : H ↪g K).comp (ofLanguageEmbedding e : G ↪g H) := (rfl)

variable (G) in
/-- The structure of the subgraph induced on a substructure is the structure that the substructure
inherits. -/
theorem structure_induce (S : letI := G.structure; Language.graph.Substructure V) :
    letI := G.structure
    (G.induce (S : Set V)).structure =
      (Substructure.inducedStructure : Language.graph.Structure S) := by
  let := G.structure
  refine Structure.ext (Subsingleton.elim _ _) ?_
  funext n r x
  cases r
  exact propext <| (relMap_adj _ x).trans <| induce_adj.trans <|
    (relMap_adj G (S.subtype ∘ x)).symm.trans (S.subtype.map_rel adj x)

/-- Restricting a graph embedding to the subgraph induced on a substructure gives the same map as
restricting the embedding of structures to the substructure. The two structures on the substructure
are equal by `SimpleGraph.structure_induce`. -/
theorem Embedding.toLanguageEmbedding_comp_induce (e : G ↪g H)
    (S : letI := G.structure; Language.graph.Substructure V) :
    letI := G.structure
    letI := H.structure
    (letI := (G.induce (S : Set V)).structure;
      (e.comp (Embedding.induce (S : Set V))).toLanguageEmbedding.toEmbedding) =
      (e.toLanguageEmbedding.comp S.subtype).toEmbedding := (rfl)

/-- Restricting an embedding of structures to a substructure gives the same map as restricting the
graph embedding to the subgraph induced on the substructure. -/
theorem Embedding.ofLanguageEmbedding_comp_induce
    (e : letI := G.structure; letI := H.structure; V ↪[Language.graph] W)
    (S : letI := G.structure; Language.graph.Substructure V) :
    letI := G.structure
    letI := H.structure
    ((ofLanguageEmbedding e : G ↪g H).comp (Embedding.induce (S : Set V))).toEmbedding =
      (e.comp S.subtype).toEmbedding := (rfl)

/-- Two simple graphs are isomorphic as structures in the language of graphs exactly when they are
isomorphic as graphs. -/
theorem nonempty_languageEquiv_iff :
    (letI := G.structure; letI := H.structure; Nonempty (V ≃[Language.graph] W)) ↔
      Nonempty (G ≃g H) :=
  letI := G.structure
  letI := H.structure
  -- In `SimpleGraph.structure` the adjacency symbol on `![a, b]` is interpreted as `Adj a b`.
  ⟨fun ⟨e⟩ => ⟨⟨e.toEquiv, fun {a b} => e.map_rel Language.adj ![a, b]⟩⟩,
    fun ⟨e⟩ => ⟨e.toLanguageEquiv⟩⟩

variable (G H) in
/-- Two tuples of vertices have the same atomic type in the language of graphs exactly when they
have the same equalities and the same adjacencies between their entries. -/
theorem sameAtomicType_iff {n : ℕ} (a : Fin n → V) (b : Fin n → W) :
    letI := G.structure
    letI := H.structure
    TauCeti.SameAtomicType (L := Language.graph) a b ↔
      (∀ i j, a i = a j ↔ b i = b j) ∧ ∀ i j, G.Adj (a i) (a j) ↔ H.Adj (b i) (b j) := by
  let := G.structure
  let := H.structure
  rw [TauCeti.sameAtomicType_iff]
  refine and_congr_right fun _ => ⟨fun h i j => h Language.adj ![i, j], fun h => ?_⟩
  rintro _ ⟨⟩ f
  exact h (f 0) (f 1)

end SimpleGraph

namespace Setoid

open SimpleGraph

variable {r : Setoid V} {s : Setoid W}

variable (r s) in
/-- Two tuples have the same atomic type in the graphs of equivalence relations exactly when they
have the same equalities and the same relations between their entries. -/
theorem sameAtomicType_fromRel_iff {n : ℕ} (a : Fin n → V) (b : Fin n → W) :
    letI := (fromRel r).structure
    letI := (fromRel s).structure
    TauCeti.SameAtomicType (L := Language.graph) a b ↔
      (∀ i j, a i = a j ↔ b i = b j) ∧ ∀ i j, r (a i) (a j) ↔ s (b i) (b j) := by
  rw [SimpleGraph.sameAtomicType_iff]
  refine and_congr_right fun heq => forall₂_congr fun i j => ?_
  by_cases h : a i = a j
  · simp [h, (heq i j).mp h]
  · simp [h, mt (heq i j).mpr h, r.comm' (x := a j), s.comm' (x := b j)]

variable (r s) in
/-- The graphs of two equivalence relations are isomorphic structures in the language of graphs
exactly when the relations are isomorphic. -/
theorem nonempty_equiv_fromRel_iff :
    (letI := (fromRel r).structure; letI := (fromRel s).structure
      Nonempty (V ≃[Language.graph] W)) ↔ Nonempty (⇑r ≃r ⇑s) := by
  let := (fromRel r).structure
  let := (fromRel s).structure
  refine ⟨fun ⟨f⟩ => ⟨⟨f.toEquiv, fun {x y} => ?_⟩⟩, fun ⟨e⟩ =>
    ⟨Iso.toLanguageEquiv ⟨e.toEquiv, fun {_ _} => by
      simp only [fromRel_adj, RelIso.coe_fn_toEquiv, ne_eq, e.injective.eq_iff,
        e.map_rel_iff]⟩⟩⟩
  -- The pair `![x, y]` and its image under `f` have the same atomic type.
  have h : TauCeti.SameAtomicType (L := Language.graph) ![x, y] (f ∘ ![x, y]) :=
    (TauCeti.sameAtomicType_iff _ _).mpr
      ⟨fun _ _ => f.injective.eq_iff.symm, fun R g => (f.map_rel R _).symm⟩
  exact (((sameAtomicType_fromRel_iff r s _ _).mp h).2 0 1).symm

end Setoid
