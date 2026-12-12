/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Colour graphs of edge labellings

For an edge labelling `C` of a graph and a label `k`, Mathlib's `C.labelGraph k` is the graph of
the edges labelled `k`. The degrees of these graphs at a vertex sum to the size of its
neighbourhood in the original graph (`SimpleGraph.EdgeLabeling.sum_degree_labelGraph`), which is
`Fintype.card V - 1` for a complete graph on a finite vertex type. For two colours on a complete
graph, the graph of colour `0` is the complement of the graph of colour `1`
(`SimpleGraph.TopEdgeLabeling.labelGraph_zero_eq_compl`).

This file also computes colour graphs for two operations on labellings: pulling a labelling back
along a graph homomorphism (`SimpleGraph.EdgeLabeling.pullback`), which gives the pulled-back graph
intersected with the source graph, with the special cases of a graph embedding and of restricting
a labelling of the complete graph along an injection of vertices
(`SimpleGraph.TopEdgeLabeling.pullback`); and composing with an injective map of labels
(`SimpleGraph.EdgeLabeling.compRight`), which keeps the graph of each label. These are the facts
needed to move monochromatic cliques between colourings, as in Ramsey theory.

Finally, it counts colourings of a finite complete graph with a prescribed monochromatic set: a set
`s` of vertices is a clique of colour `k` exactly when the `(#s).choose 2` edges inside `s`
(`SimpleGraph.card_edgeFinset_top_inter_sym2`) all have colour `k`, so a proportion
`card K ^ (-(#s).choose 2)` of all colourings make `s` a clique of colour `k`
(`SimpleGraph.card_isClique_labelGraph_mul_pow`). This is the count behind Erdős's lower bound for
Ramsey numbers.
-/

public section

open Finset

namespace SimpleGraph

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {K K' : Type*}

/-- The degrees at a vertex of all colour graphs of an edge labelling sum to the cardinality of
its neighbourhood in the original graph. -/
@[simp]
theorem EdgeLabeling.sum_degree_labelGraph [Fintype K] (C : EdgeLabeling G K) (v : V)
    [∀ k, Fintype ((C.labelGraph k).neighborSet v)] :
    ∑ k, (C.labelGraph k).degree v = (G.neighborSet v).ncard := by
  classical
  have hfinite : (G.neighborSet v).Finite := by
    rw [← C.iSup_labelGraph, neighborSet_iSup]
    exact Set.finite_iUnion fun k ↦ Set.toFinite ((C.labelGraph k).neighborSet v)
  let := hfinite.fintype
  simp only [ncard_neighborSet, ← card_neighborFinset_eq_degree]
  rw [← card_biUnion fun k _ l _ hkl ↦
    SimpleGraph.disjoint_neighborFinset_of_disjoint (C.labelGraph k) (C.labelGraph l) v
      (EdgeLabeling.pairwise_disjoint_labelGraph hkl)]
  congr 1
  simp only [neighborFinset_def, ← Set.toFinset_iUnion, ← SimpleGraph.neighborSet_iSup,
    C.iSup_labelGraph]

/-- Relabelling the edges along an injective map of labels does not change the graph of the edges
of a given label. -/
theorem EdgeLabeling.labelGraph_compRight_of_injective (C : EdgeLabeling G K) {g : K → K'}
    (hg : Function.Injective g) (k : K) : (C.compRight g).labelGraph (g k) = C.labelGraph k := by
  ext x y
  simp [EdgeLabeling.labelGraph_adj, hg.eq_iff]

/-- The graph of the edges of label `k` of a labelling pulled back along a graph homomorphism
`f : G' →g G` consists of the edges of `G'` whose image under `f` has label `k`. -/
theorem EdgeLabeling.labelGraph_pullback (C : EdgeLabeling G K) (f : G' →g G) (k : K) :
    (C.pullback f).labelGraph k = G' ⊓ (C.labelGraph k).comap f := by
  ext x y
  have hf (h : G'.Adj x y) : f.mapEdgeSet ⟨s(x, y), h⟩ = ⟨s(f x, f y), f.map_adj h⟩ :=
    Subtype.ext (Hom.mapEdgeSet_coe ..)
  simp only [EdgeLabeling.labelGraph_adj, EdgeLabeling.pullback_apply, inf_adj, comap_adj]
  exact ⟨fun ⟨h, hk⟩ ↦ ⟨h, f.map_adj h, hf h ▸ hk⟩, fun ⟨h, _, hk⟩ ↦ ⟨h, hf h ▸ hk⟩⟩

/-- The graph of the edges of label `k` of a labelling pulled back along a graph embedding is the
pullback of the graph of the edges of label `k`. -/
theorem EdgeLabeling.labelGraph_pullback_toRelHom (C : EdgeLabeling G K) (f : G' ↪g G) (k : K) :
    (C.pullback f.toRelHom).labelGraph k = (C.labelGraph k).comap f := by
  rw [labelGraph_pullback, RelEmbedding.coe_toRelHom, inf_eq_right]
  exact fun x y h ↦ f.map_adj_iff.1 (C.labelGraph_le h)

/-- The graph of the edges of label `k` of a labelling restricted along an injection of vertices is
the pullback of the graph of the edges of label `k`. -/
@[simp]
theorem TopEdgeLabeling.labelGraph_pullback (C : TopEdgeLabeling V K) (f : V' ↪ V) (k : K) :
    (C.pullback f).labelGraph k = (C.labelGraph k).comap f := by
  simp [EdgeLabeling.labelGraph_pullback]

/-- In a two-colouring of the edges of a complete graph, the graph of the edges of colour `0` is the
complement of the graph of the edges of colour `1`. -/
theorem TopEdgeLabeling.labelGraph_zero_eq_compl (C : TopEdgeLabeling V (Fin 2)) :
    C.labelGraph 0 = (C.labelGraph 1)ᶜ := by
  classical
  conv_lhs => rw [← C.labelGraph_toTopEdgeLabeling]
  exact toTopEdgeLabeling_labelGraph_compl _

/-- In a colouring of the edges of the complete graph on a finite vertex type, a set `s` of vertices
is a clique of colour `k` exactly when the `(#s).choose 2` edges inside `s` all have colour `k`, so
`card K ^ ((card V).choose 2 - (#s).choose 2)` colourings make `s` a clique of colour `k`. This is
stated multiplicatively, without truncated subtraction. -/
theorem card_isClique_labelGraph_mul_pow [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (s : Finset V) (k : K) :
    #{C : TopEdgeLabeling V K | (C.labelGraph k).IsClique (s : Set V)} *
        Fintype.card K ^ (#s).choose 2 =
      Fintype.card K ^ (Fintype.card V).choose 2 := by
  set E := ({e : (⊤ : SimpleGraph V).edgeSet | (e : Sym2 V) ∈ s.sym2} : Finset _)
  have hC (C : TopEdgeLabeling V K) :
      (C.labelGraph k).IsClique (s : Set V) ↔ ∀ e ∈ E, C e = k := by
    simp only [isClique_iff, Set.Pairwise, mem_coe, TopEdgeLabeling.labelGraph_adj, E,
      mem_filter, mem_univ, true_and, Subtype.forall]
    refine ⟨fun h e he hs ↦ ?_, fun h x hx y hy hxy ↦ ⟨hxy, h _ _ (mk_mem_sym2_iff.2 ⟨hx, hy⟩)⟩⟩
    induction e using Sym2.inductionOn with
    | mk x y =>
      obtain ⟨_, hk⟩ := h (mk_mem_sym2_iff.1 hs).1 (mk_mem_sym2_iff.1 hs).2 (by simpa using he)
      exact hk
  -- `EdgeLabeling` is a `def` for `G.edgeSet → K`, and Mathlib's `Fintype` instance on it is the
  -- one for that function type. This proof relies on that unfolding: it counts the colourings as a
  -- finset of functions on the edge set via `Equiv.refl` and `Fintype.mem_piFinset`.
  have hcard : #{C : TopEdgeLabeling V K | (C.labelGraph k).IsClique (s : Set V)} =
      #(Fintype.piFinset fun e ↦ if e ∈ E then {k} else univ) := by
    refine card_equiv (Equiv.refl ((⊤ : SimpleGraph V).edgeSet → K)) fun C ↦ ?_
    simp only [mem_filter, mem_univ, true_and, hC, Fintype.mem_piFinset]
    refine ⟨fun h e ↦ ?_, fun h e he ↦ ?_⟩
    · split_ifs with he
      · exact mem_singleton.2 (h e he)
      · exact mem_univ _
    · have := h e
      simp only [he, ↓reduceIte, mem_singleton] at this
      exact this
  -- The edges inside `s` number `(#s).choose 2`, and all edges number `(card V).choose 2`.
  have hE : #E = (#s).choose 2 := by
    rw [← card_edgeFinset_top_inter_sym2, ← card_map (Function.Embedding.subtype _)]
    congr 1
    ext e
    simp [E, and_comm]
  have htop : Fintype.card (⊤ : SimpleGraph V).edgeSet = (Fintype.card V).choose 2 := by
    rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  -- Each edge outside `s` has `card K` colours and each edge inside `s` has one.
  have hprod : #(Fintype.piFinset fun e ↦ if e ∈ E then {k} else univ) =
      Fintype.card K ^ #Eᶜ := by
    simp [Fintype.card_piFinset, apply_ite, prod_ite, filter_not, compl_eq_univ_sdiff]
  rw [hcard, hprod, ← hE, ← pow_add, card_compl_add_card, htop]

end SimpleGraph
