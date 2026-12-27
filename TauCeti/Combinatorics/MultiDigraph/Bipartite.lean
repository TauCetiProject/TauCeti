/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.Neighborhood
public import Mathlib.Data.Fintype.Sum

/-!
# Bipartite multidigraphs

For maps `s : E → V` and `t : E → W`, the multidigraph `TauCeti.MultiDigraph.ofBipartite s t` has
the vertices `V ⊕ W` and an arc from the left vertex `s e` to the right vertex `t e` for every
`e : E`. This file computes its out-degrees and the out-neighbours of arbitrary vertex sets. For
`s = G.src` and `t = G.tgt` it is the double cover of `G`.

A multidigraph is left-regular bipartite when its vertices are split into a left part `L` and its
complement, both with `n` vertices, every edge joins the two parts, and every left vertex has
out-degree `r`. For `ofBipartite s t` this is a statement about the sizes of `V`, `W` and the fibres
of `s` (`TauCeti.MultiDigraph.isLeftRegularBipartite_ofBipartite_iff`).

## Main definitions

* `TauCeti.MultiDigraph.IsBipartiteWithLeft`: every edge crosses the given bipartition.
* `TauCeti.MultiDigraph.ofBipartite`: the bipartite multidigraph with given left and right ends.
* `TauCeti.MultiDigraph.IsLeftRegularBipartite`: bipartite with left part `L`, with `n` vertices in
  each part and out-degree `r` at every left vertex.

## References

* S. Herbert, *Lean formalisation of elements of the theory of expander graphs*, abridged version of
  an MSc dissertation, Imperial College London, Definitions 25–27,
  <https://github.com/sjh227/LeanExpanderGraph/blob/main/Formalising_Expander_Graphs.pdf>.
* S. Herbert, *LeanExpanderGraph*, the accompanying Lean code,
  <https://github.com/sjh227/LeanExpanderGraph>. The bipartite notion with an explicit left part
  follows its `isBipartite_n_r_vleft`.
-/

public section

open Finset

namespace TauCeti

namespace MultiDigraph

variable {V W E : Type*}

/-- A set `L` is a left part if every edge has exactly one endpoint in `L`. -/
def IsBipartiteWithLeft (G : MultiDigraph V E) (L : Finset V) : Prop :=
  ∀ e, G.src e ∈ L ↔ G.tgt e ∉ L

theorem isBipartiteWithLeft_iff {G : MultiDigraph V E} {L : Finset V} :
    G.IsBipartiteWithLeft L ↔ ∀ e, (G.src e ∈ L ↔ G.tgt e ∉ L) :=
  Iff.rfl

/-- The bipartite multidigraph with left vertices `V`, right vertices `W` and edges `E`, in which
the edge `e` is an arc from the left vertex `s e` to the right vertex `t e`. -/
def ofBipartite (s : E → V) (t : E → W) : MultiDigraph (V ⊕ W) E where
  src e := .inl (s e)
  tgt e := .inr (t e)

variable (s : E → V) (t : E → W)

@[simp]
theorem ofBipartite_src (e : E) : (ofBipartite s t).src e = .inl (s e) := (rfl)

@[simp]
theorem ofBipartite_tgt (e : E) : (ofBipartite s t).tgt e = .inr (t e) := (rfl)

/-- A bipartite multidigraph determines the left and right ends of its edges. -/
@[simp]
theorem ofBipartite_inj {s s' : E → V} {t t' : E → W} :
    ofBipartite s t = ofBipartite s' t' ↔ s = s' ∧ t = t' := by
  simp [MultiDigraph.ext_iff, funext_iff]

variable [Fintype E] [DecidableEq V] [DecidableEq W]

@[simp]
theorem outDegree_ofBipartite_inl (v : V) :
    (ofBipartite s t).outDegree (.inl v) = #{e | s e = v} := by
  rw [← card_outEdges]
  congr 1
  ext e
  simp

@[simp]
theorem outDegree_ofBipartite_inr (w : W) : (ofBipartite s t).outDegree (.inr w) = 0 := by
  simp [outDegree_eq_zero_iff]

/-- Only left vertices in `S` contribute out-neighbours. These are the right ends of the edges
whose left end belongs to `S`. -/
@[simp]
theorem outNeighborFinset_ofBipartite (S : Finset (V ⊕ W)) :
    (ofBipartite s t).outNeighborFinset S =
      (({e | Sum.inl (s e) ∈ S} : Finset E).image t).map .inr := by
  ext (v | w) <;> simp

variable [Fintype V]

/-- `G.IsLeftRegularBipartite L n r` says that `G` is a bipartite multidigraph with left part `L`,
that both parts have `n` vertices, and that every left vertex has out-degree `r`, counting parallel
edges separately. Nothing is asked of the degrees of the right vertices. -/
structure IsLeftRegularBipartite (G : MultiDigraph V E) (L : Finset V) (n r : ℕ) : Prop where
  /-- The left part has `n` vertices. -/
  card_left : #L = n
  /-- The right part has `n` vertices. -/
  card_compl_left : #Lᶜ = n
  /-- Every edge joins the two parts. -/
  src_mem_iff (e : E) : G.src e ∈ L ↔ G.tgt e ∉ L
  /-- Every left vertex has out-degree `r`. -/
  outDegree_eq {v : V} (hv : v ∈ L) : G.outDegree v = r

/-- Forgetting size and degree constraints leaves a bipartition. -/
theorem IsLeftRegularBipartite.isBipartiteWithLeft {G : MultiDigraph V E} {L : Finset V}
    {n r : ℕ} (h : G.IsLeftRegularBipartite L n r) : G.IsBipartiteWithLeft L :=
  h.src_mem_iff

variable [Fintype W] {s t} {n r : ℕ}

/-- `ofBipartite s t` is bipartite with left part `V`, with `n` vertices in each part and out-degree
`r` at the left vertices, exactly when `V` and `W` have `n` elements and the fibres of `s` have
`r` elements. -/
theorem isLeftRegularBipartite_ofBipartite_iff :
    (ofBipartite s t).IsLeftRegularBipartite (univ.map .inl) n r ↔
      Fintype.card V = n ∧ Fintype.card W = n ∧ ∀ v, #{e | s e = v} = r := by
  have hcompl : #((univ : Finset V).map (.inl : V ↪ V ⊕ W))ᶜ = Fintype.card W := by
    simp [card_compl]
  refine ⟨fun h ↦ ⟨by simpa using h.card_left, hcompl ▸ h.card_compl_left, fun v ↦ ?_⟩,
    fun ⟨hV, hW, hr⟩ ↦ ⟨by simpa using hV, hcompl.trans hW, by simp, ?_⟩⟩
  · simpa using h.outDegree_eq (v := .inl v) (by simp)
  · rintro (v | w) hv
    · simpa using hr v
    · simp at hv

end MultiDigraph

end TauCeti
