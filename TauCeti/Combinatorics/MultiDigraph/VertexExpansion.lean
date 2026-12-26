/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.Neighborhood
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Preimage

/-!
# Vertex expansion of multidigraphs

A multidigraph is a `(K, A)` vertex expander when every set `S` of at most `K` vertices has at
least `A * #S` distinct out-neighbours. In the bipartite version the vertices are split into a left
part `L` and its complement, both with `n` vertices, every left vertex has out-degree `r`, and only
sets of left vertices are asked to expand. The parameters `K` and `A` are real numbers.

Bipartite multidigraphs are built by `TauCeti.MultiDigraph.ofBipartite`: for maps `s : E → V` and
`t : E → W` it has the vertices `V ⊕ W` and an arc from the left vertex `s e` to the right vertex
`t e` for every `e : E`. For it, bipartite expansion is a statement about the images under `t` of
the sets `{e | s e ∈ S}` (`TauCeti.MultiDigraph.isBipartiteVertexExpander_ofBipartite_iff`).

The two notions are related by the double cover, which has a left and a right copy of every vertex
and an arc from the left copy of `u` to the right copy of `v` for every arc from `u` to `v`. A
multidigraph with all out-degrees `r` is a `(K, A)` vertex expander exactly when its double cover is
a bipartite `(K, A)` vertex expander
(`TauCeti.MultiDigraph.isBipartiteVertexExpander_ofBipartite_src_tgt_iff`).

## Main definitions

* `TauCeti.MultiDigraph.IsVertexExpander`: `(K, A)` vertex expansion.
* `TauCeti.MultiDigraph.IsLeftRegularBipartite`: bipartite with left part `L`, with `n` vertices in
  each part and out-degree `r` at every left vertex.
* `TauCeti.MultiDigraph.IsBipartiteVertexExpander`: `(K, A)` vertex expansion from the left part of
  such a multidigraph.
* `TauCeti.MultiDigraph.ofBipartite`: the bipartite multidigraph with given left and right ends.

## References

* S. Vadhan, *Pseudorandomness*, lecture notes for CS225, Harvard University, Spring 2009,
  Chapter 4, Definitions 4.1 and 4.3,
  <https://people.seas.harvard.edu/~salil/cs225/spring09/lecnotes/Chap4.pdf>.
* S. Herbert, *Lean formalisation of elements of the theory of expander graphs*, abridged version of
  an MSc dissertation, Imperial College London, Definitions 25–27,
  <https://github.com/sjh227/LeanExpanderGraph/blob/main/Formalising_Expander_Graphs.pdf>.
* S. Herbert, *LeanExpanderGraph*, the accompanying Lean code,
  <https://github.com/sjh227/LeanExpanderGraph>. The bipartite notion with an explicit left part
  follows its `isBipartite_n_r_vleft` and `isBipartiteVertexExpander`.
-/

public section

open Finset Function

namespace TauCeti

namespace MultiDigraph

variable {V W E : Type*} [Fintype E]

section Expansion

variable [DecidableEq V] {G : MultiDigraph V E} {K K' A A' : ℝ}

/-- A multidigraph is a `(K, A)` vertex expander if every set `S` of at most `K` vertices has at
least `A * #S` distinct out-neighbours. -/
def IsVertexExpander (G : MultiDigraph V E) (K A : ℝ) : Prop :=
  ∀ S : Finset V, #S ≤ K → A * #S ≤ #(G.outNeighborFinset S)

theorem isVertexExpander_iff :
    G.IsVertexExpander K A ↔ ∀ S : Finset V, #S ≤ K → A * #S ≤ #(G.outNeighborFinset S) :=
  Iff.rfl

/-- Vertex expansion is inherited by smaller parameters. -/
theorem IsVertexExpander.mono (h : G.IsVertexExpander K A) (hK : K' ≤ K) (hA : A' ≤ A) :
    G.IsVertexExpander K' A' := fun S hS ↦
  (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)).trans (h S (hS.trans hK))

variable [Fintype V] {L : Finset V} {n r : ℕ}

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

/-- `G.IsBipartiteVertexExpander L n r K A` says that `G` is a bipartite multidigraph with left part
`L`, with `n` vertices in each part and out-degree `r` at every left vertex, in which every set `S`
of at most `K` left vertices has at least `A * #S` distinct out-neighbours. -/
structure IsBipartiteVertexExpander (G : MultiDigraph V E) (L : Finset V) (n r : ℕ) (K A : ℝ) : Prop
    extends G.IsLeftRegularBipartite L n r where
  /-- Every set of at most `K` left vertices expands by the factor `A`. -/
  mul_card_le {S : Finset V} (hS : S ⊆ L) (hK : #S ≤ K) : A * #S ≤ #(G.outNeighborFinset S)

/-- Bipartite vertex expansion is inherited by smaller parameters. -/
theorem IsBipartiteVertexExpander.mono (h : G.IsBipartiteVertexExpander L n r K A) (hK : K' ≤ K)
    (hA : A' ≤ A) : G.IsBipartiteVertexExpander L n r K' A' where
  toIsLeftRegularBipartite := h.toIsLeftRegularBipartite
  mul_card_le hS hSK := (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)).trans
    (h.mul_card_le hS (hSK.trans hK))

/-- A vertex expander is a bipartite vertex expander for each of its bipartitions with parts of
equal size and constant out-degree on the left. -/
theorem IsVertexExpander.isBipartiteVertexExpander (h : G.IsVertexExpander K A)
    (hL : G.IsLeftRegularBipartite L n r) : G.IsBipartiteVertexExpander L n r K A where
  toIsLeftRegularBipartite := hL
  mul_card_le _ := h _

end Expansion

section OfBipartite

omit [Fintype E] in
/-- The bipartite multidigraph with left vertices `V`, right vertices `W` and edges `E`, in which
the edge `e` is an arc from the left vertex `s e` to the right vertex `t e`. -/
def ofBipartite (s : E → V) (t : E → W) : MultiDigraph (V ⊕ W) E where
  src e := .inl (s e)
  tgt e := .inr (t e)

variable (s : E → V) (t : E → W)

omit [Fintype E] in
@[simp]
theorem ofBipartite_src (e : E) : (ofBipartite s t).src e = .inl (s e) := (rfl)

omit [Fintype E] in
@[simp]
theorem ofBipartite_tgt (e : E) : (ofBipartite s t).tgt e = .inr (t e) := (rfl)

omit [Fintype E] in
/-- A bipartite multidigraph determines the left and right ends of its edges. -/
@[simp]
theorem ofBipartite_inj {s s' : E → V} {t t' : E → W} :
    ofBipartite s t = ofBipartite s' t' ↔ s = s' ∧ t = t' := by
  simp [MultiDigraph.ext_iff, funext_iff]

variable [DecidableEq V] [DecidableEq W]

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

/-- The out-neighbours of a set `S` of left vertices are the right ends of the edges whose left end
is in `S`. -/
@[simp]
theorem outNeighborFinset_ofBipartite_map_inl (S : Finset V) :
    (ofBipartite s t).outNeighborFinset (S.map .inl) =
      (({e | s e ∈ S} : Finset E).image t).map .inr := by
  ext (v | w) <;> simp

variable [Fintype V] [Fintype W] {s t} {n r : ℕ} {K A : ℝ}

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

/-- Vertex expansion of `ofBipartite s t` from the left: every set `S` of at most `K` elements of
`V` has at least `A * #S` distinct right ends of edges with left end in `S`. -/
theorem isBipartiteVertexExpander_ofBipartite_iff :
    (ofBipartite s t).IsBipartiteVertexExpander (univ.map .inl) n r K A ↔
      (Fintype.card V = n ∧ Fintype.card W = n ∧ ∀ v, #{e | s e = v} = r) ∧
        ∀ S : Finset V, #S ≤ K → A * #S ≤ #(({e | s e ∈ S} : Finset E).image t) := by
  rw [← isLeftRegularBipartite_ofBipartite_iff (t := t)]
  refine ⟨fun h ↦ ⟨h.toIsLeftRegularBipartite, fun S hS ↦ ?_⟩, fun h ↦ ⟨h.1, fun {S} hS hK ↦ ?_⟩⟩
  · simpa using h.mul_card_le (S := S.map .inl) (map_subset_map.2 (subset_univ S)) (by simpa)
  · obtain ⟨S, -, rfl⟩ := subset_map_iff.1 hS
    simpa using h.2 S (by simpa using hK)

/-- **Double covers of vertex expanders.** The multidigraph `ofBipartite G.src G.tgt` is the double
cover of `G`, with an arc from the left copy of `u` to the right copy of `v` for every arc from `u`
to `v`. It is a bipartite `(K, A)` vertex expander of left degree `r` exactly when `G` has all
out-degrees equal to `r` and is a `(K, A)` vertex expander. -/
theorem isBipartiteVertexExpander_ofBipartite_src_tgt_iff {G : MultiDigraph V E} :
    (ofBipartite G.src G.tgt).IsBipartiteVertexExpander (univ.map .inl) (Fintype.card V) r K A ↔
      (∀ v, G.outDegree v = r) ∧ G.IsVertexExpander K A := by
  have hdeg (v : V) : #{e | G.src e = v} = G.outDegree v := by
    simpa using G.card_filter_src_mem {v}
  have hnbr (S : Finset V) :
      ({e | G.src e ∈ S} : Finset E).image G.tgt = G.outNeighborFinset S := by ext; simp
  simp [isBipartiteVertexExpander_ofBipartite_iff, isVertexExpander_iff, hdeg, hnbr]

end OfBipartite

end MultiDigraph

end TauCeti
