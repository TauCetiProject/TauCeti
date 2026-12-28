/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.Bipartite
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Preimage

/-!
# Vertex expansion of multidigraphs

A multidigraph is a `(K, A)` vertex expander when every set `S` of at most `K` vertices has at
least `A * #S` distinct out-neighbours. In the bipartite version the vertices are split into a left
part `L` and its complement, both with `n` vertices, every left vertex has out-degree `r`, and only
sets of left vertices are asked to expand. The parameters `K` and `A` are real numbers.

For the bipartite multidigraph `TauCeti.MultiDigraph.ofBipartite s t` with left ends `s : E → V` and
right ends `t : E → W`, bipartite expansion is a statement about the images under `t` of the sets
`{e | s e ∈ S}` (`TauCeti.MultiDigraph.isBipartiteVertexExpander_ofBipartite_iff`).

The two notions are related by the double cover, which has a left and a right copy of every vertex
and an arc from the left copy of `u` to the right copy of `v` for every arc from `u` to `v`. A
multidigraph with all out-degrees `r` is a `(K, A)` vertex expander exactly when its double cover is
a bipartite `(K, A)` vertex expander
(`TauCeti.MultiDigraph.isBipartiteVertexExpander_ofBipartite_src_tgt_iff`).

## Main definitions

* `TauCeti.MultiDigraph.IsVertexExpander`: `(K, A)` vertex expansion.
* `TauCeti.MultiDigraph.IsBipartiteVertexExpander`: `(K, A)` vertex expansion from the left part of
  a bipartite multidigraph with `n` vertices in each part and out-degree `r` at every left vertex.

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

open Finset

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

/-- When singletons are within the size bound, each vertex has at least `A` out-neighbours. -/
theorem IsVertexExpander.le_card_outNeighborFinset (h : G.IsVertexExpander K A) (hK : 1 ≤ K)
    (v : V) : A ≤ #(G.outNeighborFinset {v}) := by
  simpa using h {v} (by simpa using hK)

/-- Expansion up to size one is equivalent to a lower bound on each vertex's neighbourhood. -/
theorem isVertexExpander_one_iff :
    G.IsVertexExpander 1 A ↔ ∀ v, A ≤ #(G.outNeighborFinset {v}) := by
  refine ⟨fun h ↦ h.le_card_outNeighborFinset le_rfl, fun h S hS ↦ ?_⟩
  have hc : #S ≤ 1 := by exact_mod_cast hS
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hs | hs
  · simp [Finset.card_eq_zero.1 hs]
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    simpa using h v

/-- A sink prevents positive expansion whenever the size bound includes singletons. -/
theorem not_isVertexExpander_of_outDegree_eq_zero {v : V} (hv : G.outDegree v = 0)
    (hK : 1 ≤ K) (hA : 0 < A) : ¬ G.IsVertexExpander K A := by
  intro h
  have hc : #(G.outNeighborFinset {v}) = 0 := by
    simpa [hv] using G.card_outNeighborFinset_le {v}
  exact hA.not_ge (by simpa [hc] using h.le_card_outNeighborFinset hK v)

variable [Fintype V] {L : Finset V} {n r : ℕ}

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

/- A single edge from `0` to `1` on two vertices is a `(1, 1)` bipartite vertex expander with left
part `{0}`, in the class `Bip(1, 1)`. -/
example :
    (⟨fun _ ↦ 0, fun _ ↦ 1⟩ : MultiDigraph (Fin 2) Unit).IsBipartiteVertexExpander {0} 1 1 1 1 := by
  refine ⟨⟨rfl, by rw [card_compl, card_singleton, Fintype.card_fin], by simp,
    fun {u} hu ↦ ?_⟩, fun {S} hS _ ↦ ?_⟩
  · rw [← card_outEdges, card_eq_one]
    exact ⟨(), by ext; simp [mem_singleton.1 hu]⟩
  · rcases subset_singleton_iff.1 hS with rfl | rfl
    · simp
    · have h1 : (⟨fun _ ↦ 0, fun _ ↦ 1⟩ : MultiDigraph (Fin 2) Unit).outNeighborFinset {0} =
          {1} := by
        ext w
        simp [eq_comm]
      simp [h1]

end Expansion

section OfBipartite

variable [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
  {s : E → V} {t : E → W} {n r : ℕ} {K A : ℝ}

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
