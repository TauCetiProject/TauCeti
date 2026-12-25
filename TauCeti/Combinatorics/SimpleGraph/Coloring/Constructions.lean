/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Constructions of colourings

Extension and splitting rules and an optimality criterion for colourings.

An independent set can take one new colour: if a set `s` of
vertices is independent and the subgraph induced on its complement is `k`-colourable, then the
graph is `(k + 1)`-colourable (`SimpleGraph.IsIndepSet.colorable_succ`). A vertex with fewer than
`k` neighbours can take a colour none of them has: if the rest of the graph is `k`-colourable, so
is the graph (`SimpleGraph.Colorable.of_induce_compl_singleton_of_degree_lt`). A vertex whose
neighbours are all neighbours of another vertex `v` can take the colour of `v`
(`SimpleGraph.Colorable.of_induce_compl_singleton_of_neighborSet_subset`).
A `k`-clique missing two colours of a `k`-colouring of `G - w` contains `w`, and the two colours
agree (`SimpleGraph.IsNClique.eq_and_mem_of_coloring_induce_compl`).

If the finite colour type of a colouring also indexes a clique, the colouring is optimal
and the graph can be coloured with as many colours as its clique number
(`SimpleGraph.Coloring.colorable_cliqueNum_of_hom`).

A graph with no edge between a set of vertices and its complement can be coloured on the two sets
separately (`SimpleGraph.colorable_iff_induce_and_induce_compl`).
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- If a set `s` of vertices is independent and the subgraph induced on its complement can be
coloured with `k` colours, then the graph can be coloured with `k + 1` colours: the vertices of
`s` take the new colour. -/
theorem IsIndepSet.colorable_succ {s : Set V} (hs : G.IsIndepSet s)
    (h : (G.induce sᶜ).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := h
  let f : V → Option (Fin k) := fun v ↦ if hv : v ∈ s then none else some (c ⟨v, hv⟩)
  refine (Coloring.mk f fun {u v} huv ↦ ?_).colorable.mono (by simp)
  simp only [f]
  split_ifs with hu hv hv
  · exact (hs hu hv huv.ne huv).elim
  · exact (Option.some_ne_none _).symm
  · exact Option.some_ne_none _
  · exact fun h ↦ c.valid (induce_adj.2 huv) (Option.some.inj h)

/-- If the graph obtained by deleting a vertex `v` can be coloured with `k` colours and `v` has
fewer than `k` neighbours, then the graph can be coloured with `k` colours: some colour is not
used on the neighbours of `v`, and `v` takes it. -/
theorem Colorable.of_induce_compl_singleton_of_degree_lt {v : V} [Fintype (G.neighborSet v)]
    (h : (G.induce {v}ᶜ).Colorable k) (hv : G.degree v < k) : G.Colorable k := by
  classical
  obtain ⟨c⟩ := h
  -- a colour that no neighbour of `v` has
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((G.neighborFinset v).subtype (· ∈ ({v}ᶜ : Set V))).image c) (t := Finset.univ)
    (Finset.card_image_le.trans_lt (by
      rw [Finset.card_subtype, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_filter_le _ _).trans_lt (by rwa [card_neighborFinset_eq_degree])))
  have hn (w : V) (hw : w ≠ v) (hvw : G.Adj v w) : c ⟨w, hw⟩ ≠ i := fun h ↦
    hi (Finset.mem_image.2 ⟨⟨w, hw⟩, by simpa using hvw, h⟩)
  refine ⟨Coloring.mk (fun a ↦ if ha : a = v then i else c ⟨a, ha⟩) fun {a b} hab ↦ ?_⟩
  split_ifs with ha hb hb
  · exact absurd (ha.trans hb.symm) hab.ne
  · subst ha
    exact (hn b hb hab).symm
  · subst hb
    exact hn a ha hab.symm
  · exact c.valid (induce_adj.2 hab)

/-- If the graph obtained by deleting a vertex `u` can be coloured with `k` colours and every
neighbour of `u` is a neighbour of another vertex `v`, then the graph can be coloured with `k`
colours: `u` takes the colour of `v`. Such vertices `u` and `v` are not adjacent, since `v` is not
a neighbour of itself. -/
theorem Colorable.of_induce_compl_singleton_of_neighborSet_subset {u v : V}
    (h : (G.induce {u}ᶜ).Colorable k) (huv : u ≠ v) (hsub : G.neighborSet u ⊆ G.neighborSet v) :
    G.Colorable k := by
  classical
  -- fold `u` onto `v`: this map is a homomorphism to `G - u`
  refine h.of_hom ⟨fun x ↦ if hx : x = u then ⟨v, huv.symm⟩ else ⟨x, hx⟩, fun {a b} hab ↦ ?_⟩
  rw [induce_adj]
  split_ifs with ha hb hb
  · exact absurd (ha.trans hb.symm) hab.ne
  · subst ha
    exact hsub hab
  · subst hb
    exact (hsub hab.symm).symm
  · exact hab

/-- Let `c` colour `G - w` with `k` colours and let `S` be a `k`-clique of `G`. If no vertex of `S`
other than `w` has colour `a`, and none has colour `b`, then `a = b` and `w ∈ S`. -/
theorem IsNClique.eq_and_mem_of_coloring_induce_compl {w : V} {S : Finset V}
    (hS : G.IsNClique k S) (c : (G.induce {w}ᶜ).Coloring (Fin k)) {a b : Fin k}
    (ha : ∀ x (hx : x ≠ w), x ∈ S → c ⟨x, hx⟩ ≠ a) (hb : ∀ x (hx : x ≠ w), x ∈ S → c ⟨x, hx⟩ ≠ b) :
    a = b ∧ w ∈ S := by
  classical
  -- colour `w` with `b`: this colouring of `S` is injective, so it takes the colour `a`
  let g (x : V) : Fin k := if hx : x = w then b else c ⟨x, hx⟩
  have hinj : Set.InjOn g S := fun x hx y hy hxy ↦ by
    by_contra hne
    unfold g at hxy
    split_ifs at hxy with hxw hyw hyw
    · exact hne (hxw.trans hyw.symm)
    · exact hb y hyw hy hxy.symm
    · exact hb x hxw hx hxy
    · have hadj : (G.induce {w}ᶜ).Adj ⟨x, hxw⟩ ⟨y, hyw⟩ := induce_adj.2 (hS.isClique hx hy hne)
      exact c.valid hadj hxy
  obtain ⟨x, hx, hxa⟩ := Finset.surjOn_of_injOn_of_card_le g
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) hinj (by simp [hS.card_eq])
    (Finset.mem_coe.2 (Finset.mem_univ a))
  unfold g at hxa
  split_ifs at hxa with hxw
  · exact ⟨hxa.symm, by rwa [← hxw]⟩
  · exact (ha x hxw hx hxa).elim

/-- A colouring by a finite type indexing a clique gives a colouring with as many colours
as the clique number. -/
theorem Coloring.colorable_cliqueNum_of_hom {α : Type*} [Finite α] (c : G.Coloring α)
    (f : completeGraph α →g G) : G.Colorable G.cliqueNum := by
  have := Fintype.ofFinite α
  rw [cliqueNum_eq_of_hom_of_hom c f, completeGraph_eq_top, cliqueNum_top,
    Nat.card_eq_fintype_card]
  exact c.colorable

/-- A graph with no edge between `s` and its complement is `k`-colourable exactly when the graphs
induced on `s` and on the complement are. -/
theorem colorable_iff_induce_and_induce_compl {s : Set V}
    (h : ∀ v ∈ s, ∀ w ∉ s, ¬G.Adj v w) :
    G.Colorable k ↔ (G.induce s).Colorable k ∧ (G.induce sᶜ).Colorable k := by
  classical
  exact (colorable_congr (Iso.sumInduceCompl G s h)).symm.trans colorable_sum

end SimpleGraph
