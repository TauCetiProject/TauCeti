/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Basic.Finite.Sum
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Constructions of colourings

Extension rules and an optimality criterion for colourings.

A colouring of the graph without an independent set `s` of vertices extends to the graph by giving
all of `s` one colour that no neighbour of `s` has (`SimpleGraph.IsIndepSet.extendColoring`). In
particular an independent set can take one new colour: if the subgraph induced on the complement of
`s` is `k`-colourable, then the graph is `(k + 1)`-colourable
(`SimpleGraph.IsIndepSet.colorable_succ`). A vertex with fewer than
`k` neighbours can take a colour none of them has: if the rest of the graph is `k`-colourable, so
is the graph (`SimpleGraph.Colorable.of_induce_compl_singleton_of_degree_lt`). A vertex whose
neighbours are all neighbours of another vertex `v` can take the colour of `v`
(`SimpleGraph.Colorable.of_induce_compl_singleton_of_neighborSet_subset`).
A `k`-clique missing two colours of a `k`-colouring of `G - w` contains `w`, and the two colours
agree (`SimpleGraph.IsNClique.eq_and_mem_of_coloring_induce_compl`).
A graph with no edge between a set of vertices and its complement can be coloured on the two sets
separately (`SimpleGraph.colorable_iff_induce_and_induce_compl`).
In any graph, the colourings by a disjoint union `α ⊕ β` that use `α` exactly on a set `S` of
vertices are the pairs of a colouring of `G[S]` by `α` and one of `G[Sᶜ]` by `β`
(`SimpleGraph.Coloring.sumFiberEquiv`), and summing over `S` counts all colourings by `α ⊕ β`
(`SimpleGraph.natCard_coloring_sum`).

If the finite colour type of a colouring also indexes a clique, the colouring is optimal
and the graph can be coloured with as many colours as its clique number
(`SimpleGraph.Coloring.colorable_cliqueNum_of_hom`).
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

section extendColoring

variable {α : Type*} {s : Set V}

open Classical in
/-- The extension of a colouring `c` of the subgraph induced on the complement of an independent set
`s` to the whole graph: every vertex of `s` takes the colour `a`, which no neighbour of a vertex of
`s` has under `c`. -/
noncomputable def IsIndepSet.extendColoring (hs : G.IsIndepSet s) (c : (G.induce sᶜ).Coloring α)
    (a : α) (ha : ∀ v ∈ s, ∀ w (hw : w ∉ s), G.Adj v w → c ⟨w, hw⟩ ≠ a) : G.Coloring α :=
  Coloring.mk (fun v ↦ if hv : v ∈ s then a else c ⟨v, hv⟩) fun {u v} huv ↦ by
    split_ifs with hu hv hv
    · exact (hs hu hv huv.ne huv).elim
    · exact (ha u hu v hv huv).symm
    · exact ha v hv u hu huv.symm
    · exact c.valid (induce_adj.2 huv)

/-- The extended colouring gives the vertices of the independent set the chosen colour. -/
@[simp]
theorem IsIndepSet.extendColoring_of_mem (hs : G.IsIndepSet s) (c : (G.induce sᶜ).Coloring α)
    (a : α) (ha : ∀ v ∈ s, ∀ w (hw : w ∉ s), G.Adj v w → c ⟨w, hw⟩ ≠ a) {v : V} (hv : v ∈ s) :
    hs.extendColoring c a ha v = a :=
  dite_eq_left hv

/-- The extended colouring is the original one outside the independent set. -/
@[simp]
theorem IsIndepSet.extendColoring_of_notMem (hs : G.IsIndepSet s) (c : (G.induce sᶜ).Coloring α)
    (a : α) (ha : ∀ v ∈ s, ∀ w (hw : w ∉ s), G.Adj v w → c ⟨w, hw⟩ ≠ a) {v : V} (hv : v ∉ s) :
    hs.extendColoring c a ha v = c ⟨v, hv⟩ :=
  dite_eq_right hv

end extendColoring

/-- If a set `s` of vertices is independent and the subgraph induced on its complement can be
coloured with `k` colours, then the graph can be coloured with `k + 1` colours: the vertices of
`s` take the new colour. -/
theorem IsIndepSet.colorable_succ {s : Set V} (hs : G.IsIndepSet s)
    (h : (G.induce sᶜ).Colorable k) : G.Colorable (k + 1) := by
  obtain ⟨c⟩ := h
  exact (hs.extendColoring (recolorOfEmbedding _ Function.Embedding.some c) none
    fun _ _ _ _ _ ↦ Option.some_ne_none _).colorable.mono (by simp)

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
  exact ⟨IsIndepSet.extendColoring (Set.pairwise_singleton v _) c i fun u hu w hw huw ↦
    hn w hw (Set.mem_singleton_iff.1 hu ▸ huw)⟩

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

namespace Coloring

variable {α β : Type*}

private lemma isLeft_of_mem {S : Set V} (C : {C : G.Coloring (α ⊕ β) // {v | (C v).isLeft} = S})
    (v : S) : (C.val v).isLeft :=
  C.property.ge v.property

private lemma isRight_of_notMem {S : Set V}
    (C : {C : G.Coloring (α ⊕ β) // {v | (C v).isLeft} = S}) (v : ↥Sᶜ) : (C.val v).isRight :=
  Sum.not_isLeft.1 fun h ↦ v.property (C.property.le h)

variable (G) in
open Classical in
/-- The proper colourings by `α ⊕ β` whose set of vertices with a colour in `α` is `S` are the
pairs of proper colourings of `G[S]` by `α` and of `G[Sᶜ]` by `β`. -/
noncomputable def sumFiberEquiv (S : Set V) :
    {C : G.Coloring (α ⊕ β) // {v | (C v).isLeft} = S} ≃
      (G.induce S).Coloring α × (G.induce Sᶜ).Coloring β where
  toFun C :=
    (⟨fun v ↦ (C.val v).getLeft (isLeft_of_mem C v), fun {v w} h he ↦
        C.val.valid h (by simpa using congrArg (Sum.inl (β := β)) he)⟩,
      ⟨fun v ↦ (C.val v).getRight (isRight_of_notMem C v), fun {v w} h he ↦
        C.val.valid h (by simpa using congrArg (Sum.inr (α := α)) he)⟩)
  invFun C :=
    ⟨⟨fun v ↦ if h : v ∈ S then .inl (C.1 ⟨v, h⟩) else .inr (C.2 ⟨v, h⟩), by
        intro v w hvw
        by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
        · simpa [hv, hw] using C.1.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw
        · simp [hv, hw]
        · simp [hv, hw]
        · simpa [hv, hw] using C.2.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw⟩,
      by
        ext v
        by_cases hv : v ∈ S <;> simp [hv]⟩
  left_inv C := by
    ext v
    simp
  right_inv C := by
    ext v
    · simp
    · have hv : (v : V) ∉ S := v.property
      simp [hv]

/-- On `S`, the first colouring given by `sumFiberEquiv` is the original one. -/
@[simp]
theorem inl_sumFiberEquiv_fst_apply {S : Set V}
    (C : {C : G.Coloring (α ⊕ β) // {v | (C v).isLeft} = S}) (v : S) :
    Sum.inl ((sumFiberEquiv G S C).1 v) = C.val v :=
  Sum.inl_getLeft _ _

/-- Outside `S`, the second colouring given by `sumFiberEquiv` is the original one. -/
@[simp]
theorem inr_sumFiberEquiv_snd_apply {S : Set V}
    (C : {C : G.Coloring (α ⊕ β) // {v | (C v).isLeft} = S}) (v : ↥Sᶜ) :
    Sum.inr ((sumFiberEquiv G S C).2 v) = C.val v :=
  Sum.inr_getRight _ _

/-- The colouring glued from colourings of `G[S]` and `G[Sᶜ]` is the first one on `S`. -/
@[simp]
theorem sumFiberEquiv_symm_apply_of_mem {S : Set V}
    (C : (G.induce S).Coloring α × (G.induce Sᶜ).Coloring β) {v : V} (hv : v ∈ S) :
    ((sumFiberEquiv G S).symm C).val v = .inl (C.1 ⟨v, hv⟩) := by
  simpa using (inl_sumFiberEquiv_fst_apply ((sumFiberEquiv G S).symm C) ⟨v, hv⟩).symm

/-- The colouring glued from colourings of `G[S]` and `G[Sᶜ]` is the second one outside `S`. -/
@[simp]
theorem sumFiberEquiv_symm_apply_of_notMem {S : Set V}
    (C : (G.induce S).Coloring α × (G.induce Sᶜ).Coloring β) {v : V} (hv : v ∉ S) :
    ((sumFiberEquiv G S).symm C).val v = .inr (C.2 ⟨v, hv⟩) := by
  simpa using (inr_sumFiberEquiv_snd_apply ((sumFiberEquiv G S).symm C) ⟨v, hv⟩).symm

end Coloring

variable (G) in
/-- The number of proper colourings of `G` by a disjoint union `α ⊕ β` of two finite sets of colours
is the sum, over the sets `S` of vertices, of the number of proper colourings of `G[S]` by `α` times
that of `G[Sᶜ]` by `β`. -/
theorem natCard_coloring_sum {α β : Type*} [Fintype V] [Finite α] [Finite β] :
    Nat.card (G.Coloring (α ⊕ β)) =
      ∑ S : Finset V, Nat.card ((G.induce (S : Set V)).Coloring α) *
        Nat.card ((G.induce (S : Set V)ᶜ).Coloring β) := by
  classical
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv fun C : G.Coloring (α ⊕ β) ↦
    {v | (C v).isLeft}).symm, Nat.card_sigma]
  refine (Fintype.sum_equiv Fintype.finsetEquivSet _ _ fun S ↦ ?_).symm
  rw [Fintype.finsetEquivSet_apply, Nat.card_congr (Coloring.sumFiberEquiv G (S : Set V)),
    Nat.card_prod]

end SimpleGraph
