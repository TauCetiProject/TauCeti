/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# The dissymmetry bijection of a finite tree

A finite tree with `m` edges has `m + 1` vertices and `2 m` oriented edges, so its vertices and
edges together are one more than its oriented edges. This file gives a bijection behind this count
that commutes with isomorphisms of trees, `SimpleGraph.IsTree.dissymmetryEquiv`: the vertices and
edges of the tree, with one of them left out, correspond to its oriented edges.

Write `D v` for the sum of the distances from `v` to all vertices. Then `D` is strictly convex along
the paths of the tree (`SimpleGraph.IsTree.two_mul_sum_dist_lt`), so a vertex `v` has at most one
neighbour `w` with `D w ≤ D v`. The bijection sends the oriented edge from `v` to `w` to its source
`v` when `D w ≤ D v`, and to the underlying edge otherwise. The element left out is a vertex all of
whose neighbours have a larger `D`, or an edge whose endpoints have the same `D`; in this file it is
called the *centroid* of the tree.

## Main definitions

* `SimpleGraph.IsTree.dissymmetryEquiv`: the bijection between the oriented edges of a finite tree
  together with one more element, and its vertices and edges.

## Main results

* `SimpleGraph.IsTree.two_mul_sum_dist_lt`: the sum of the distances to all vertices is strictly
  convex along the paths of a finite tree.
* `SimpleGraph.IsTree.map_dissymmetryEquiv`: the bijection commutes with isomorphisms of trees.
* `SimpleGraph.IsTree.dissymmetryEquiv_none_eq_inl_iff` and
  `SimpleGraph.IsTree.dissymmetryEquiv_none_eq_inr_iff`: the vertex or edge left out by the
  oriented edges, in terms of `D`.

## References

* F. Bergeron, G. Labelle, P. Leroux, *Combinatorial Species and Tree-like Structures*, Cambridge
  University Press, 1998, §4.1, Theorem 1 and its proof, p. 280. There the vertex or edge left out
  is the centre, defined by the largest distance from a vertex instead of the sum of the distances;
  the oriented edges are matched in the same way.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- The sum of the distances to all vertices is strictly convex along the paths of a finite tree:
at a vertex `a` it is less than the average of its values at two different neighbours of `a`. -/
theorem IsTree.two_mul_sum_dist_lt (hG : G.IsTree) {a b c : V} (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : b ≠ c) :
    2 * ∑ u, G.dist u a < ∑ u, G.dist u b + ∑ u, G.dist u c := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun u _ ↦ ?_) ⟨a, mem_univ a, ?_⟩
  · have hb := hG.dist_eq_dist_add_one_of_adj u hab
    have hc := hG.dist_eq_dist_add_one_of_adj u hac
    by_contra! hlt
    -- Otherwise one neighbour is closer to `u` than `a`, and so is the other.
    have hau : a ≠ u := by
      rintro rfl
      simp at hlt
    exact hbc ((hG.isAcyclic.existsUnique_adj_dist_lt (hG.connected u a) hau).unique
      ⟨hab, by omega⟩ ⟨hac, by omega⟩)
  · simp [dist_eq_one_iff_adj.2 hab, dist_eq_one_iff_adj.2 hac]

/-- A vertex of a finite tree has at most one neighbour whose sum of distances to all vertices is
at most its own. -/
theorem IsTree.eq_of_adj_of_sum_dist_le (hG : G.IsTree) {a b c : V} (hab : G.Adj a b)
    (hac : G.Adj a c) (hb : ∑ u, G.dist u b ≤ ∑ u, G.dist u a)
    (hc : ∑ u, G.dist u c ≤ ∑ u, G.dist u a) : b = c := by
  by_contra hbc
  have := hG.two_mul_sum_dist_lt hab hac hbc
  omega

/-- An isomorphism of graphs preserves the sum of the distances to all vertices. -/
theorem Iso.sum_dist_apply (φ : G ≃g H) (v : V) : ∑ u, H.dist u (φ v) = ∑ u, G.dist u v :=
  (Fintype.sum_equiv φ.toEquiv _ _ fun u ↦ (φ.dist_eq u v).symm).symm

/-- The vertex or edge corresponding to an oriented edge: its source when the sum of the
distances to all vertices is at most as large at the target, and the underlying edge otherwise. -/
private noncomputable def dartToSum (G : SimpleGraph V) (d : G.Dart) : V ⊕ G.edgeSet :=
  if ∑ u, G.dist u d.snd ≤ ∑ u, G.dist u d.fst then .inl d.fst else .inr ⟨d.edge, d.edge_mem⟩

private theorem dartToSum_eq_inl_iff {d : G.Dart} {v : V} :
    G.dartToSum d = .inl v ↔ d.fst = v ∧ ∑ u, G.dist u d.snd ≤ ∑ u, G.dist u v := by
  unfold dartToSum
  split_ifs with h <;> aesop

private theorem dartToSum_eq_inr_iff {d : G.Dart} {e : G.edgeSet} :
    G.dartToSum d = .inr e ↔ d.edge = e ∧ ∑ u, G.dist u d.fst < ∑ u, G.dist u d.snd := by
  unfold dartToSum
  split_ifs with h
  · simp [h]
  · simp [Subtype.ext_iff, not_le.1 h]

private theorem dartToSum_injective (hG : G.IsTree) : Function.Injective G.dartToSum := by
  intro d d' h
  rcases hd' : G.dartToSum d' with v | e
  · obtain ⟨h₁, h₂⟩ := dartToSum_eq_inl_iff.1 (h.trans hd')
    obtain ⟨h₁', h₂'⟩ := dartToSum_eq_inl_iff.1 hd'
    refine Dart.ext _ _ (Prod.ext (h₁.trans h₁'.symm) ?_)
    exact hG.eq_of_adj_of_sum_dist_le (h₁ ▸ d.adj) (h₁' ▸ d'.adj) h₂ h₂'
  · obtain ⟨h₁, h₂⟩ := dartToSum_eq_inr_iff.1 (h.trans hd')
    obtain ⟨h₁', h₂'⟩ := dartToSum_eq_inr_iff.1 hd'
    refine ((dart_edge_eq_iff d d').1 (h₁.trans h₁'.symm)).resolve_right ?_
    rintro rfl
    exact h₂.asymm h₂'

private theorem map_dartToSum (φ : G ≃g H) (d : G.Dart) :
    Sum.map φ φ.mapEdgeSet (G.dartToSum d) = H.dartToSum (φ.toHom.mapDart d) := by
  unfold dartToSum
  have h₁ : (φ.toHom.mapDart d).fst = φ d.fst := rfl
  have h₂ : (φ.toHom.mapDart d).snd = φ d.snd := rfl
  simp only [h₁, h₂, φ.sum_dist_apply]
  split_ifs
  · rfl
  · rfl

/-- The vertices and edges of a finite tree together are one more than its oriented edges. -/
private theorem card_option_dart {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    Nat.card (Option G.Dart) = Nat.card (V ⊕ G.edgeSet) := by
  classical
  have := Fintype.ofFinite V
  have := hG.card_edgeFinset
  rw [Nat.card_eq_fintype_card, Fintype.card_option, G.dart_card_eq_twice_card_edges, Nat.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

private theorem exists_bijective_elim_dartToSum (hG : G.IsTree) :
    ∃ c, Function.Bijective fun o : Option G.Dart ↦ o.elim c G.dartToSum := by
  classical
  have hinj := dartToSum_injective hG
  obtain ⟨c, hc⟩ : ∃ c, c ∉ Set.range G.dartToSum := by
    by_contra! h
    have := Nat.card_congr (Equiv.ofBijective _ ⟨hinj, h⟩)
    rw [← card_option_dart hG, Finite.card_option] at this
    omega
  refine ⟨c, Function.Injective.bijective_of_nat_card_le ?_ (card_option_dart hG).ge⟩
  rintro (_ | d) (_ | d') h
  · rfl
  · exact (hc ⟨d', h.symm⟩).elim
  · exact (hc ⟨d, h⟩).elim
  · exact congrArg some (hinj h)

/-- The **dissymmetry bijection** of a finite tree: its oriented edges, together with one more
element `none`, correspond to its vertices and edges. An oriented edge along which the sum of
the distances to all vertices does not increase corresponds to its source, and any other to its
underlying edge (`SimpleGraph.IsTree.dissymmetryEquiv_some`); `none` corresponds to the centroid
(`SimpleGraph.IsTree.dissymmetryEquiv_none_eq_inl_iff`,
`SimpleGraph.IsTree.dissymmetryEquiv_none_eq_inr_iff`). -/
noncomputable def IsTree.dissymmetryEquiv (hG : G.IsTree) : Option G.Dart ≃ V ⊕ G.edgeSet :=
  Equiv.ofBijective _ (exists_bijective_elim_dartToSum hG).choose_spec

private theorem IsTree.dissymmetryEquiv_some_eq_dartToSum (hG : G.IsTree) (d : G.Dart) :
    hG.dissymmetryEquiv (some d) = G.dartToSum d := by
  simp [dissymmetryEquiv]

/-- The vertex or edge corresponding to an oriented edge: the source, when the sum of the distances
to all vertices is at most as large at the target, and the underlying edge otherwise. -/
theorem IsTree.dissymmetryEquiv_some (hG : G.IsTree) (d : G.Dart) :
    hG.dissymmetryEquiv (some d) =
      if ∑ u, G.dist u d.snd ≤ ∑ u, G.dist u d.fst then .inl d.fst
      else .inr ⟨d.edge, d.edge_mem⟩ := by
  rw [dissymmetryEquiv_some_eq_dartToSum, dartToSum]

/-- The dissymmetry bijection leaves out the vertex `v` exactly when every neighbour of `v` has a
larger sum of distances to all vertices. -/
theorem IsTree.dissymmetryEquiv_none_eq_inl_iff (hG : G.IsTree) {v : V} :
    hG.dissymmetryEquiv none = .inl v ↔
      ∀ w, G.Adj v w → ∑ u, G.dist u v < ∑ u, G.dist u w := by
  refine ⟨fun h w hvw ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hle
    have : hG.dissymmetryEquiv (some ⟨(v, w), hvw⟩) = .inl v := by
      rw [dissymmetryEquiv_some_eq_dartToSum, dartToSum_eq_inl_iff]
      exact ⟨rfl, hle⟩
    simpa using hG.dissymmetryEquiv.injective (h.trans this.symm)
  · obtain ⟨_ | d, hd⟩ := hG.dissymmetryEquiv.surjective (.inl v)
    · exact hd
    · rw [dissymmetryEquiv_some_eq_dartToSum, dartToSum_eq_inl_iff] at hd
      exact absurd hd.2 (h _ (hd.1 ▸ d.adj)).not_ge

/-- The dissymmetry bijection leaves out the edge `s(v, w)` exactly when its endpoints have the
same sum of distances to all vertices. -/
theorem IsTree.dissymmetryEquiv_none_eq_inr_iff (hG : G.IsTree) {v w : V} (hvw : G.Adj v w) :
    hG.dissymmetryEquiv none = .inr ⟨s(v, w), hvw⟩ ↔ ∑ u, G.dist u v = ∑ u, G.dist u w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have key {a b : V} (hab : G.Adj a b) (he : s(a, b) = s(v, w)) :
        ∑ u, G.dist u b ≤ ∑ u, G.dist u a := by
      by_contra! hlt
      have : hG.dissymmetryEquiv (some ⟨(a, b), hab⟩) = .inr ⟨s(v, w), hvw⟩ := by
        rw [dissymmetryEquiv_some_eq_dartToSum, dartToSum_eq_inr_iff]
        exact ⟨he, hlt⟩
      simpa using hG.dissymmetryEquiv.injective (h.trans this.symm)
    exact (key hvw.symm Sym2.eq_swap).antisymm (key hvw rfl)
  · obtain ⟨_ | d, hd⟩ := hG.dissymmetryEquiv.surjective (.inr ⟨s(v, w), hvw⟩)
    · exact hd
    · rw [dissymmetryEquiv_some_eq_dartToSum, dartToSum_eq_inr_iff] at hd
      obtain ⟨he, hlt⟩ := hd
      rcases dart_edge_eq_mk'_iff'.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at hlt <;> omega

/-- The dissymmetry bijection commutes with isomorphisms of trees. -/
theorem IsTree.map_dissymmetryEquiv (hG : G.IsTree) (hH : H.IsTree) (φ : G ≃g H)
    (o : Option G.Dart) :
    Sum.map φ φ.mapEdgeSet (hG.dissymmetryEquiv o) =
      hH.dissymmetryEquiv (o.map φ.toHom.mapDart) := by
  have hsome (d : G.Dart) : Sum.map φ φ.mapEdgeSet (hG.dissymmetryEquiv (some d)) =
      hH.dissymmetryEquiv (some (φ.toHom.mapDart d)) := by
    simp only [dissymmetryEquiv_some_eq_dartToSum, map_dartToSum]
  rcases o with _ | d
  · -- The image of the element left out in `G` does not come from an oriented edge of `H`, because
    -- that oriented edge would come from one of `G`.
    obtain ⟨_ | d, hd⟩ := hH.dissymmetryEquiv.surjective
      (Sum.map φ φ.mapEdgeSet (hG.dissymmetryEquiv none))
    · exact hd.symm
    · obtain ⟨d, rfl⟩ : ∃ d', φ.toHom.mapDart d' = d :=
        ⟨φ.symm.toHom.mapDart d, by simpa using φ.symm.symm_mapDart_mapDart d⟩
      rw [← hsome] at hd
      have := hG.dissymmetryEquiv.injective
        (Sum.map_injective.2 ⟨φ.injective, φ.mapEdgeSet.injective⟩ hd)
      simp at this
  · exact hsome d

end SimpleGraph
