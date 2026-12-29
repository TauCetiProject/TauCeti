/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# The dissymmetry equivalence of a finite tree

A finite tree has one more vertex than it has edges, so its vertices and edges together are one more
than its oriented edges. This file gives an equivalence between the oriented edges together with one
extra element and the vertices and edges, which commutes with isomorphisms of trees. It therefore
passes to isomorphism classes, where it compares the trees with a distinguished vertex or edge with
those that have a distinguished oriented edge or nothing distinguished.

The equivalence compares the sums `s v = ∑ w, G.dist v w` of the distances from a vertex. In a
finite forest `s` is strictly convex along paths, so a vertex `v` has at most one neighbor `w` with
`s w ≤ s v`. An oriented edge from `v` to `w` corresponds to the vertex `v` if `s w ≤ s v`, and to
its underlying edge otherwise. The extra element corresponds to the centroid of the tree, in the
sense of sums of distances (also called the median): either a vertex `v` with `s v < s w` for every
neighbor `w` of `v`, or an edge whose two ends have the same sum of distances.

## Main definitions

* `SimpleGraph.IsTree.dissymmetryEquiv`: the equivalence `Option G.Dart ≃ V ⊕ G.edgeSet` for a
  finite tree `G`.

## Main results

* `SimpleGraph.IsAcyclic.two_mul_sum_dist_lt`: in a finite forest, the sum of the distances from a
  vertex is strictly convex along paths of length two.
* `SimpleGraph.IsTree.dissymmetryEquiv_none_eq_inl_iff`,
  `SimpleGraph.IsTree.dissymmetryEquiv_none_eq_inr_iff`: the vertex or edge that corresponds to no
  oriented edge is the centroid.
* `SimpleGraph.IsTree.dissymmetryEquiv_map`: the equivalence commutes with isomorphisms of trees.

## References

* F. Bergeron, G. Labelle, P. Leroux, *Combinatorial Species and Tree-like Structures*, Encyclopedia
  of Mathematics and its Applications 67, Cambridge University Press, 1998, §4.1, Theorem 1,
  p. 280. The proof there uses the center of a tree; here the centroid takes its place.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V]
  [Fintype W]

/-- In a finite forest, the sum of the distances from a vertex is strictly convex along a path
`a - b - c`. -/
theorem IsAcyclic.two_mul_sum_dist_lt (hG : G.IsAcyclic) {a b c : V} (hab : G.Adj b a)
    (hbc : G.Adj b c) (hac : a ≠ c) :
    2 * ∑ w, G.dist b w < ∑ w, G.dist a w + ∑ w, G.dist c w := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun w _ ↦ hG.two_mul_dist_le hab hbc hac w) ⟨b, mem_univ b, ?_⟩
  rw [dist_self, dist_eq_one_iff_adj.2 hab.symm, dist_eq_one_iff_adj.2 hbc.symm]
  omega

/-- The vertex or edge associated with an oriented edge: its source if the target has at most the
same sum of distances, and the underlying edge otherwise. -/
private noncomputable def dartVertexOrEdge (d : G.Dart) : V ⊕ G.edgeSet :=
  if ∑ w, G.dist d.snd w ≤ ∑ w, G.dist d.fst w then .inl d.fst else .inr ⟨d.edge, d.edge_mem⟩

private theorem IsAcyclic.dartVertexOrEdge_injective (hG : G.IsAcyclic) :
    Function.Injective (dartVertexOrEdge (G := G)) := by
  intro d d' h
  unfold dartVertexOrEdge at h
  split_ifs at h with hd hd' hd'
  · have hfst : d.fst = d'.fst := Sum.inl_injective h
    by_contra hne
    have hsnd : d.snd ≠ d'.snd := fun hsnd ↦ hne (Dart.ext _ _ (Prod.ext hfst hsnd))
    have := hG.two_mul_sum_dist_lt d.adj (hfst ▸ d'.adj) hsnd
    rw [← hfst] at hd'
    omega
  · obtain rfl | rfl := (dart_edge_eq_iff d d').1 (congrArg Subtype.val (Sum.inr_injective h))
    · rfl
    · exact absurd (le_of_not_ge hd) hd'

omit [Fintype V] in
private theorem IsTree.card_vertex_sum_edge [Finite V] (hG : G.IsTree) :
    Nat.card (V ⊕ G.edgeSet) = Nat.card (Option G.Dart) := by
  classical
  have := Fintype.ofFinite V
  have hedge := hG.card_edgeFinset
  have hdart := G.dart_card_eq_twice_card_edges
  rw [Nat.card_sum, Finite.card_option, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

private theorem IsTree.exists_notMem_range_dartVertexOrEdge (hG : G.IsTree) :
    ∃ x, x ∉ Set.range (dartVertexOrEdge (G := G)) := by
  by_contra! h
  have := Nat.card_le_card_of_surjective _ h
  have := hG.card_vertex_sum_edge
  rw [Finite.card_option] at this
  omega

/-- The **dissymmetry equivalence** of a finite tree: the oriented edges and one extra element
correspond to the vertices and the edges. An oriented edge corresponds to its source or to its
underlying edge by `SimpleGraph.IsTree.dissymmetryEquiv_some`, and the extra element to the centroid
of the tree. -/
noncomputable def IsTree.dissymmetryEquiv (hG : G.IsTree) : Option G.Dart ≃ V ⊕ G.edgeSet :=
  have : Finite (V ⊕ G.edgeSet) := by classical infer_instance
  .ofBijective (Function.Embedding.optionElim ⟨_, hG.isAcyclic.dartVertexOrEdge_injective⟩ _
    hG.exists_notMem_range_dartVertexOrEdge.choose_spec)
    ((Function.Embedding.injective _).bijective_of_nat_card_le hG.card_vertex_sum_edge.le)

/-- An oriented edge corresponds to its source if the sum of the distances from its target is at
most the sum of the distances from its source, and to its underlying edge otherwise. -/
theorem IsTree.dissymmetryEquiv_some (hG : G.IsTree) (d : G.Dart) :
    hG.dissymmetryEquiv (some d) =
      if ∑ w, G.dist d.snd w ≤ ∑ w, G.dist d.fst w then .inl d.fst
      else .inr ⟨d.edge, d.edge_mem⟩ :=
  (rfl)

/-- The extra element corresponds to the vertex or edge that no oriented edge corresponds to. -/
theorem IsTree.dissymmetryEquiv_none_eq_iff (hG : G.IsTree) {x : V ⊕ G.edgeSet} :
    hG.dissymmetryEquiv none = x ↔ ∀ d, hG.dissymmetryEquiv (some d) ≠ x := by
  rw [← hG.dissymmetryEquiv.eq_symm_apply]
  simp only [ne_eq, ← hG.dissymmetryEquiv.eq_symm_apply]
  cases hG.dissymmetryEquiv.symm x <;> simp

/-- The extra element corresponds to the vertex `v` exactly when the sum of the distances from `v`
is less than that from each neighbor of `v`. -/
theorem IsTree.dissymmetryEquiv_none_eq_inl_iff (hG : G.IsTree) {v : V} :
    hG.dissymmetryEquiv none = .inl v ↔
      ∀ u, G.Adj v u → ∑ w, G.dist v w < ∑ w, G.dist u w := by
  rw [hG.dissymmetryEquiv_none_eq_iff]
  refine ⟨fun h u hu ↦ ?_, fun h d hd ↦ ?_⟩
  · simpa [dissymmetryEquiv_some] using h ⟨(v, u), hu⟩
  · rw [dissymmetryEquiv_some] at hd
    split_ifs at hd with hle
    obtain rfl := Sum.inl_injective hd
    exact hle.not_gt (h _ d.adj)

/-- The extra element corresponds to the edge between `u` and `v` exactly when the sums of the
distances from `u` and from `v` agree. -/
theorem IsTree.dissymmetryEquiv_none_eq_inr_iff (hG : G.IsTree) {u v : V} (huv : G.Adj u v) :
    hG.dissymmetryEquiv none = .inr ⟨s(u, v), huv⟩ ↔ ∑ w, G.dist u w = ∑ w, G.dist v w := by
  rw [hG.dissymmetryEquiv_none_eq_iff]
  refine ⟨fun h ↦ ?_, fun h d hd ↦ ?_⟩
  · have h₁ := h ⟨(u, v), huv⟩
    have h₂ := h ⟨(v, u), huv.symm⟩
    simp only [dissymmetryEquiv_some, Dart.edge_mk, Sym2.eq_swap (a := v)] at h₁ h₂
    split_ifs at h₁ h₂ with hle hle'
    · exact le_antisymm hle' hle
    · exact absurd rfl h₂
    all_goals exact absurd rfl h₁
  · rw [dissymmetryEquiv_some] at hd
    split_ifs at hd with hle
    obtain h' | h' := dart_edge_eq_mk'_iff.1 (congrArg Subtype.val (Sum.inr_injective hd)) <;>
      simp [h', h] at hle

/-- The dissymmetry equivalence commutes with isomorphisms of trees. -/
theorem IsTree.dissymmetryEquiv_map (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H)
    (x : Option G.Dart) :
    hH.dissymmetryEquiv (x.map e.toHom.mapDart) =
      (hG.dissymmetryEquiv x).map e e.mapEdgeSet := by
  have hsome (d : G.Dart) : hH.dissymmetryEquiv (some (e.toHom.mapDart d)) =
      (hG.dissymmetryEquiv (some d)).map e e.mapEdgeSet := by
    rw [dissymmetryEquiv_some, dissymmetryEquiv_some, apply_ite (Sum.map e e.mapEdgeSet),
      Sum.map_inl, Sum.map_inr]
    refine if_congr ?_ ?_ (congrArg Sum.inr (Subtype.ext ?_)) <;>
      simp only [Hom.mapDart_apply, Prod.map_fst, Prod.map_snd, Embedding.coe_toHom,
        RelIso.coe_toRelEmbedding, e.sum_dist_eq, e.coe_mapEdgeSet, ← Dart.sym2Mk_fst_snd,
        Sym2.map_mk]
  cases x with
  | some d => exact hsome d
  | none =>
    refine hH.dissymmetryEquiv_none_eq_iff.2 fun d hd ↦ ?_
    obtain ⟨d, rfl⟩ : ∃ d', e.toHom.mapDart d' = d :=
      ⟨e.symm.toHom.mapDart d, e.symm.symm_mapDart_mapDart d⟩
    rw [hsome] at hd
    exact Option.some_ne_none d (hG.dissymmetryEquiv.injective
      ((e.injective.sumMap e.mapEdgeSet.injective) hd))

end SimpleGraph
