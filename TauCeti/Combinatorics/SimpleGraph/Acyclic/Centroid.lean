/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Weighted centroids of trees

Give the vertices of a finite tree real weights with total `W`. A *centroid* is a vertex `x` such
that every component of the tree without `x` has weight at most `W / 2`. This file proves that
centroids exist.

The reason is combinatorial. Let `x` and `y` be the ends of an edge of a tree. The component of `y`
in the tree without `x` and the component of `x` in the tree without `y` are complements of each
other (`SimpleGraph.IsTree.isFlap_singleton_compl`), so they do not both have weight more than
`W / 2`. Hence a walk that always steps into a component of weight more than `W / 2` never turns
back, and it stops at a centroid. The argument applies to every property of sets of vertices that
never holds for both a set and its complement
(`SimpleGraph.IsTree.exists_forall_isFlap_singleton_not`).

The weights may also sit on the elements of another type that is mapped to the vertices of the tree
(`SimpleGraph.IsTree.exists_forall_isFlap_singleton_finsum_preimage_le_half`). In this form the
theorem yields balanced separators of a graph from a tree decomposition.

## Main results

* `SimpleGraph.IsTree.exists_forall_isFlap_singleton_finsum_le_half`: a finite tree with real
  weights has a centroid.
* `SimpleGraph.IsAcyclic.exists_forall_isFlap_singleton_finsum_le_half`: so does a finite nonempty
  forest with nonnegative weights.

## References

* G. Joret, W. Lochet and M. T. Seweryn, *Edge separators for graphs excluding a minor*,
  Electron. J. Combin. 30 (2023), no. 4, Paper 4.12, <https://doi.org/10.37236/11744>, proof of
  Theorem 1.
-/

public section

open Function Set

namespace SimpleGraph

variable {V α : Type*} {G : SimpleGraph V} {C : Set V} {x y : V}

/-- Let `x` and `y` be adjacent vertices of a tree. The component of `y` in the tree without `x` is
the complement of a component of the tree without `y`, namely that of `x`. -/
theorem IsTree.isFlap_singleton_compl (hG : G.IsTree) (hxy : G.Adj x y) (hC : G.IsFlap {x} C)
    (hy : y ∈ C) : G.IsFlap {y} Cᶜ := by
  have hxC : x ∉ C := disjoint_singleton_left.mp hC.disjoint
  obtain ⟨D, hD, hxD⟩ := exists_isFlap_mem (G := G) (X := {y}) hxy.ne
  have hyD : y ∉ D := disjoint_singleton_left.mp hD.disjoint
  suffices D = Cᶜ from this ▸ hD
  refine Subset.antisymm (fun z hzD hzC ↦ ?_) fun z hz ↦ ?_
  · -- A common vertex `z` would join `x` to `y` without the edge between them.
    refine isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hxy) ?_
    have key {S : Set V} (hS : (G.induce S).Connected) (h : x ∉ S ∨ y ∉ S) {a b : V} (ha : a ∈ S)
        (hb : b ∈ S) : (G.deleteEdges {s(x, y)}).Reachable a b := by
      refine (hS ⟨a, ha⟩ ⟨b, hb⟩).map (G' := G.deleteEdges {s(x, y)}) ⟨Subtype.val, ?_⟩
      rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      refine deleteEdges_adj.mpr ⟨huv, fun he ↦ ?_⟩
      grind
    exact (key hD.connected (.inr hyD) hxD hzD).trans (key hC.connected (.inl hxC) hzC hy)
  · -- A vertex `z ≠ x` outside `C` lies in another component of the tree without `x`, which has a
    -- neighbour of `x`.
    obtain rfl | hzx := eq_or_ne z x
    · exact hxD
    obtain ⟨E, hE, hzE⟩ := exists_isFlap_mem (G := G) (X := {x}) hzx
    have hyE : y ∉ E := fun h ↦ hz (hE.eq_of_inter_nonempty hC ⟨y, h, hy⟩ ▸ hzE)
    obtain ⟨u, hu, _, rfl, hux⟩ := hE.exists_adj hG.preconnected (singleton_nonempty x)
    refine hD.subset_of_connected hE.connected (by simpa using hyE) ⟨u, ?_, hu⟩ hzE
    exact hD.mem_of_adj hxD hux.symm fun h ↦ hyE (h ▸ hu)

/-- Let `P` be a property of sets of vertices of a finite tree that never holds for both a set and
its complement. Then some vertex `x` is such that `P` holds for no component of the tree
without `x`. -/
theorem IsTree.exists_forall_isFlap_singleton_not [Finite V] (hG : G.IsTree) {P : Set V → Prop}
    (hP : ∀ C, P C → ¬P Cᶜ) : ∃ x, ∀ C, G.IsFlap {x} C → ¬P C := by
  by_contra! h
  have := hG.nonempty
  -- Take a minimal component with the property, and step into it.
  obtain ⟨C, ⟨x, hC, hPC⟩, hmin⟩ := (toFinite {C | ∃ x, G.IsFlap {x} C ∧ P C}).exists_minimal
    (let ⟨C, hC⟩ := h (Classical.arbitrary V); ⟨C, _, hC⟩)
  obtain ⟨y, hy, _, rfl, hyx⟩ := hC.exists_adj hG.preconnected (singleton_nonempty x)
  obtain ⟨D, hD, hPD⟩ := h y
  have hyD : y ∉ D := disjoint_singleton_left.mp hD.disjoint
  obtain hDC | hDC := (D ∩ Cᶜ).eq_empty_or_nonempty
  · rw [← sdiff_eq, sdiff_eq_empty] at hDC
    exact hyD (hmin ⟨y, hD, hPD⟩ hDC hy)
  · exact hP C hPC (hD.eq_of_inter_nonempty (hG.isFlap_singleton_compl hyx.symm hC hy) hDC ▸ hPD)

/-- **The anchored centroid of a tree.** Give the elements of a type `α` real weights and assign to
each of them a vertex of a finite tree. Then some vertex `x` is such that, for every component of
the tree without `x`, the elements assigned to its vertices have at most half of the total
weight. -/
theorem IsTree.exists_forall_isFlap_singleton_finsum_preimage_le_half [Finite V] (hG : G.IsTree)
    (u : α → V) (w : α → ℝ) :
    ∃ x, ∀ C, G.IsFlap {x} C → ∑ᶠ a ∈ u ⁻¹' C, w a ≤ (∑ᶠ a, w a) / 2 := by
  simp only [← not_lt]
  refine hG.exists_forall_isFlap_singleton_not
    (P := fun C ↦ (∑ᶠ a, w a) / 2 < ∑ᶠ a ∈ u ⁻¹' C, w a) fun C h h' ↦ ?_
  rw [preimage_compl] at h'
  by_cases hw : HasFiniteSupport w
  · linarith [TauCeti.finsum_mem_add_finsum_mem_compl hw (u ⁻¹' C)]
  · -- The total weight is `0` by convention, and one of the two sums is `0` for the same reason.
    rw [finsum_of_infinite_support hw, zero_div, finsum_mem_def] at h h'
    have hfin := (hasFiniteSupport_of_finsum_ne_zero h.ne').union
      (hasFiniteSupport_of_finsum_ne_zero h'.ne')
    rw [support_indicator, support_indicator, ← union_inter_distrib_right, union_compl_self,
      univ_inter] at hfin
    exact hw hfin

/-- **The weighted centroid of a tree.** For all real weights on the vertices of a finite tree, some
vertex `x` is such that every component of the tree without `x` has at most half of the total
weight. -/
theorem IsTree.exists_forall_isFlap_singleton_finsum_le_half [Finite V] (hG : G.IsTree)
    (w : V → ℝ) : ∃ x, ∀ C, G.IsFlap {x} C → ∑ᶠ v ∈ C, w v ≤ (∑ᶠ v, w v) / 2 :=
  hG.exists_forall_isFlap_singleton_finsum_preimage_le_half id w

/-- **The weighted centroid of a forest.** For all nonnegative weights on the vertices of a finite
nonempty forest, some vertex `x` is such that every component of the forest without `x` has at most
half of the total weight. -/
theorem IsAcyclic.exists_forall_isFlap_singleton_finsum_le_half [Finite V] [Nonempty V]
    (hG : G.IsAcyclic) {w : V → ℝ} (hw : 0 ≤ w) :
    ∃ x, ∀ C, G.IsFlap {x} C → ∑ᶠ v ∈ C, w v ≤ (∑ᶠ v, w v) / 2 := by
  obtain ⟨T, hGT, -, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hG
  obtain ⟨x, hx⟩ := hT.exists_forall_isFlap_singleton_finsum_le_half w
  refine ⟨x, fun C hC ↦ ?_⟩
  obtain ⟨D, hD, hCD⟩ := exists_isFlap_superset
    (hC.connected.mono (comap_monotone _ hGT)) hC.disjoint
  exact (TauCeti.finsum_mem_le_finsum_mem_of_subset hCD (toFinite _) fun v _ ↦ hw v).trans (hx D hD)

end SimpleGraph
