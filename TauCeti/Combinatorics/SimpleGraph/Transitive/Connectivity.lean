/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Transitive
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.LongestCycle
import TauCeti.Combinatorics.SimpleGraph.Isoperimetric

/-!
# Connectivity of vertex-transitive graphs

This file proves basic vertex-connectivity bounds for finite vertex-transitive graphs: they have
no cut vertices (hence when connected on at least three vertices they are `2`-vertex-connected and
have minimum degree at least two), and when connected with degree at least three they are
`3`-vertex-connected. Three-connectivity is proved by the fragment/atom method of Mader (1970)
and Watkins (1970), following Godsil and Royle, Sections 3.3–3.4.

## Main results

* `SimpleGraph.IsVertexTransitive.not_isCutVertex`: a finite vertex-transitive graph has no cut
  vertex.
* `SimpleGraph.IsVertexTransitive.isVertexConnected_two`: a connected finite vertex-transitive
  graph on at least three vertices is `2`-vertex-connected.
* `SimpleGraph.IsVertexTransitive.two_le_degree`: a connected finite vertex-transitive graph on
  at least three vertices has minimum degree at least two.
* `SimpleGraph.IsVertexTransitive.isVertexConnected_three`: a connected finite vertex-transitive
  graph of degree at least three is `3`-vertex-connected.

## References

* W. Mader, *Über den Zusammenhang symmetrischer Graphen*, Arch. Math. 21 (1970), 331–336.
* M. E. Watkins, *Connectivity of transitive graphs*, J. Combin. Theory 8 (1970), 23–29.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Sections 3.3–3.4.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Two-connectivity and minimum degree -/

/-- A finite vertex-transitive graph has no cut vertex. -/
theorem IsVertexTransitive.not_isCutVertex [Finite V] (hvt : G.IsVertexTransitive) (w : V) :
    ¬G.IsCutVertex w := by
  have : Nonempty V := ⟨w⟩
  obtain ⟨u, v, p, hp, hmax⟩ := exists_isPath_forall_length_le (G := G)
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.1 hvt u w
  rw [← hφ]
  exact fun hw ↦ not_isCutVertex_of_forall_length_le (p := p) hp hmax (φ.isCutVertex_iff.1 hw)

/-- A connected finite vertex-transitive graph on at least three vertices is
`2`-vertex-connected. -/
theorem IsVertexTransitive.isVertexConnected_two [Fintype V] (hvt : G.IsVertexTransitive)
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) : G.IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff]
  refine ⟨?_, hG, hvt.not_isCutVertex⟩
  rw [ENat.card_eq_coe_fintype_card]
  exact_mod_cast hV

/-- A connected finite vertex-transitive graph on at least three vertices has minimum degree at
least two. -/
theorem IsVertexTransitive.two_le_degree [Fintype V] [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hV : 3 ≤ Fintype.card V) (v : V) :
    2 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have h : (2 : ℕ∞) ≤ G.degree v := (hvt.isVertexConnected_two hG hV).isEdgeConnected.le_degree
  exact_mod_cast h

/-! ### Three-connectivity for degree at least three -/

section ThreeConnected

private lemma two_le_card_vertexBoundary [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) {S : Finset V} (hS : S.Nonempty)
    (hS' : (S ∪ G.vertexBoundary S)ᶜ.Nonempty) : 2 ≤ #(G.vertexBoundary S) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hS'
  have hbS : b ∉ S := fun h ↦ mem_compl.1 hb (mem_union_left _ h)
  have hbB : b ∉ G.vertexBoundary S := fun h ↦ mem_compl.1 hb (mem_union_right _ h)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hlt) with h0 | h1
  · obtain ⟨p⟩ := hG a b
    obtain ⟨w, -, hw⟩ := exists_mem_vertexBoundary_of_walk p ha hbS
    rw [Finset.card_eq_zero.1 h0] at hw
    exact notMem_empty w hw
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
    have hac : a ≠ c := fun h ↦ by
      have hcB : c ∈ G.vertexBoundary S := by rw [hc]; exact mem_singleton_self c
      exact (mem_vertexBoundary.1 (h ▸ hcB)).1 ha
    have hbc : b ≠ c := fun h ↦ by
      have hcB : c ∈ G.vertexBoundary S := by rw [hc]; exact mem_singleton_self c
      exact hbB (h ▸ hcB)
    refine hvt.not_isCutVertex c ?_
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨a, b, hac, hbc, hG.preconnected a b, fun p ↦ ?_⟩
    obtain ⟨w, hw, hwb⟩ := exists_mem_vertexBoundary_of_walk p ha hbS
    rw [hc, mem_singleton] at hwb
    exact hwb ▸ hw

/-- A *fragment* of `G` (Godsil–Royle, Section 3.4) is a nonempty set `S` whose exterior vertex
boundary has at most two vertices and does not exhaust the rest of the graph, so that removing
`G.vertexBoundary S` separates `S` from some vertex. An *atom* is a fragment of minimum size. -/
private def IsFragment [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  S.Nonempty ∧ #(G.vertexBoundary S) ≤ 2 ∧ (S ∪ G.vertexBoundary S)ᶜ.Nonempty

private lemma isFragment_compl [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {S : Finset V}
    (hS : IsFragment G S) :
    IsFragment G (S ∪ G.vertexBoundary S)ᶜ := by
  refine ⟨hS.2.2, (card_le_card (G.vertexBoundary_compl_union_subset S)).trans hS.2.1, ?_⟩
  obtain ⟨a, ha⟩ := hS.1
  refine ⟨a, mem_compl.2 fun h ↦ ?_⟩
  rcases mem_union.1 h with h1 | h2
  · exact mem_compl.1 h1 (mem_union_left _ ha)
  · exact (mem_vertexBoundary.1 (G.vertexBoundary_compl_union_subset S h2)).1 ha

private lemma isFragment_image_iso [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (φ : G ≃g G)
    {S : Finset V} (hS : IsFragment G S) :
    IsFragment G (S.image φ) := by
  refine ⟨hS.1.image φ, ?_, ?_⟩
  · rw [vertexBoundary_image_iso, card_image_of_injective _ φ.injective]
    exact hS.2.1
  · obtain ⟨b, hb⟩ := hS.2.2
    refine ⟨φ b, mem_compl.2 fun h ↦ ?_⟩
    rw [vertexBoundary_image_iso, ← image_union, mem_image] at h
    obtain ⟨c, hc, hcb⟩ := h
    exact mem_compl.1 hb (φ.injective hcb ▸ hc)

/-- The two opposite crosses of a `3 × 3` grid of partitions together count each separator vertex
exactly once. -/
private lemma card_grid_sum [DecidableEq V] {X T_X X' Y T_Y Y' : Finset V}
    (hXcov : ∀ w, w ∈ X ∨ w ∈ T_X ∨ w ∈ X')
    (hX1 : Disjoint X T_X) (hX2 : Disjoint X X') (hX3 : Disjoint T_X X')
    (hYcov : ∀ w, w ∈ Y ∨ w ∈ T_Y ∨ w ∈ Y')
    (hY1 : Disjoint Y T_Y) (hY2 : Disjoint Y Y') (hY3 : Disjoint T_Y Y') :
    #((T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y)) + #((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) =
      #T_X + #T_Y := by
  have hd1 : Disjoint (T_X ∩ Y) (T_X ∩ T_Y) := hY1.mono inter_subset_right inter_subset_right
  have hd2 : Disjoint ((T_X ∩ Y) ∪ (T_X ∩ T_Y)) (X ∩ T_Y) :=
    hX1.symm.mono (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have hd3 : Disjoint (T_X ∩ Y') (T_X ∩ T_Y) := hY3.symm.mono inter_subset_right inter_subset_right
  have hd4 : Disjoint ((T_X ∩ Y') ∪ (T_X ∩ T_Y)) (X' ∩ T_Y) :=
    hX3.mono (union_subset inter_subset_left inter_subset_left) inter_subset_left
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
    card_union_of_disjoint hd4, card_union_of_disjoint hd3]
  have hTX : #(T_X ∩ Y) + #(T_X ∩ T_Y) + #(T_X ∩ Y') = #T_X := by
    have hdisj : Disjoint ((T_X ∩ Y) ∪ (T_X ∩ T_Y)) (T_X ∩ Y') := by
      refine disjoint_union_left.2 ⟨?_, ?_⟩
      · exact hY2.mono inter_subset_right inter_subset_right
      · exact hY3.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hdisj]
    congr 1
    ext w
    simp only [mem_union, mem_inter]
    rcases hYcov w with hw | hw | hw <;> tauto
  have hTY : #(X ∩ T_Y) + #(T_X ∩ T_Y) + #(X' ∩ T_Y) = #T_Y := by
    have hd5 : Disjoint (X ∩ T_Y) (T_X ∩ T_Y) := hX1.mono inter_subset_left inter_subset_left
    have hdisj : Disjoint ((X ∩ T_Y) ∪ (T_X ∩ T_Y)) (X' ∩ T_Y) := by
      refine disjoint_union_left.2 ⟨?_, ?_⟩
      · exact hX2.mono inter_subset_left inter_subset_left
      · exact hX3.mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint hd5, ← card_union_of_disjoint hdisj]
    congr 1
    ext w
    simp only [mem_union, mem_inter]
    rcases hXcov w with hw | hw | hw <;> tauto
  omega

private lemma exists_isFragment_of_forall_walk_mem [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u v x y : V} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hcut : ∀ p : G.Walk x y, ∃ w ∈ p.support, w ≠ u → w = v) :
    ∃ S : Finset V, IsFragment G S := by
  classical
  let S₀ : Finset V := univ.filter fun z ↦
    z ≠ u ∧ z ≠ v ∧ ∃ p : G.Walk x z, ∀ w ∈ p.support, w ≠ u ∧ w ≠ v
  have hxS₀ : x ∈ S₀ := mem_filter.2 ⟨mem_univ x, hxu, hxv, Walk.nil, by simp [hxu, hxv]⟩
  have hsub : G.vertexBoundary S₀ ⊆ {u, v} := by
    intro w hw
    obtain ⟨hwS, z, hz, hzw⟩ := mem_vertexBoundary.1 hw
    obtain ⟨-, -, -, p, hp⟩ := mem_filter.1 hz
    by_contra hwuv
    simp only [mem_insert, mem_singleton, not_or] at hwuv
    refine hwS (mem_filter.2 ⟨mem_univ w, hwuv.1, hwuv.2, p.concat hzw, fun t ht ↦ ?_⟩)
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hp t ht
    · exact hwuv
  have hyS₀ : y ∉ S₀ := by
    intro hy
    obtain ⟨-, -, -, p, hp⟩ := mem_filter.1 hy
    obtain ⟨w, hw, hwuv⟩ := hcut p
    exact (hp w hw).2 (hwuv (hp w hw).1)
  have hyB₀ : y ∉ G.vertexBoundary S₀ := fun h ↦ by
    have := hsub h
    simp only [mem_insert, mem_singleton] at this
    exact this.elim hyu hyv
  exact ⟨S₀, ⟨x, hxS₀⟩, (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp)),
    ⟨y, mem_compl.2 fun h ↦ (mem_union.1 h).elim hyS₀ hyB₀⟩⟩

/-- **Opposite corner lemma** (Godsil–Royle, Lemma 3.4.1 grid count). Let `X ∪ T_X ∪ X'` and
`Y ∪ T_Y ∪ Y'` be partitions as given by `vertexBoundary_partition` with separators of size at
most two. If the corner `X ∩ Y` is nonempty with boundary of size at least three, then the
opposite corner `X' ∩ Y'` is empty and its cross `(T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)` has at
most one vertex. -/
private lemma opposite_corner_eq_empty [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) {X T_X X' Y T_Y Y' : Finset V}
    (hXcov : ∀ w, w ∈ X ∨ w ∈ T_X ∨ w ∈ X')
    (hX1 : Disjoint X T_X) (hX2 : Disjoint X X') (hX3 : Disjoint T_X X')
    (hXX' : ∀ a ∈ X, ∀ b ∈ X', ¬G.Adj a b)
    (hYcov : ∀ w, w ∈ Y ∨ w ∈ T_Y ∨ w ∈ Y')
    (hY1 : Disjoint Y T_Y) (hY2 : Disjoint Y Y') (hY3 : Disjoint T_Y Y')
    (hYY' : ∀ a ∈ Y, ∀ b ∈ Y', ¬G.Adj a b)
    (hTX : #T_X ≤ 2) (hTY : #T_Y ≤ 2) (hXYne : (X ∩ Y).Nonempty)
    (hXY : 3 ≤ #(G.vertexBoundary (X ∩ Y))) :
    X' ∩ Y' = ∅ ∧ #((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) ≤ 1 := by
  -- Grid count: the two crosses together have `#T_X + #T_Y ≤ 4` vertices, and the first one
  -- contains the boundary of `X ∩ Y`, so the opposite cross has at most one vertex.
  have hgrid := card_grid_sum hXcov hX1 hX2 hX3 hYcov hY1 hY2 hY3
  have hsub1 := G.vertexBoundary_inter_subset hXcov hYcov hXX' hYY'
  have hsub2 : G.vertexBoundary (X' ∩ Y') ⊆ (T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y) :=
    G.vertexBoundary_inter_subset (fun w ↦ by rcases hXcov w with h | h | h <;> tauto)
      (fun w ↦ by rcases hYcov w with h | h | h <;> tauto)
      (fun a ha b hb h ↦ hXX' b hb a ha h.symm) (fun a ha b hb h ↦ hYY' b hb a ha h.symm)
  have hc2 : #((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) ≤ 1 := by
    have hc1 := hXY.trans (card_le_card hsub1)
    omega
  refine ⟨?_, hc2⟩
  -- Opposite corner: a nonempty `X' ∩ Y'` is separated from `X ∩ Y` by its boundary, which
  -- then has at least two vertices by vertex-transitivity, contradicting `hc2`.
  by_contra hne
  have hne' : (X' ∩ Y').Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  have hcompl : ((X' ∩ Y') ∪ G.vertexBoundary (X' ∩ Y'))ᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := hXYne
    refine ⟨z, mem_compl.2 fun h ↦ ?_⟩
    rcases mem_union.1 h with h1 | h2
    · exact Finset.disjoint_left.1 hX2 (mem_inter.1 hz).1 (mem_inter.1 h1).1
    · obtain ⟨-, a, ha, haz⟩ := mem_vertexBoundary.1 h2
      exact hXX' z (mem_inter.1 hz).1 a (mem_inter.1 ha).1 haz.symm
  have h2 := two_le_card_vertexBoundary hvt hG hne' hcompl
  have hle := (card_le_card hsub2).trans hc2
  omega

/-- **Distinct atoms are disjoint** (Godsil–Royle, Lemma 3.4.2): two distinct atoms of a
connected vertex-transitive graph do not meet. -/
private lemma disjoint_of_isAtom [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) {A B : Finset V} (hA : IsFragment G A)
    (hmin : ∀ S, IsFragment G S → #A ≤ #S) (hB : IsFragment G B) (hBcard : #B = #A)
    (hBA : B ≠ A) : Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hABne : (A ∩ B).Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  set T_A := G.vertexBoundary A
  set T_B := G.vertexBoundary B
  set A' := (A ∪ T_A)ᶜ
  set B' := (B ∪ T_B)ᶜ
  obtain ⟨hAcov, hA_d1, hA_d2, hA_d3, hAA'⟩ := G.vertexBoundary_partition A
  obtain ⟨hBcov, hB_d1, hB_d2, hB_d3, hBB'⟩ := G.vertexBoundary_partition B
  have hAB_lt : #(A ∩ B) < #A := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h ↦ ?_⟩)
    have hsub : A ⊆ B := h ▸ inter_subset_right
    exact hBA (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hAB_compl : ((A ∩ B) ∪ G.vertexBoundary (A ∩ B))ᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := hA.2.2
    refine ⟨z, mem_compl.2 fun h ↦ ?_⟩
    rcases mem_union.1 h with h1 | h2
    · exact mem_compl.1 hz (mem_union_left _ (mem_inter.1 h1).1)
    · obtain ⟨-, a, ha, haz⟩ := mem_vertexBoundary.1 h2
      exact hAA' a (mem_inter.1 ha).1 z hz haz
  -- Minimality: `A ∩ B` is smaller than the atom `A`, so it is not a fragment, and its boundary
  -- has at least three vertices.
  have hAB_bdry : 3 ≤ #(G.vertexBoundary (A ∩ B)) := by
    by_contra hlt
    have hfrag : IsFragment G (A ∩ B) := ⟨hABne, by omega, hAB_compl⟩
    have := hmin _ hfrag
    omega
  -- Opposite corner: `A' ∩ B'` is empty and the opposite cross has at most one vertex.
  obtain ⟨hA'B'_empty, hc2⟩ := opposite_corner_eq_empty hvt hG hAcov hA_d1 hA_d2 hA_d3 hAA'
    hBcov hB_d1 hB_d2 hB_d3 hBB' hA.2.1 hB.2.1 hABne hAB_bdry
  -- Final count: `A'` and `B'` are atoms' complements, so `#A ≤ #A'`, `#A ≤ #B'`, which forces
  -- `A ∩ B` to be empty.
  have hA'min : #A ≤ #A' := hmin A' (isFragment_compl hA)
  have hB'min : #A ≤ #B' := hmin B' (isFragment_compl hB)
  have hA'sub : A' ⊆ (B \ (A ∩ B)) ∪ (A' ∩ T_B) := by
    intro w hw
    rcases hBcov w with hwB | hwTB | hwB'
    · exact mem_union_left _
        (mem_sdiff.2 ⟨hwB, fun h ↦ Finset.disjoint_left.1 hA_d2 (mem_inter.1 h).1 hw⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hw, hwTB⟩)
    · exact (notMem_empty w (hA'B'_empty ▸ mem_inter.2 ⟨hw, hwB'⟩)).elim
  have hB'sub : B' ⊆ (A \ (A ∩ B)) ∪ (T_A ∩ B') := by
    intro w hw
    rcases hAcov w with hwA | hwTA | hwA'
    · exact mem_union_left _
        (mem_sdiff.2 ⟨hwA, fun h ↦ Finset.disjoint_left.1 hB_d2 (mem_inter.1 h).2 hw⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hwTA, hw⟩)
    · exact (notMem_empty w (hA'B'_empty ▸ mem_inter.2 ⟨hwA', hw⟩)).elim
  have hcardA' : #A' ≤ #B - #(A ∩ B) + #(A' ∩ T_B) := by
    refine (card_le_card hA'sub).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset inter_subset_right]
  have hcardB' : #B' ≤ #A - #(A ∩ B) + #(T_A ∩ B') := by
    refine (card_le_card hB'sub).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset inter_subset_left]
  have hsum_le : #(T_A ∩ B') + #(A' ∩ T_B) ≤ 1 := by
    have hdisj : Disjoint (T_A ∩ B') (A' ∩ T_B) :=
      hA_d3.mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint hdisj]
    refine (card_le_card ?_).trans hc2
    intro w hw
    rcases mem_union.1 hw with h1 | h2
    · exact mem_union_left _ (mem_union_left _ h1)
    · exact mem_union_right _ h2
  have hAB_pos : 1 ≤ #(A ∩ B) := hABne.card_pos
  omega

/-- **An atom misses the far side of another** (Godsil–Royle, Lemma 3.4.3): if a disjoint atom
`B` meets the boundary of an atom `A` with `2 ≤ #A`, then `B` misses the far side
`(A ∪ G.vertexBoundary A)ᶜ`. -/
private lemma compl_inter_atom_eq_empty [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) {A B : Finset V} (hA : IsFragment G A)
    (hmin : ∀ S, IsFragment G S → #A ≤ #S) (hA2 : 2 ≤ #A) (hB : IsFragment G B)
    (hBcard : #B = #A) (hAB_disj : Disjoint A B) {u₀ : V} (hu₀ : u₀ ∈ G.vertexBoundary A)
    (hu₀B : u₀ ∈ B) : (A ∪ G.vertexBoundary A)ᶜ ∩ B = ∅ := by
  set T_A := G.vertexBoundary A
  set A' := (A ∪ T_A)ᶜ
  set T_B := G.vertexBoundary B
  set B' := (B ∪ T_B)ᶜ
  obtain ⟨hAcov, hA_d1, hA_d2, hA_d3, hAA'⟩ := G.vertexBoundary_partition A
  obtain ⟨hBcov, hB_d1, hB_d2, hB_d3, hBB'⟩ := G.vertexBoundary_partition B
  by_contra hne
  have hA'Bne : (A' ∩ B).Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  have hA'B_lt : #(A' ∩ B) < #A := by
    rw [← hBcard]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun h ↦ ?_⟩)
    have : u₀ ∈ A' ∩ B := h.symm ▸ hu₀B
    exact mem_compl.1 (mem_inter.1 this).1 (mem_union_right _ hu₀)
  have hA'B_compl : ((A' ∩ B) ∪ G.vertexBoundary (A' ∩ B))ᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := hB.2.2
    refine ⟨z, mem_compl.2 fun h ↦ ?_⟩
    rcases mem_union.1 h with h1 | h2
    · exact mem_compl.1 hz (mem_union_left _ (mem_inter.1 h1).2)
    · obtain ⟨-, a, ha, haz⟩ := mem_vertexBoundary.1 h2
      exact hBB' a (mem_inter.1 ha).2 z hz haz
  -- Minimality: `A' ∩ B` is smaller than the atom `B`, so its boundary has at least three
  -- vertices.
  have hA'B_bdry : 3 ≤ #(G.vertexBoundary (A' ∩ B)) := by
    by_contra hlt
    have := hmin _ ⟨hA'Bne, by omega, hA'B_compl⟩
    omega
  -- Opposite corner, applied with the roles of `A` and `A'` swapped.
  obtain ⟨hAB'_empty, hc2⟩ := opposite_corner_eq_empty hvt hG
    (fun w ↦ by rcases hAcov w with h | h | h <;> tauto) hA_d3.symm hA_d2.symm hA_d1.symm
    (fun a ha b hb h ↦ hAA' b hb a ha h.symm) hBcov hB_d1 hB_d2 hB_d3 hBB' hA.2.1 hB.2.1
    hA'Bne hA'B_bdry
  -- Final count: `A ⊆ T_B` meets the opposite cross, so `#A ≤ 1`.
  have hA_sub_TB : A ⊆ A ∩ T_B := fun w hw ↦ by
    rcases hBcov w with hwB | hwTB | hwB'
    · exact (Finset.disjoint_left.1 hAB_disj hw hwB).elim
    · exact mem_inter.2 ⟨hw, hwTB⟩
    · exact (notMem_empty w (hAB'_empty ▸ mem_inter.2 ⟨hw, hwB'⟩)).elim
  have hle : #A ≤ 1 :=
    (card_le_card hA_sub_TB).trans ((card_le_card subset_union_right).trans hc2)
  omega

/-- **No atom of size two equals a boundary** (Godsil–Royle, Theorem 3.4.4 base case): if an atom
`A` of size two is mapped by an automorphism onto its own boundary, then `A ∪ φ '' A` is a
`3`-regular component on four vertices, contradicting connectedness. -/
private lemma false_of_atom_eq_vertexBoundary [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hdeg : ∀ v, 3 ≤ G.degree v)
    {A : Finset V} (hA : IsFragment G A) (hAeq2 : #A = 2) (φ : G ≃g G)
    (hAB_disj : Disjoint A (A.image φ)) (hB_eq_TA : A.image φ = G.vertexBoundary A) : False := by
  set B : Finset V := A.image φ
  have hBcard2 : #B = 2 := by rw [card_image_of_injective A φ.injective, hAeq2]
  obtain ⟨a₁, a₂, ha12, hAeq⟩ := Finset.card_eq_two.1 hAeq2
  obtain ⟨b₁, b₂, hb12, hBeq⟩ := Finset.card_eq_two.1 hBcard2
  have hcardAB : #(A ∪ B) = 4 := by
    rw [card_union_of_disjoint hAB_disj, hAeq2, hBcard2]
  -- Each vertex of `A` has all its neighbours in `A ∪ B` and degree three.
  have hnbr_A : ∀ w ∈ A, G.neighborFinset w = (A ∪ B).erase w ∧ G.degree w = 3 := by
    intro w hw
    have hsub : G.neighborFinset w ⊆ (A ∪ B).erase w := by
      intro z hz
      rw [mem_neighborFinset] at hz
      refine mem_erase.2 ⟨hz.ne', ?_⟩
      by_cases hzA : z ∈ A
      · exact mem_union_left _ hzA
      · exact mem_union_right _ (hB_eq_TA.symm ▸ mem_vertexBoundary.2 ⟨hzA, w, hw, hz⟩)
    have hcard_er : #((A ∪ B).erase w) = 3 := by
      rw [card_erase_of_mem (mem_union_left _ hw), hcardAB]
    have hdw : 3 ≤ #(G.neighborFinset w) := by
      rw [card_neighborFinset_eq_degree]; exact hdeg w
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨heq, by rw [← card_neighborFinset_eq_degree, heq, hcard_er]⟩
  have ha₁A : a₁ ∈ A := by rw [hAeq]; simp
  have ha₂A : a₂ ∈ A := by rw [hAeq]; simp
  have ha12_adj : G.Adj a₁ a₂ := by
    have h := (hnbr_A a₁ ha₁A).1
    rw [← mem_neighborFinset, h]
    exact mem_erase.2 ⟨ha12.symm, mem_union_left _ ha₂A⟩
  have hb12_adj : G.Adj b₁ b₂ := by
    have hφa₁ : φ a₁ ∈ B := mem_image.2 ⟨a₁, ha₁A, rfl⟩
    have hφa₂ : φ a₂ ∈ B := mem_image.2 ⟨a₂, ha₂A, rfl⟩
    have hφne : φ a₁ ≠ φ a₂ := fun h ↦ ha12 (φ.injective h)
    have hφadj : G.Adj (φ a₁) (φ a₂) := φ.map_adj_iff.2 ha12_adj
    rw [hBeq] at hφa₁ hφa₂
    simp only [mem_insert, mem_singleton] at hφa₁ hφa₂
    rcases hφa₁ with h1 | h1 <;> rcases hφa₂ with h2 | h2
    · exact (hφne (h1.trans h2.symm)).elim
    · rwa [h1, h2] at hφadj
    · exact (h1 ▸ h2 ▸ hφadj).symm
    · exact (hφne (h1.trans h2.symm)).elim
  have := hG.nonempty
  obtain ⟨d, hreg⟩ := hvt.exists_isRegularOfDegree
  have hd3 : d = 3 := (hreg a₁).symm.trans (hnbr_A a₁ ha₁A).2
  -- By regularity the same holds for `B`, so `A ∪ B` is closed under adjacency.
  have hnbr_B : ∀ w ∈ B, G.neighborFinset w ⊆ A ∪ B := by
    intro w hw
    have hsub : (A ∪ B).erase w ⊆ G.neighborFinset w := by
      intro z hz
      obtain ⟨hzw, hzAB⟩ := mem_erase.1 hz
      rw [mem_neighborFinset]
      rcases mem_union.1 hzAB with hzA | hzB
      · have := (hnbr_A z hzA).1
        have hw_mem : w ∈ G.neighborFinset z := by
          rw [this]
          exact mem_erase.2 ⟨hzw.symm, mem_union_right _ hw⟩
        rw [mem_neighborFinset] at hw_mem
        exact hw_mem.symm
      · rw [hBeq] at hw hzB
        simp only [mem_insert, mem_singleton] at hw hzB
        rcases hw with rfl | rfl <;> rcases hzB with rfl | rfl
        · exact (hzw rfl).elim
        · exact hb12_adj
        · exact hb12_adj.symm
        · exact (hzw rfl).elim
    have hcard_er : #((A ∪ B).erase w) = 3 := by
      rw [card_erase_of_mem (mem_union_right _ hw), hcardAB]
    have hdw : #(G.neighborFinset w) = 3 := by
      rw [card_neighborFinset_eq_degree, hreg w, hd3]
    rw [← Finset.eq_of_subset_of_card_le hsub (by omega)]
    exact erase_subset w (A ∪ B)
  -- Contradiction with connectedness: a walk from `A` to a vertex outside `A ∪ B` must leave it.
  obtain ⟨z, hz⟩ := hA.2.2
  have hzAB : z ∉ A ∪ B := by
    rw [hB_eq_TA]; exact mem_compl.1 hz
  obtain ⟨p⟩ := hG a₁ z
  obtain ⟨w, -, hw⟩ := exists_mem_vertexBoundary_of_walk p (mem_union_left _ ha₁A) hzAB
  obtain ⟨hwAB, t, htAB, htw⟩ := mem_vertexBoundary.1 hw
  rcases mem_union.1 htAB with htA | htB
  · have := (hnbr_A t htA).1
    have hw_er : w ∈ (A ∪ B).erase t := this ▸ (mem_neighborFinset G t w).2 htw
    exact hwAB (mem_of_mem_erase hw_er)
  · exact hwAB (hnbr_B t htB ((mem_neighborFinset G t w).2 htw))

/-- In a connected finite vertex-transitive graph of degree at least three, no pair of vertices
separates the graph. -/
private lemma exists_walk_avoiding_pair [Fintype V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hdeg : ∀ v, 3 ≤ G.degree v) {u v x y : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    ∃ q : G.Walk x y, ∀ w ∈ q.support, w ≠ u ∧ w ≠ v := by
  classical
  by_contra hcut
  push Not at hcut
  obtain ⟨S₀, hS₀⟩ := exists_isFragment_of_forall_walk_mem hxu hxv hyu hyv hcut
  let Frags : Finset (Finset V) := univ.filter fun S ↦ IsFragment G S
  have hFrags : Frags.Nonempty := ⟨S₀, mem_filter.2 ⟨mem_univ _, hS₀⟩⟩
  obtain ⟨A, hAmem, hAmin⟩ := Frags.exists_min_image Finset.card hFrags
  have hA : IsFragment G A := (mem_filter.1 hAmem).2
  have hmin : ∀ S, IsFragment G S → #A ≤ #S := fun S hS ↦
    hAmin S (mem_filter.2 ⟨mem_univ _, hS⟩)
  have hA2 : 2 ≤ #A := by
    by_contra hlt
    have hA1 : #A = 1 := by
      have := hA.1.card_pos
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA1
    have hsub : G.neighborFinset a ⊆ G.vertexBoundary {a} := fun w hw ↦ by
      rw [mem_neighborFinset] at hw
      exact mem_vertexBoundary.2 ⟨by simp [hw.ne'], a, mem_singleton_self a, hw⟩
    have h1 := hdeg a
    rw [← card_neighborFinset_eq_degree] at h1
    have h2 := (card_le_card hsub).trans hA.2.1
    omega
  set T_A := G.vertexBoundary A
  have hTA_pos : 2 ≤ #T_A := two_le_card_vertexBoundary hvt hG hA.1 hA.2.2
  obtain ⟨u₀, hu₀⟩ : T_A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a₀, ha₀⟩ := hA.1
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.1 hvt a₀ u₀
  let B : Finset V := A.image φ
  have hB : IsFragment G B := isFragment_image_iso φ hA
  have hBcard : #B = #A := card_image_of_injective A φ.injective
  have hu₀B : u₀ ∈ B := mem_image.2 ⟨a₀, ha₀, hφ⟩
  have hBA : B ≠ A := fun h ↦ (mem_vertexBoundary.1 hu₀).1 (h ▸ hu₀B)
  have hAB_disj : Disjoint A B := disjoint_of_isAtom hvt hG hA hmin hB hBcard hBA
  have hA'B_empty := compl_inter_atom_eq_empty hvt hG hA hmin hA2 hB hBcard hAB_disj hu₀ hu₀B
  obtain ⟨hAcov, -, -, -, -⟩ := G.vertexBoundary_partition A
  have hB_sub_TA : B ⊆ T_A := fun w hw ↦ by
    rcases hAcov w with hwA | hwTA | hwA'
    · exact (Finset.disjoint_left.1 hAB_disj hwA hw).elim
    · exact hwTA
    · exact (notMem_empty w (hA'B_empty ▸ mem_inter.2 ⟨hwA', hw⟩)).elim
  have hAeq2 : #A = 2 := by
    have := (card_le_card hB_sub_TA).trans hA.2.1
    omega
  have hTA2 : #T_A ≤ 2 := hA.2.1
  have hB_eq_TA : B = T_A := Finset.eq_of_subset_of_card_le hB_sub_TA (by omega)
  exact false_of_atom_eq_vertexBoundary hvt hG hdeg hA hAeq2 φ hAB_disj hB_eq_TA

/-- A connected finite vertex-transitive graph of degree at least three is `3`-vertex-connected.

Proved via the fragment/atom method of Mader (1970) and Watkins (1970); see Godsil and Royle,
*Algebraic Graph Theory*, Sections 3.3–3.4. -/
theorem IsVertexTransitive.isVertexConnected_three [Finite V] [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hdeg : ∀ v, 3 ≤ G.degree v) :
    G.IsVertexConnected 3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v₀⟩ := hG.nonempty
  have hlt : G.degree v₀ < Fintype.card V := by
    convert G.degree_lt_card_verts v₀
  have hcard : 3 + 1 ≤ Fintype.card V := by
    have := hdeg v₀
    omega
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  · rw [reachable_induce_iff]
    simp only [Set.mem_compl_iff] at hx hy ⊢
    have hs_card : s.toFinset.card < 3 := by
      have h1 : (s.toFinset.card : ℕ∞) = s.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      exact_mod_cast h1.trans_lt hs
    rcases (by omega : s.toFinset.card = 0 ∨ s.toFinset.card = 1 ∨ s.toFinset.card = 2) with
      h0 | h1 | h2
    · have hs0 : s = ∅ := Set.toFinset_eq_empty.1 (Finset.card_eq_zero.1 h0)
      subst hs0
      obtain ⟨q⟩ := hG.preconnected x y
      exact ⟨q, fun _ _ ↦ Set.notMem_empty _⟩
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
      have hsu : ∀ w, w ∈ s ↔ w = u := fun w ↦ by
        rw [← Set.mem_toFinset, hu, mem_singleton]
      have hxu : x ≠ u := fun h ↦ hx ((hsu x).2 h)
      have hyu : y ≠ u := fun h ↦ hy ((hsu y).2 h)
      obtain ⟨q, hq⟩ := exists_walk_avoiding_pair hvt hG (fun w ↦ by convert hdeg w) hxu hxu hyu hyu
      exact ⟨q, fun w hw hws ↦ (hq w hw).1 ((hsu w).1 hws)⟩
    · obtain ⟨u, v, -, huv⟩ := Finset.card_eq_two.1 h2
      have hsuv : ∀ w, w ∈ s ↔ w = u ∨ w = v := fun w ↦ by
        rw [← Set.mem_toFinset, huv, mem_insert, mem_singleton]
      have hxu : x ≠ u := fun h ↦ hx ((hsuv x).2 (.inl h))
      have hxv : x ≠ v := fun h ↦ hx ((hsuv x).2 (.inr h))
      have hyu : y ≠ u := fun h ↦ hy ((hsuv y).2 (.inl h))
      have hyv : y ≠ v := fun h ↦ hy ((hsuv y).2 (.inr h))
      obtain ⟨q, hq⟩ := exists_walk_avoiding_pair hvt hG (fun w ↦ by convert hdeg w) hxu hxv hyu hyv
      exact ⟨q, fun w hw hws ↦ ((hsuv w).1 hws).elim (hq w hw).1 (hq w hw).2⟩

end ThreeConnected

end SimpleGraph
