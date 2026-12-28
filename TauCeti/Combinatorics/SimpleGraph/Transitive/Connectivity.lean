/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Vertex.Connectivity
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Separator
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Vertex.Boundary
import TauCeti.Combinatorics.SimpleGraph.Sum
import TauCeti.Data.Finset.Card

/-!
# Connectivity of vertex-transitive graphs

This file proves basic vertex-connectivity bounds for edge-finite and finite vertex-transitive
graphs: edge-finite vertex-transitive graphs have
no cut vertices (hence when connected on at least three vertices they are `2`-vertex-connected and
have minimum degree at least two), and when connected with degree at least three they are
`3`-vertex-connected. Three-connectivity is proved by the fragment/atom method of Mader (1970)
and Watkins (1970), following Godsil and Royle, Sections 3.3–3.4.

## Main results

* `SimpleGraph.IsVertexTransitive.not_isCutVertex`: an edge-finite vertex-transitive graph has no
  cut vertex.
* `SimpleGraph.IsVertexTransitive.isVertexConnected_two`: a connected edge-finite
  vertex-transitive graph on at least three vertices is `2`-vertex-connected.
* `SimpleGraph.IsVertexTransitive.two_le_degree`: a connected vertex-transitive graph on at
  least three vertices has degree at least two at every vertex of finite degree.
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

/-- An edge-finite vertex-transitive graph has no cut vertex. -/
theorem IsVertexTransitive.not_isCutVertex [Finite G.edgeSet] (hvt : G.IsVertexTransitive) (w : V) :
    ¬G.IsCutVertex w := by
  have : Nonempty V := ⟨w⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.1 hvt u w
  rw [← hφ]
  exact fun hw ↦ hp.not_isCutVertex_of_forall_length_le hmax (φ.isCutVertex_iff.1 hw)

/-- A connected edge-finite vertex-transitive graph on at least three vertices is
`2`-vertex-connected. -/
theorem IsVertexTransitive.isVertexConnected_two [Finite G.edgeSet] (hvt : G.IsVertexTransitive)
    (hG : G.Connected) (hV : 3 ≤ ENat.card V) : G.IsVertexConnected 2 :=
  isVertexConnected_two_iff.2 ⟨hV, hG, hvt.not_isCutVertex⟩

/-- A connected vertex-transitive graph on at least three vertices has degree at least two at
every vertex of finite degree. -/
theorem IsVertexTransitive.two_le_degree (hvt : G.IsVertexTransitive) (hG : G.Connected)
    (hV : 3 ≤ ENat.card V) (v : V) [Fintype (G.neighborSet v)] : 2 ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  have : Nontrivial V :=
    (ENat.one_lt_card_iff_nontrivial V).1 (lt_of_lt_of_le (by decide) hV)
  have hpos : 0 < G.degree v := hG.preconnected.degree_pos_of_nontrivial v
  have hdeg1 : G.degree v = 1 := by omega
  obtain ⟨w, hvw, hv_uniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := G)).1 hdeg1
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.1 hvt v w
  have hφw : φ.symm w = v := by rw [← hφ, φ.symm_apply_apply]
  have hw_uniq : ∀ u, G.Adj w u → u = v := fun u hu ↦ by
    have h1 : G.Adj v (φ.symm u) := hφw ▸ φ.symm.map_adj_iff.2 hu
    have h2 : G.Adj (φ.symm w) (φ.symm v) := φ.symm.map_adj_iff.2 hvw.symm
    rw [hφw] at h2
    exact φ.symm.injective ((hv_uniq _ h1).trans (hv_uniq _ h2).symm)
  obtain ⟨e⟩ := hG.preconnected.nonempty_iso_top_fin_two_of_adj hvw hv_uniq hw_uniq
  rw [ENat.card_congr e.toEquiv, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hV
  have : (3 : ℕ) ≤ 2 := by exact_mod_cast hV
  omega

/-! ### Three-connectivity for degree at least three -/

section ThreeConnected

/-- A *fragment* of `G` (Godsil–Royle, Section 3.4) is a nonempty set `S` whose exterior vertex
boundary has at most two vertices and does not exhaust the rest of the graph, so that removing
`G.vertexBoundary S` separates `S` from some vertex. An *atom* is a fragment of minimum size. -/
private def IsFragment [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (S : Finset V) : Prop :=
  S.Nonempty ∧ #(G.vertexBoundary S) ≤ 2 ∧ (S ∪ G.vertexBoundary S)ᶜ.Nonempty

private lemma isFragment_compl [Fintype V] [DecidableEq V] [G.LocallyFinite] {S : Finset V}
    (hS : IsFragment G S) :
    IsFragment G (S ∪ G.vertexBoundary S)ᶜ := by
  refine ⟨hS.2.2,
    (card_le_card (G.vertexBoundary_compl_union_vertexBoundary_subset S)).trans hS.2.1, ?_⟩
  obtain ⟨a, ha⟩ := hS.1
  refine ⟨a, mem_compl.2 fun h ↦ ?_⟩
  rcases mem_union.1 h with h1 | h2
  · exact mem_compl.1 h1 (mem_union_left _ ha)
  · exact (mem_vertexBoundary.1 (G.vertexBoundary_compl_union_vertexBoundary_subset S h2)).1 ha

private lemma isFragment_image_iso [Fintype V] [DecidableEq V] [G.LocallyFinite] (φ : G ≃g G)
    {S : Finset V} (hS : IsFragment G S) :
    IsFragment G (S.image φ) := by
  refine ⟨hS.1.image φ, ?_, ?_⟩
  · rw [φ.vertexBoundary_image, card_image_of_injective _ φ.injective]
    exact hS.2.1
  · obtain ⟨b, hb⟩ := hS.2.2
    refine ⟨φ b, mem_compl.2 fun h ↦ ?_⟩
    rw [φ.vertexBoundary_image, ← image_union, mem_image] at h
    obtain ⟨c, hc, hcb⟩ := h
    exact mem_compl.1 hb (φ.injective hcb ▸ hc)

private lemma exists_isFragment_of_isSeparator [Fintype V] [DecidableEq V] [G.LocallyFinite]
    {u v x y : V} (hsep : G.IsSeparator x y {u, v}) :
    ∃ S : Finset V, IsFragment G S := by
  classical
  let c : (G.induce ({u, v} : Set V)ᶜ).ConnectedComponent :=
    (G.induce ({u, v} : Set V)ᶜ).connectedComponentMk ⟨x, hsep.left_notMem⟩
  let S₀ : Finset V := c.vertsFinset
  have hxS₀ : x ∈ S₀ :=
    ConnectedComponent.mem_vertsFinset.2
      (ConnectedComponent.mem_image_val_supp_iff.2 ⟨hsep.left_notMem, rfl⟩)
  have hsub : G.vertexBoundary S₀ ⊆ {u, v} := by
    intro w hw
    obtain ⟨hwS, z, hz, hzw⟩ := mem_vertexBoundary.1 hw
    by_contra hwuv
    exact c.not_adj_of_mem_vertsFinset (by simpa using hwuv) hwS hz hzw.symm
  have hyS₀ : y ∉ S₀ := by
    intro hy'
    obtain ⟨_, hcy⟩ := ConnectedComponent.mem_image_val_supp_iff.1
      (ConnectedComponent.mem_vertsFinset.1 hy')
    exact hsep.not_reachable (ConnectedComponent.exact hcy.symm)
  have hyB₀ : y ∉ G.vertexBoundary S₀ := fun h ↦
    hsep.right_notMem (by simpa using hsub h)
  exact ⟨S₀, ⟨x, hxS₀⟩, (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp)),
    ⟨y, mem_compl.2 fun h ↦ (mem_union.1 h).elim hyS₀ hyB₀⟩⟩

/-- **Opposite corner lemma** (Godsil–Royle, Section 3.4). For two three-part covers `X, T_X, X'`
and `Y, T_Y, Y'` with separators of size at most two containing the boundaries of `X, X'` and
`Y, Y'` respectively, if the corner `X ∩ Y` is nonempty with boundary of size at least three,
then the opposite corner `X' ∩ Y'` is empty and its opposite union
`(T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)` has at most one vertex. -/
private lemma opposite_corner_eq_empty [DecidableEq V] [G.LocallyFinite]
    (h2 : G.IsVertexConnected 2) {X T_X X' Y T_Y Y' : Finset V}
    (hTXcov : T_X ⊆ Y ∪ T_Y ∪ Y') (hTYcov : T_Y ⊆ X ∪ T_X ∪ X')
    (hX : Disjoint X X') (hY : Disjoint Y Y')
    (hBX : G.vertexBoundary X ⊆ T_X) (hBX' : G.vertexBoundary X' ⊆ T_X)
    (hBY : G.vertexBoundary Y ⊆ T_Y) (hBY' : G.vertexBoundary Y' ⊆ T_Y)
    (hXX' : ∀ a ∈ X, ∀ b ∈ X', ¬G.Adj a b)
    (hTX : #T_X ≤ 2) (hTY : #T_Y ≤ 2) (hXYne : (X ∩ Y).Nonempty)
    (hXY : 3 ≤ #(G.vertexBoundary (X ∩ Y))) :
    X' ∩ Y' = ∅ ∧ #((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) ≤ 1 := by
  -- Grid count: the two opposite unions together have `#T_X + #T_Y ≤ 4` vertices, and the first
  -- contains the boundary of `X ∩ Y`, so the opposite union has at most one vertex.
  have hgrid := Finset.card_union_inter_add_card_union_inter_of_partition hTXcov hTYcov hX hY
  have hsub1 : G.vertexBoundary (X ∩ Y) ⊆ (T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y) :=
    (G.vertexBoundary_inter_subset X Y).trans <|
      union_subset_union
        (union_subset_union (inter_subset_inter_right hBX) (inter_subset_inter hBX hBY))
        (inter_subset_inter_left hBY)
  have hsub2 : G.vertexBoundary (X' ∩ Y') ⊆ (T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y) :=
    (G.vertexBoundary_inter_subset X' Y').trans <|
      union_subset_union
        (union_subset_union (inter_subset_inter_right hBX') (inter_subset_inter hBX' hBY'))
        (inter_subset_inter_left hBY')
  have hc2 : #((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) ≤ 1 := by
    have hc1 := hXY.trans (card_le_card hsub1)
    omega
  refine ⟨?_, hc2⟩
  -- Opposite corner: a nonempty `X' ∩ Y'` is separated from `X ∩ Y` by its boundary, which
  -- then has at least two vertices by `2`-vertex-connectivity, contradicting `hc2`.
  by_contra hne
  have hne' : (X' ∩ Y').Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  obtain ⟨z, hz⟩ := hXYne
  have hz_not : z ∉ (X' ∩ Y') ∪ G.vertexBoundary (X' ∩ Y') := fun h ↦ by
    rcases mem_union.1 h with h1 | h2'
    · exact Finset.disjoint_left.1 hX (mem_inter.1 hz).1 (mem_inter.1 h1).1
    · obtain ⟨-, a, ha, haz⟩ := mem_vertexBoundary.1 h2'
      exact hXX' z (mem_inter.1 hz).1 a (mem_inter.1 ha).1 haz.symm
  have hbdry2 : 2 ≤ #(G.vertexBoundary (X' ∩ Y')) := h2.le_card_vertexBoundary hne' hz_not
  have hle := (card_le_card hsub2).trans hc2
  omega

private lemma three_le_card_vertexBoundary_of_subset [Fintype V] [DecidableEq V] [G.LocallyFinite]
    {A B S : Finset V} (hmin : ∀ T, IsFragment G T → #A ≤ #T) (hB : IsFragment G B)
    (hSB : S ⊆ B) (hSne : S.Nonempty) (hSlt : #S < #A) :
    3 ≤ #(G.vertexBoundary S) := by
  have hS_compl : (S ∪ G.vertexBoundary S)ᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := hB.2.2
    refine ⟨z, mem_compl.2 fun h ↦ ?_⟩
    rcases mem_union.1 h with h1 | h2
    · exact mem_compl.1 hz (mem_union_left _ (hSB h1))
    · obtain ⟨-, a, ha, haz⟩ := mem_vertexBoundary.1 h2
      exact G.not_adj_of_notMem_union_vertexBoundary (hSB ha) (mem_compl.1 hz) haz
  by_contra hlt
  have := hmin S ⟨hSne, by omega, hS_compl⟩
  omega

/-- **Distinct atoms are disjoint** (Godsil–Royle, Section 3.4): two distinct atoms of a
`2`-vertex-connected graph do not meet. -/
private lemma disjoint_of_isAtom [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (h2 : G.IsVertexConnected 2) {A B : Finset V} (hA : IsFragment G A)
    (hmin : ∀ S, IsFragment G S → #A ≤ #S) (hB : IsFragment G B) (hBcard : #B = #A)
    (hBA : B ≠ A) : Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hABne : (A ∩ B).Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  set T_A := G.vertexBoundary A
  set T_B := G.vertexBoundary B
  set A' := (A ∪ T_A)ᶜ
  set B' := (B ∪ T_B)ᶜ
  have hA_d2 : Disjoint A A' := Disjoint.mono_left subset_union_left disjoint_compl_right
  have hA_d3 : Disjoint T_A A' := Disjoint.mono_left subset_union_right disjoint_compl_right
  have hB_d2 : Disjoint B B' := Disjoint.mono_left subset_union_left disjoint_compl_right
  have hAcov : A ∪ T_A ∪ A' = univ := Finset.union_compl (A ∪ T_A)
  have hBcov : B ∪ T_B ∪ B' = univ := Finset.union_compl (B ∪ T_B)
  have hAB_lt : #(A ∩ B) < #A := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h ↦ ?_⟩)
    have hsub : A ⊆ B := h ▸ inter_subset_right
    exact hBA (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Minimality: `A ∩ B` is smaller than the atom `A`, so its boundary has at least three vertices.
  have hAB_bdry : 3 ≤ #(G.vertexBoundary (A ∩ B)) :=
    three_le_card_vertexBoundary_of_subset hmin hB inter_subset_right hABne hAB_lt
  -- Opposite corner: `A' ∩ B'` is empty and the opposite union has at most one vertex.
  obtain ⟨hA'B'_empty, hc2⟩ := opposite_corner_eq_empty h2
    (hBcov ▸ subset_univ T_A) (hAcov ▸ subset_univ T_B) hA_d2 hB_d2
    Subset.rfl (G.vertexBoundary_compl_union_vertexBoundary_subset A)
    Subset.rfl (G.vertexBoundary_compl_union_vertexBoundary_subset B)
    (fun _ ha _ hb ↦ G.not_adj_of_notMem_union_vertexBoundary ha (mem_compl.1 hb))
    hA.2.1 hB.2.1 hABne hAB_bdry
  -- Final count: `A'` and `B'` are atoms' complements, so `#A ≤ #A'`, `#A ≤ #B'`, which forces
  -- `A ∩ B` to be empty.
  have hA'min : #A ≤ #A' := hmin A' (isFragment_compl hA)
  have hB'min : #A ≤ #B' := hmin B' (isFragment_compl hB)
  have hcardA' : #A' ≤ #(B \ A) + #(A' ∩ T_B) :=
    Finset.card_le_card_sdiff_add_card_inter hA_d2.symm
      (disjoint_compl_right_iff.1 (Finset.disjoint_iff_inter_eq_empty.2 hA'B'_empty))
  have hcardB' : #B' ≤ #(A \ B) + #(B' ∩ T_A) :=
    Finset.card_le_card_sdiff_add_card_inter hB_d2.symm
      (disjoint_compl_right_iff.1
        (Finset.disjoint_iff_inter_eq_empty.2 (inter_comm A' B' ▸ hA'B'_empty)))
  rw [card_sdiff] at hcardA'
  rw [card_sdiff, inter_comm B A, inter_comm B' T_A] at hcardB'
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

/-- **An atom misses the far side of another** (Godsil–Royle, Section 3.4): if a disjoint atom
`B` meets the boundary of an atom `A` with `2 ≤ #A`, then `B` misses the far side
`(A ∪ G.vertexBoundary A)ᶜ`. -/
private lemma compl_inter_atom_eq_empty [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (h2 : G.IsVertexConnected 2) {A B : Finset V} (hA : IsFragment G A)
    (hmin : ∀ S, IsFragment G S → #A ≤ #S) (hA2 : 2 ≤ #A) (hB : IsFragment G B)
    (hBcard : #B = #A) (hAB_disj : Disjoint A B) {u₀ : V} (hu₀ : u₀ ∈ G.vertexBoundary A)
    (hu₀B : u₀ ∈ B) : (A ∪ G.vertexBoundary A)ᶜ ∩ B = ∅ := by
  set T_A := G.vertexBoundary A
  set A' := (A ∪ T_A)ᶜ
  set T_B := G.vertexBoundary B
  set B' := (B ∪ T_B)ᶜ
  have hA_d2 : Disjoint A A' := Disjoint.mono_left subset_union_left disjoint_compl_right
  have hB_d2 : Disjoint B B' := Disjoint.mono_left subset_union_left disjoint_compl_right
  have hBcov : B ∪ T_B ∪ B' = univ := Finset.union_compl (B ∪ T_B)
  have hA'cov : A' ∪ T_A ∪ A = univ := by
    rw [union_assoc, union_comm T_A A, union_comm A' (A ∪ T_A)]
    exact Finset.union_compl (A ∪ T_A)
  by_contra hne
  have hA'Bne : (A' ∩ B).Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  have hA'B_lt : #(A' ∩ B) < #A := by
    rw [← hBcard]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun h ↦ ?_⟩)
    have : u₀ ∈ A' ∩ B := h.symm ▸ hu₀B
    exact mem_compl.1 (mem_inter.1 this).1 (mem_union_right _ hu₀)
  -- Minimality: `A' ∩ B` is smaller than the atom `B`, so its boundary has at least three
  -- vertices.
  have hA'B_bdry : 3 ≤ #(G.vertexBoundary (A' ∩ B)) :=
    three_le_card_vertexBoundary_of_subset hmin hB inter_subset_right hA'Bne hA'B_lt
  -- Opposite corner, applied with the roles of `A` and `A'` swapped.
  obtain ⟨hAB'_empty, hc2⟩ := opposite_corner_eq_empty h2
    (hBcov ▸ subset_univ T_A) (hA'cov ▸ subset_univ T_B) hA_d2.symm hB_d2
    (G.vertexBoundary_compl_union_vertexBoundary_subset A) Subset.rfl
    Subset.rfl (G.vertexBoundary_compl_union_vertexBoundary_subset B)
    (fun _ ha _ hb h ↦ G.not_adj_of_notMem_union_vertexBoundary hb (mem_compl.1 ha) h.symm)
    hA.2.1 hB.2.1 hA'Bne hA'B_bdry
  -- Final count: `A ⊆ T_B` meets the opposite union, so `#A ≤ 1`.
  have hA_sub_TB : A ⊆ T_B := hAB_disj.left_le_of_le_sup_left <|
    disjoint_compl_right_iff.1 (Finset.disjoint_iff_inter_eq_empty.2 hAB'_empty)
  have hle : #A ≤ 1 :=
    (card_le_card (subset_inter Subset.rfl hA_sub_TB)).trans
      ((card_le_card subset_union_right).trans hc2)
  omega

/-- If a disjoint atom `B` meets the boundary of an atom `A` with `2 ≤ #A`, then `B` lies
entirely inside `G.vertexBoundary A`. -/
private lemma atom_subset_vertexBoundary [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (h2 : G.IsVertexConnected 2) {A B : Finset V} (hA : IsFragment G A)
    (hmin : ∀ S, IsFragment G S → #A ≤ #S) (hA2 : 2 ≤ #A) (hB : IsFragment G B)
    (hBcard : #B = #A) (hAB_disj : Disjoint A B) {u₀ : V} (hu₀ : u₀ ∈ G.vertexBoundary A)
    (hu₀B : u₀ ∈ B) : B ⊆ G.vertexBoundary A :=
  hAB_disj.symm.left_le_of_le_sup_left <|
    disjoint_compl_right_iff.1 <|
      Finset.disjoint_iff_inter_eq_empty.2 <|
        inter_comm _ B ▸ compl_inter_atom_eq_empty h2 hA hmin hA2 hB hBcard hAB_disj hu₀ hu₀B

/-- In a connected finite vertex-transitive graph of degree at least three, no pair of vertices
separates any two vertices. -/
private lemma not_isSeparator_pair [Finite V] [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hdeg : ∀ v, 3 ≤ G.degree v)
    (h2 : G.IsVertexConnected 2) {u v x y : V} :
    ¬G.IsSeparator x y {u, v} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro hsep
  obtain ⟨A, hAmin⟩ := exists_minimalFor_of_wellFoundedLT (IsFragment G) Finset.card
    (exists_isFragment_of_isSeparator hsep)
  have hA : IsFragment G A := hAmin.prop
  have hmin : ∀ S, IsFragment G S → #A ≤ #S := fun S hS ↦ hAmin.le hS
  -- an atom has at least two vertices (degree ≥ 3)
  have hA2 : 2 ≤ #A := by
    by_contra hlt
    have hA1 : #A = 1 := by
      have := hA.1.card_pos
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA1
    have h1 := hdeg a
    rw [← card_neighborFinset_eq_degree, ← G.vertexBoundary_singleton a] at h1
    have h2' := hA.2.1
    omega
  set T_A := G.vertexBoundary A with hT_A
  obtain ⟨z₀, hz₀⟩ := hA.2.2
  have hTA_pos : 2 ≤ #T_A := h2.le_card_vertexBoundary hA.1 (mem_compl.1 hz₀)
  obtain ⟨u₀, hu₀⟩ : T_A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a₀, ha₀⟩ := hA.1
  -- translate A onto a boundary vertex to get a second atom B
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.1 hvt a₀ u₀
  let B : Finset V := A.image φ
  have hB : IsFragment G B := isFragment_image_iso φ hA
  have hBcard : #B = #A := card_image_of_injective A φ.injective
  have hu₀B : u₀ ∈ B := mem_image.2 ⟨a₀, ha₀, hφ⟩
  have hBA : B ≠ A := fun h ↦ (mem_vertexBoundary.1 hu₀).1 (h ▸ hu₀B)
  have hAB_disj : Disjoint A B := disjoint_of_isAtom h2 hA hmin hB hBcard hBA
  -- B = ∂A and A = ∂B
  have hB_sub_TA : B ⊆ T_A := atom_subset_vertexBoundary h2 hA hmin hA2 hB hBcard hAB_disj hu₀ hu₀B
  have hTA2 : #T_A ≤ 2 := hA.2.1
  have hTA_eq_B : T_A = B := (Finset.eq_of_subset_of_card_le hB_sub_TA (by omega)).symm
  obtain ⟨-, a₁, ha₁A, ha₁u₀⟩ := mem_vertexBoundary.1 hu₀
  have ha₁B : a₁ ∈ G.vertexBoundary B :=
    mem_vertexBoundary.2 ⟨Finset.disjoint_left.1 hAB_disj ha₁A, u₀, hu₀B, ha₁u₀.symm⟩
  have hA_sub_TB := atom_subset_vertexBoundary h2 hB (fun S hS ↦ hBcard ▸ hmin S hS)
    (hBcard ▸ hA2) hA hBcard.symm hAB_disj.symm ha₁B ha₁A
  have hTB_eq_A : G.vertexBoundary B = A :=
    (Finset.eq_of_subset_of_card_le hA_sub_TB (by have := hB.2.1; omega)).symm
  -- so A ∪ B is closed under adjacency, contradicting connectivity
  have hz₀AB : z₀ ∉ A ∪ B := hTA_eq_B ▸ mem_compl.1 hz₀
  obtain ⟨p⟩ := hG a₀ z₀
  obtain ⟨w, -, hw⟩ := p.exists_mem_vertexBoundary (mem_union_left _ ha₀) hz₀AB
  obtain ⟨hwAB, t, htAB, htw⟩ := mem_vertexBoundary.1 hw
  rcases mem_union.1 htAB with htA | htB
  · exact G.not_adj_of_notMem_union_vertexBoundary htA (by rwa [← hT_A, hTA_eq_B]) htw
  · exact G.not_adj_of_notMem_union_vertexBoundary htB (by rwa [hTB_eq_A, union_comm]) htw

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
  have hV3 : 3 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by omega : 3 ≤ Fintype.card V)
  have h2 : G.IsVertexConnected 2 := hvt.isVertexConnected_two hG hV3
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  · by_cases hs2 : s.encard < 2
    · exact isVertexReachable_def.1 (h2.isVertexReachable x y) hs2 hx hy
    · have hs_eq : s.encard = 2 :=
        le_antisymm (Order.le_of_lt_add_one hs) (not_lt.1 hs2)
      obtain ⟨u, v, -, rfl⟩ := Set.encard_eq_two.1 hs_eq
      by_contra hnr
      exact not_isSeparator_pair hvt hG hdeg h2 ⟨hx, hy, hnr⟩

end ThreeConnected

end SimpleGraph
