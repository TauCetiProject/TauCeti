/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Perfect.IndepSet

/-!
# Olariu's antitwin lemma

Two distinct vertices are antitwins if every other vertex is adjacent to exactly one of them.
Olariu's lemma (1988) excludes such pairs in a minimal imperfect graph. This is the obstruction
used in the homogeneous pair lemma of Chvátal and Sbihi when two adjacent vertices are added
to the two parts of the pair, each complete to its own part and anticomplete to the other.
We deduce that a graph with antitwins is perfect if deleting either one leaves a
perfect graph, and apply this when adding an edge to an induced subgraph.

For putative antitwins `u`, `v`, we find a clique among the neighbours of `v` and, by passing to
the complement, an independent set among the neighbours of `u`. Two edges between these sets
with no cross edges give an induced five-cycle through `u` avoiding `v`.
-/

namespace SimpleGraph.IsMinimalImperfect

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- The clique on the side of `v` in Olariu's argument. Every neighbour of `u` other than
`v` misses a vertex of this clique. -/
private theorem exists_clique_for_antitwins (hG : G.IsMinimalImperfect) (huv : u ≠ v)
    (hdisj : ∀ w, G.Adj w u → ¬G.Adj w v) :
    ∃ C : Set V, C.Nonempty ∧ G.IsClique C ∧
      (∀ x ∈ C, Gᶜ.Adj x u ∧ G.Adj x v) ∧
      ∀ z, z ≠ v → G.Adj z u → ∃ x ∈ C, ¬G.Adj z x := by
  classical
  have := hG.finite
  -- In G - v, the colour class of u meets every maximum clique.
  have hp := (isMinimalImperfect_iff_forall_compl_singleton.mp hG).2 v
  obtain ⟨S, -, huS, hS, hmeet⟩ :=
    hp.colorable_cliqueNum.exists_isIndepSet_subset_forall_isNClique_cliqueNum_not_disjoint
      (v := u) huv
  rw [hG.cliqueNum_induce_compl_eq (Set.pairwise_singleton v _) (Set.singleton_nonempty v)]
    at hmeet
  -- A maximum clique of G avoiding that class must therefore contain v.
  obtain ⟨K, hK, hd⟩ := hG.exists_isNClique_cliqueNum_disjoint hS ⟨u, huS⟩
  have hvK : v ∈ K := by
    by_contra hv
    exact hmeet K (Set.subset_compl_singleton_iff.mpr hv) hK hd
  have hnt : K.Nontrivial :=
    Finset.one_lt_card_iff_nontrivial.mp (hK.card_eq.symm ▸ hG.two_le_cliqueNum)
  refine ⟨↑(K.erase v), Finset.coe_nonempty.mpr hnt.erase_nonempty,
    (hK.erase_of_mem hvK).isClique, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxv, hxK⟩ := Finset.mem_erase.mp hx
    have ha := hK.isClique hxK hvK hxv
    exact ⟨(G.compl_adj _ _).mpr ⟨hd.ne_of_mem hxK huS, fun h ↦ hdisj x h ha⟩, ha⟩
  · -- Replacing v by a neighbour of u would give a maximum clique still avoiding S.
    intro z hzv hzu
    by_contra! ha
    have hnew := hK.insert_erase (a := z) (b := v)
      (fun x hx ↦ ha x (by simpa using hx)) hvK
    refine hmeet _ ?_ hnew ?_
    · simp [Set.subset_compl_singleton_iff, hzv.symm]
    · rw [Finset.coe_insert, Set.disjoint_insert_left]
      exact ⟨fun hzS ↦ hS hzS huS hzu.ne hzu, hd.mono_left (Finset.erase_subset _ _)⟩

/-- **Olariu's antitwin lemma**. In a minimal imperfect graph no two distinct vertices are
antitwins, regardless of whether they are adjacent to one another. -/
public theorem not_antitwins (hG : G.IsMinimalImperfect) (huv : u ≠ v) :
    ¬∀ w, w ≠ u → w ≠ v → (G.Adj w u ↔ ¬G.Adj w v) := by
  intro ht
  have := hG.finite
  -- Antitwins have no common neighbour in either graph.
  obtain ⟨C, hCne, hC, hCv, hmiss⟩ := hG.exists_clique_for_antitwins huv
    (fun w hwu hwv ↦ (ht w hwu.ne hwv.ne).mp hwu hwv)
  obtain ⟨T, -, hT, hTu, hhit⟩ := hG.compl.exists_clique_for_antitwins huv (by
    intro w hwu hwv
    have hw := ht w hwu.ne hwv.ne
    rw [compl_adj] at hwu hwv
    exact hwu.2 (hw.mpr hwv.2))
  simp only [compl_compl, compl_adj] at hTu
  -- Choose x with inclusion-minimal neighbourhood in T, then a neighbour z in T.
  obtain ⟨x, hx, hmin⟩ := C.toFinite.exists_minimalFor (fun a ↦ T ∩ G.neighborSet a) C hCne
  obtain ⟨hxu, hxv⟩ := hCv x hx
  obtain ⟨z, hz, hxz⟩ := hhit x hxv.ne hxu
  obtain ⟨hzu, hzv⟩ := hTu z hz
  have hzx : G.Adj z x := by
    by_contra hn
    exact hxz ((G.compl_adj _ _).mpr ⟨G.ne_of_adj_of_not_adj hxv hzv.2, fun h ↦ hn h.symm⟩)
  -- The neighbourhood in T of a vertex y missing z cannot be contained in that of x.
  obtain ⟨y, hy, hzy⟩ := hmiss z hzv.1 hzu
  obtain ⟨hyu, hyv⟩ := hCv y hy
  have hxy := hC hx hy (G.ne_of_adj_of_not_adj hzx.symm (fun h ↦ hzy h.symm))
  have hnsub : ¬T ∩ G.neighborSet y ⊆ T ∩ G.neighborSet x :=
    fun h ↦ hzy ((G.mem_neighborSet _ _).mp (hmin hy h ⟨hz, hzx.symm⟩).2).symm
  obtain ⟨w, ⟨hw, hyw⟩, hnw⟩ := Set.not_subset.mp hnsub
  rw [mem_neighborSet] at hyw
  have hxw : ¬G.Adj x w := fun h ↦ hnw ⟨hw, h⟩
  have hzw := hT hz hw (G.ne_of_adj_of_not_adj hzx (fun h ↦ hxw h.symm))
  obtain ⟨hwu, hwv⟩ := hTu w hw
  -- The induced path z x y w closes through u to an odd hole in G - v.
  have hp := hzx.isInducedPath_toWalk.concat hxy
    (by simp [hxy.ne', G.ne_of_adj_of_not_adj hyv hzv.2]) (by simp; grind only)
  have hq := hp.concat hyw
    (by simp [hzw.ne', hyw.ne', (G.ne_of_adj_of_not_adj hxv hwv.2).symm])
    (by simp; grind only [compl_adj])
  have hc := hq.isHole_concat_concat (by simp)
    (by simp [hzu.ne', hxu.ne', hyu.ne', hwu.ne']) hzu hwu
    (by simp [Walk.mem_interior]; grind only [compl_adj])
  have hB := ((isMinimalImperfect_iff_forall_compl_singleton.mp hG).2 v).isBerge
  have he := hB.even_length_of_isHole ((Walk.isHole_induce_iff (s := {v}ᶜ) (by
    simp [hzv.1, hxv.ne, hyv.ne, hwv.1, huv])).mpr hc)
  simp only [Walk.length_induce, Walk.length_concat, Adj.length_toWalk] at he
  exact absurd he (by decide)

end SimpleGraph.IsMinimalImperfect

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- A graph with two antitwins is perfect if deleting either one leaves a perfect graph. -/
public theorem isPerfect_of_antitwins (huv : u ≠ v)
    (ht : ∀ w, w ≠ u → w ≠ v → (G.Adj w u ↔ ¬G.Adj w v))
    (hu : (G.induce {u}ᶜ).IsPerfect) (hv : (G.induce {v}ᶜ).IsPerfect) : G.IsPerfect := by
  by_contra h
  obtain ⟨s, hs⟩ := exists_finset_isMinimalImperfect_induce h
  have mem {x : V} (hx : (G.induce {x}ᶜ).IsPerfect) : x ∈ (s : Set V) :=
    by_contra fun hxs ↦ hs.not_isPerfect (hx.induce_of_subset
      (Set.subset_compl_singleton_iff.mpr hxs))
  refine hs.not_antitwins (u := ⟨u, mem hu⟩) (v := ⟨v, mem hv⟩)
    (Subtype.coe_ne_coe.mp huv) fun w hwu hwv ↦ ?_
  rw [induce_adj, induce_adj]
  exact ht w (Subtype.coe_ne_coe.mpr hwu) (Subtype.coe_ne_coe.mpr hwv)

/-- If two vertices of a minimal imperfect graph are antitwins on a set containing
them, joining them by an edge gives a perfect graph on that set. This is the
two-vertex extension used by Chvátal and Sbihi in the homogeneous pair lemma. -/
public theorem IsMinimalImperfect.isPerfect_induce_sup_edge_of_antitwins
    (hG : G.IsMinimalImperfect) {s : Set V} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    (ht : ∀ w ∈ s, w ≠ u → w ≠ v → (G.Adj w u ↔ ¬G.Adj w v)) :
    ((G ⊔ edge u v).induce s).IsPerfect := by
  -- Deleting either endpoint removes the added edge and omits that vertex of G.
  have del (x : s) (hx : x.val = u ∨ x.val = v) :
      (((G ⊔ edge u v).induce s).induce {x}ᶜ).IsPerfect := by
    refine ((Embedding.induce _).isoInduceImage _).isPerfect_iff.mpr ?_
    rw [Embedding.coe_induce]
    let t := Subtype.val '' ({x}ᶜ : Set s)
    have hxt : x.val ∉ t := by
      rintro ⟨y, hy, he⟩
      exact hy (Subtype.ext he)
    have heq : (G ⊔ edge u v).induce t = G.induce t := by
      ext a b
      have ha := ne_of_mem_of_not_mem a.property hxt
      have hb := ne_of_mem_of_not_mem b.property hxt
      rw [induce_adj, induce_adj, sup_adj, edge_adj]
      grind
    rw [heq]
    exact hG.isPerfect_induce ((Set.ne_univ_iff_exists_notMem t).mpr ⟨_, hxt⟩)
  refine isPerfect_of_antitwins (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
    (Subtype.coe_ne_coe.mp huv) ?_ (del _ (.inl rfl)) (del _ (.inr rfl))
  intro w hwu hwv
  have h₁ : w.val ≠ u := Subtype.coe_ne_coe.mpr hwu
  have h₂ : w.val ≠ v := Subtype.coe_ne_coe.mpr hwv
  simpa [induce_adj, sup_adj, edge_adj, h₁, h₂] using ht w w.property h₁ h₂

end SimpleGraph
