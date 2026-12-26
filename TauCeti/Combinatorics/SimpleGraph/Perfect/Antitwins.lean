/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

import TauCeti.Combinatorics.SimpleGraph.Perfect.IndepSet

/-!
# Olariu's antitwin lemma

Two distinct vertices are antitwins if every other vertex is adjacent to exactly one of them.
Olariu's lemma (1988) excludes such pairs in a minimal imperfect graph. This is the obstruction
used in the homogeneous pair lemma of Chvátal and Sbihi when two adjacent vertices are added
to the two parts of the pair, each complete to its own part and anticomplete to the other.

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
