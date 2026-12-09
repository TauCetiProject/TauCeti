/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
import TauCeti.Combinatorics.SimpleGraph.Bipartite
import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy
import TauCeti.Combinatorics.SimpleGraph.Connectivity.NonadjacentNeighbors

/-!
# Brooks' theorem

A connected finite graph can be coloured with its maximum degree many colours, with the
exceptions of complete graphs and odd cycles. The proof uses Lovász's greedy argument, in
which two nonadjacent neighbours of a vertex are given the same colour so that the final
vertex can be coloured as well.

## References

* L. Lovász, *Three short proofs in graph theory*, J. Combin. Theory Ser. B 19 (1975), 269–271.
* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, Theorem 8.4.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- An odd cycle is a graph isomorphic to a cycle of odd length at least three. -/
def IsOddCycle (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (cycleGraph n ≃g G)

section Greedy

/-- Suppose the vertices of a locally finite graph outside `S` are independent, the graph induced on
`S` is preconnected, and the vertices of `S` have degree at most `k` in the full graph. If one
vertex of `S` has degree strictly less than `k`, the full graph is `k`-colourable. -/
theorem colorable_of_preconnected_induce_of_degree_lt [G.LocallyFinite] {S : Set V} {k : ℕ}
    (hG : (G.induce S).Preconnected) (hI : G.IsIndepSet Sᶜ)
    (hdeg : ∀ w ∈ S, G.degree w ≤ k) {v : S} (hv : G.degree v < k) : G.Colorable k := by
  classical
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply colorable_succ_of_forall_exists_card_le
  intro s hs
  suffices ∃ w ∈ s, #((G.neighborFinset w).filter (· ∈ s)) < j + 1 by
    obtain ⟨w, hw, hlt⟩ := this
    have heq : (G.neighborFinset w).filter (· ∈ s) = s.filter (G.Adj w) := by
      ext x
      simp [and_comm]
    exact ⟨w, hw, Nat.lt_succ_iff.mp (heq ▸ hlt)⟩
  by_cases hvs : (v : V) ∈ s
  · exact ⟨v, hvs, (card_filter_le _ _).trans_lt
      (by simpa only [card_neighborFinset_eq_degree] using hv)⟩
  by_cases hinter : ∃ w ∈ s, w ∈ S
  · obtain ⟨w, hws, hwS⟩ := hinter
    obtain ⟨d, -, hd₁, hd₂⟩ :=
      (hG ⟨w, hwS⟩ v).some.exists_boundary_dart (Subtype.val ⁻¹' (s : Set V)) hws hvs
    have hd : G.Adj (d.fst : V) (d.snd : V) := d.adj
    have hlt := card_lt_card ((ssubset_iff_of_subset
      (filter_subset (· ∈ s) (G.neighborFinset d.fst))).2
      ⟨d.snd, by simp [hd], fun hx ↦ hd₂ (mem_filter.mp hx).2⟩)
    rw [card_neighborFinset_eq_degree] at hlt
    exact ⟨d.fst, hd₁, hlt.trans_le (hdeg d.fst d.fst.property)⟩
  · obtain ⟨w, hw⟩ := hs
    have hmem : ∀ x ∈ s, x ∈ Sᶜ := fun x hx hxS ↦ hinter ⟨x, hx, hxS⟩
    have hempty : (G.neighborFinset w).filter (· ∈ s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hwx := (G.mem_neighborFinset _ _).mp (mem_filter.mp hx).1
      exact hI (hmem w hw) (hmem x (mem_filter.mp hx).2) hwx.ne hwx
    exact ⟨w, hw, by simp [hempty]⟩

/-- Identifying two nonadjacent vertices keeps the endpoints of every edge distinct. -/
private theorem update_id_ne_of_adj [DecidableEq V] {a b u w : V}
    (hn : ¬G.Adj a b) (h : G.Adj u w) :
    Function.update id b a u ≠ Function.update id b a w := by
  by_cases hu : u = b <;> by_cases hw : w = b
  · exact (h.ne (hu.trans hw.symm)).elim
  · simpa [hu, Function.update_of_ne hw] using fun he : a = w ↦ hn (he ▸ (hu ▸ h).symm)
  · simpa [hw, Function.update_of_ne hu] using fun he : u = a ↦ hn (he ▸ (hw ▸ h))
  · simpa [Function.update_of_ne hu, Function.update_of_ne hw] using h.ne

variable [Fintype V] [DecidableRel G.Adj]

/-- After identifying `b` with `a`, every neighbour of a vertex other than `a` is the image
of an original neighbour. -/
private theorem neighborFinset_map_update_subset [DecidableEq V] {a b w : V}
    (ha : w ≠ a)
    [DecidableRel (G.map (Function.update id b a)).Adj] :
    (G.map (Function.update id b a)).neighborFinset w ⊆
      (G.neighborFinset w).image (Function.update id b a) := by
  intro x hx
  obtain ⟨-, u, z, huz, hu, hz⟩ := (map_adj' _ G _ _).mp ((mem_neighborFinset _ _ _).mp hx)
  have hub : u ≠ b := by
    rintro rfl
    exact ha (by simpa using hu.symm)
  rw [Function.update_of_ne hub] at hu
  subst w
  exact mem_image.mpr ⟨z, by simpa using huz, hz⟩

/-- If two nonadjacent neighbours `a` and `b` of a vertex can be deleted while preserving
preconnectedness, the graph is colourable with its maximum degree many colours. -/
theorem colorable_maxDegree_of_preconnected_induce_compl_pair {a b v : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (hG : (G.induce ({a, b}ᶜ : Set V)).Preconnected) : G.Colorable G.maxDegree := by
  classical
  let f : V → V := Function.update id b a
  let H := G.map f
  have hfb : f b = a := by simp [f]
  have hf {w : V} (hw : w ≠ b) : f w = w := by simp [f, hw]
  let φ : G →g H := Hom.map f G (fun h ↦ update_id_ne_of_adj hn h)
  let S : Set V := {a, b}ᶜ
  have hS (u : S) : (u : V) ≠ a ∧ (u : V) ≠ b := by
    simpa only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      using u.property
  have hconn : (H.induce S).Preconnected := hG.mono fun u w h ↦ by
    have hadj : G.Adj (u : V) (w : V) := h
    have h' : H.Adj (f u) (f w) := map_adj_apply' hadj (update_id_ne_of_adj hn hadj)
    rw [hf (hS u).2, hf (hS w).2] at h'
    exact h'
  have hI : H.IsIndepSet Sᶜ := by
    intro u hu w hw huw hadj
    have hnotb (t : V) : f t ≠ b := by
      by_cases ht : t = b
      · simpa [ht, hfb] using hab
      · simpa [hf ht] using ht
    obtain ⟨-, x, y, -, rfl, rfl⟩ := (map_adj' f G _ _).mp hadj
    have hm {x : V} (hx : f x ∈ Sᶜ) : f x = a := by
      have h' : f x = a ∨ f x = b := by simpa [S] using hx
      exact h'.resolve_right (hnotb x)
    exact huw ((hm hu).trans (hm hw).symm)
  have hdeg (w : S) := neighborFinset_map_update_subset (G := G) (b := b) (hS w).1
  let v' : S := ⟨v, by simp [S, ha.ne, hb.ne]⟩
  -- The two neighbours have the same image, so omitting `b` loses no image of a neighbour.
  have hlt : H.degree v < G.maxDegree := by
    have hsub : H.neighborFinset v ⊆ ((G.neighborFinset v).erase b).image f := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp (hdeg v' hx)
      by_cases hzb : z = b
      · subst z
        exact mem_image.mpr ⟨a, by simp [hab, ha], (hf hab).trans hfb.symm⟩
      · exact mem_image_of_mem _ (mem_erase.mpr ⟨hzb, hz⟩)
    rw [← card_neighborFinset_eq_degree]
    calc
      _ ≤ #(((G.neighborFinset v).erase b).image f) := card_le_card hsub
      _ ≤ #((G.neighborFinset v).erase b) := card_image_le
      _ < #(G.neighborFinset v) := card_lt_card (erase_ssubset (by simpa using hb))
      _ ≤ G.maxDegree := by simpa only [card_neighborFinset_eq_degree] using G.degree_le_maxDegree v
  refine (colorable_of_preconnected_induce_of_degree_lt hconn hI (fun w hw ↦ ?_) (v := v') hlt)
    |>.of_hom φ
  rw [← card_neighborFinset_eq_degree]
  exact ((card_le_card (hdeg ⟨w, hw⟩)).trans card_image_le).trans (G.degree_le_maxDegree w)

/-- Every proper induced subgraph of a finite preconnected graph is colourable with the
maximum degree of the ambient graph many colours. -/
theorem Preconnected.colorable_induce_maxDegree_of_ne_univ (hG : G.Preconnected) {S : Set V}
    (hS : S ≠ Set.univ) : (G.induce S).Colorable G.maxDegree := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, z ∉ S := (Set.ne_univ_iff_exists_notMem S).mp hS
  cases isEmpty_or_nonempty S with
  | inl h => exact Colorable.of_isEmpty _
  | inr h =>
    have hpos : 0 < G.maxDegree := by
      obtain ⟨u⟩ := h
      have : Nontrivial V := ⟨u, z, fun he ↦ hz (he ▸ u.property)⟩
      exact (hG.degree_pos_of_nontrivial z).trans_le (G.degree_le_maxDegree z)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk]
    apply colorable_succ_of_forall_exists_card_le
    intro s hs
    let t := s.map (Function.Embedding.subtype (· ∈ S))
    obtain ⟨u, hu⟩ := hs
    have huz : z ∉ t := by
      rintro ht
      obtain ⟨w, -, rfl⟩ := mem_map.mp ht
      exact hz w.property
    have hut : (u : V) ∈ t := mem_map_of_mem _ hu
    obtain ⟨d, -, hd, hd'⟩ := (hG u z).some.exists_boundary_dart (t : Set V) hut huz
    obtain ⟨v, hvs, hv⟩ := mem_map.mp hd
    have hlt : #(({w ∈ s | (G.induce S).Adj v w}).map
        (Function.Embedding.subtype (· ∈ S))) < #(G.neighborFinset d.fst) := by
      apply card_lt_card
      refine (ssubset_iff_of_subset ?_).2 ⟨d.snd, by simp [d.adj], ?_⟩
      · intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
        exact (G.mem_neighborFinset _ _).2 (hv ▸ (mem_filter.mp hw).2)
      · exact fun hj ↦ hd' (map_subset_map.mpr (filter_subset _ _) hj)
    rw [card_map, card_neighborFinset_eq_degree] at hlt
    refine ⟨v, hvs, Nat.lt_succ_iff.mp (hlt.trans_le ?_)⟩
    simpa [hk] using G.degree_le_maxDegree d.fst

/-- A cut vertex permits the colourings of the induced graphs on its deletion components,
each augmented by the cut vertex, to be combined. -/
private theorem colorable_maxDegree_of_cut (hG : G.Preconnected) {v : V}
    (hcut : ¬ (G.induce ({v}ᶜ : Set V)).Preconnected) : G.Colorable G.maxDegree := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  have hproper (C : G.ComponentCompl {v}) : insert v (C : Set V) ≠ Set.univ := by
    intro hall
    apply hcut
    intro x y
    have hCx : (x : V) ∈ C := ((hall ▸ Set.mem_univ (x : V) :
      (x : V) ∈ insert v (C : Set V))).resolve_left x.property
    have hCy : (y : V) ∈ C := ((hall ▸ Set.mem_univ (y : V) :
      (y : V) ∈ insert v (C : Set V))).resolve_left y.property
    exact ConnectedComponent.exact (hCx.choose_spec.trans hCy.choose_spec.symm)
  have hc (C : G.ComponentCompl {v}) :=
    hG.colorable_induce_maxDegree_of_ne_univ (hproper C)
  obtain ⟨x, -, -⟩ : ∃ x y : ({v}ᶜ : Set V), ¬ H.Reachable x y := by
    simpa [H, Preconnected, not_forall] using hcut
  let c₀ := (hc (H.connectedComponentMk x)).some ⟨v, Set.mem_insert v _⟩
  let c (C : G.ComponentCompl {v}) :=
    (G.induce (insert v (C : Set V))).recolorOfEquiv
      (Equiv.swap ((hc C).some ⟨v, Set.mem_insert v _⟩) c₀) (hc C).some
  have hcv (C : G.ComponentCompl {v}) : c C ⟨v, Set.mem_insert v _⟩ = c₀ := by
    simp [c]
  let f (w : V) := if hw : w ≠ v then
    c (G.componentComplMk hw) ⟨w, Set.mem_insert_of_mem _ (G.componentComplMk_mem hw)⟩ else c₀
  have hf {C : G.ComponentCompl {v}} {w : V} (hw : w ∈ C) :
      f w = c C ⟨w, Set.mem_insert_of_mem _ hw⟩ := by
    obtain ⟨h, rfl⟩ := hw
    simp only [f, dite_eq_left (Set.notMem_singleton_iff.mp h)]
  refine ⟨Coloring.mk f ?_⟩
  intro a b hab
  have hedge {w : V} (h : G.Adj v w) : f v ≠ f w := by
    let C := G.componentComplMk (K := {v}) h.ne'
    let w' : ↥(insert v (C : Set V)) := ⟨w, Set.mem_insert_of_mem _ (G.componentComplMk_mem h.ne')⟩
    have h' : (G.induce (insert v (C : Set V))).Adj ⟨v, Set.mem_insert v _⟩ w' := h
    simpa only [f, dite_eq_right (by simp : ¬v ≠ v), dite_eq_left h.ne', hcv] using (c C).valid h'
  rcases eq_or_ne a v with rfl | ha
  · exact hedge hab
  rcases eq_or_ne b v with rfl | hb
  · exact (hedge hab.symm).symm
  · let C := G.componentComplMk (K := {v}) ha
    have haC : a ∈ C := G.componentComplMk_mem ha
    have hbC : b ∈ C := C.mem_of_adj a b haC hb hab
    let a' : ↥(insert v (C : Set V)) := ⟨a, Set.mem_insert_of_mem _ haC⟩
    let b' : ↥(insert v (C : Set V)) := ⟨b, Set.mem_insert_of_mem _ hbC⟩
    have h' : (G.induce (insert v (C : Set V))).Adj a' b' := hab
    rw [hf haC, hf hbC]
    exact (c C).valid h'

end Greedy

section SmallDegree

/-- A preconnected graph of degree at most two that is not bipartite is an odd cycle. -/
private theorem isOddCycle_of_not_isBipartite [G.LocallyFinite]
    (hG : G.Preconnected) (hdeg : ∀ v, G.degree v ≤ 2) (h : ¬ G.IsBipartite) : G.IsOddCycle := by
  classical
  obtain ⟨n, hn, hn₂, ⟨f⟩⟩ := exists_odd_cycleGraph_isContained_of_not_isBipartite h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hnbr (i : Fin (m + 3)) :
      f '' (cycleGraph (m + 3)).neighborSet i = G.neighborSet (f i) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (G.neighborSet (f i)).toFinite
    · rintro _ ⟨j, hj, rfl⟩
      exact f.toHom.map_adj hj
    · have hf : Function.Injective f := fun _ _ h ↦ f.injective h
      rw [Set.ncard_image_of_injective _ hf, ncard_neighborSet, ncard_neighborSet,
        cycleGraph_degree_three_le]
      exact hdeg _
  have hsurj : Function.Surjective f := by
    intro w
    by_contra hw
    let i : Fin (m + 3) := 0
    obtain ⟨d, -, ⟨j, hj⟩, hd⟩ :=
      (hG (f i) w).some.exists_boundary_dart (Set.range f) (Set.mem_range_self i) hw
    have hd' : d.snd ∈ G.neighborSet (f j) := hj.symm ▸ d.adj
    rw [← hnbr] at hd'
    obtain ⟨u, -, hu⟩ := hd'
    exact hd ⟨u, hu⟩
  refine ⟨_, hn₂, hn, ⟨⟨Equiv.ofBijective f ⟨f.injective, hsurj⟩, ?_⟩⟩⟩
  intro i j
  refine ⟨fun h' ↦ ?_, f.toHom.map_adj⟩
  have hmem : f j ∈ G.neighborSet (f i) := h'
  rw [← hnbr] at hmem
  obtain ⟨u, hu, huj⟩ := hmem
  exact f.injective huj ▸ hu

end SmallDegree

/-- A graph is an odd cycle exactly when it is isomorphic to a cycle of odd length at least
three. -/
theorem isOddCycle_iff : G.IsOddCycle ↔
    ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (cycleGraph n ≃g G) := (Iff.rfl)

/-- **Brooks' theorem.** A finite preconnected graph that is neither complete nor an odd cycle
is colourable with its maximum degree many colours. -/
theorem Preconnected.colorable_maxDegree [Fintype V] [DecidableRel G.Adj]
    (hG : G.Preconnected) (hnt : G ≠ ⊤) (hodd : ¬ G.IsOddCycle) : G.Colorable G.maxDegree := by
  classical
  obtain ⟨v, a, b, hva, hvb, -, hab⟩ := hG.exists_adj_adj_not_adj_ne hnt
  have h₂ : 2 ≤ G.maxDegree := by
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
      simp [insert_subset_iff, hva, hvb]
    have hle := card_le_card hsub
    rw [card_pair hab, card_neighborFinset_eq_degree] at hle
    exact hle.trans (G.degree_le_maxDegree v)
  by_cases hdeg : G.maxDegree ≤ 2
  · have hbip : G.IsBipartite := by
      by_contra h
      exact hodd (isOddCycle_of_not_isBipartite hG (fun w ↦ (G.degree_le_maxDegree w).trans hdeg) h)
    exact (chromaticNumber_le_iff_colorable.mp
      (chromaticNumber_le_two_iff_isBipartite.mpr hbip)).mono h₂
  by_cases hlt : ∃ x, G.degree x < G.maxDegree
  · obtain ⟨x, hx⟩ := hlt
    exact colorable_of_preconnected_induce_of_degree_lt
      (G.induceUnivIso.preconnected_iff.mpr hG) (by simp) (fun w _ ↦ G.degree_le_maxDegree w)
      (v := ⟨x, Set.mem_univ x⟩) hx
  by_cases hdel : ∀ x : V, (G.induce ({x}ᶜ : Set V)).Preconnected
  · have hmin (x : V) : 3 ≤ G.degree x := by
      have h := not_lt.mp (fun h ↦ hlt ⟨x, h⟩)
      omega
    have hvc : G.IsVertexConnected 2 := by
      apply isVertexConnected_iff.mpr
      have : Nonempty V := ⟨v⟩
      have hcard := G.maxDegree_lt_card_verts
      refine ⟨?_, ?_⟩
      · rw [ENat.card_eq_coe_fintype_card]
        exact_mod_cast (by omega : 3 ≤ Fintype.card V)
      · intro S hS
        rcases Set.encard_le_one_iff_eq.mp (Order.le_of_lt_succ hS) with rfl | ⟨x, rfl⟩
        · rw [Set.compl_empty]
          exact (G.induceUnivIso.preconnected_iff).mpr hG
        · exact hdel x
    obtain ⟨x, y, z, hxy, hxz, hyz, hnyz, hc⟩ :=
      hvc.exists_adj_adj_not_adj_preconnected_induce_compl_pair hnt
        (fun w ↦ by simpa only [ncard_neighborSet] using hmin w)
    exact colorable_maxDegree_of_preconnected_induce_compl_pair hxy hxz hyz hnyz hc
  · push Not at hdel
    obtain ⟨x, hx⟩ := hdel
    exact colorable_maxDegree_of_cut hG hx

end SimpleGraph
