/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.DistanceTransitive
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.Abel

/-!
# Cycles: the distance-regular graphs of degree two

The cycle graph `C_n = SimpleGraph.cycleGraph n` on `Fin n` is distance-regular for `n ≥ 1`, and
every connected `2`-regular graph on a finite vertex type is isomorphic to a cycle graph. The
distance between `u` and `v` in `C_n` is `min (|u - v|) (n - |u - v|)`; the rotations and
reflections of `Fin n` act transitively on the ordered pairs at each distance, so `C_n` is
distance-transitive.

For a connected `2`-regular graph `G` on a finite vertex type, Mathlib's
`SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp` gives a cycle of
some length `L ≥ 3`, hence a copy of `C_L` in `G`. Both graphs are `2`-regular, so the two
neighbours of a vertex of the copy are all of its neighbours in `G`; the image of the copy is
closed under adjacency, hence all of `V` by connectedness, and the copy is an isomorphism.

## Main results

* `SimpleGraph.cycleGraph_isDistanceTransitive`: `C_n` is distance-transitive for `n ≥ 1`.
* `SimpleGraph.cycleGraph_isDistanceRegular`: `C_n` is distance-regular for `n ≥ 1`.
* `SimpleGraph.exists_iso_cycleGraph`: a connected `2`-regular graph on a finite vertex type is
  isomorphic to a cycle graph.
* `SimpleGraph.exists_isCycle_length_eq_card_of_isRegularOfDegree_two`: a connected `2`-regular
  graph on a finite vertex type has a Hamiltonian cycle.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.3,
  p. 178.
-/

public section

open Finset

namespace SimpleGraph

variable {n : ℕ}

/-- Pairs at equal distance in `C_n` differ by the same element of `Fin n` or by opposite ones. -/
private theorem sub_eq_or_sub_eq_neg_of_dist_eq {x y x' y' : Fin n}
    (h : (cycleGraph n).dist x y = (cycleGraph n).dist x' y') :
    y' - x' = y - x ∨ y' - x' = -(y - x) := by
  have : NeZero n := NeZero.of_pos x.pos
  have key : ((y' - x' : Fin n) : ℕ) = (y - x : Fin n) ∨
      ((y' - x' : Fin n) : ℕ) + (y - x : Fin n) = n := by
    rw [cycleGraph_dist, cycleGraph_dist] at h
    unfold Nat.dist at h
    have := x.isLt
    have := y.isLt
    have := x'.isLt
    have := y'.isLt
    rcases le_or_gt x y with hxy | hxy <;> rcases le_or_gt x' y' with hxy' | hxy' <;>
      simp only [Fin.sub_val_of_le, Fin.coe_sub_iff_lt.2, hxy, hxy'] <;>
      simp only [Fin.le_def, Fin.lt_def] at * <;> omega
  rcases key with key | key
  · exact Or.inl (Fin.ext key)
  · refine Or.inr (eq_neg_of_add_eq_zero_left (Fin.ext ?_))
    rw [Fin.val_add, key, Nat.mod_self, Fin.val_zero]

/-- **Cycles are distance-transitive.** For `n ≥ 1`, the rotations and reflections of `Fin n`
carry every ordered pair of vertices of `C_n` to every ordered pair at the same distance. -/
theorem cycleGraph_isDistanceTransitive [NeZero n] : (cycleGraph n).IsDistanceTransitive := by
  refine isDistanceTransitive_def.2 ⟨connected_cycleGraph, fun x y x' y' h ↦ ?_⟩
  rcases sub_eq_or_sub_eq_neg_of_dist_eq h with hb | hb
  · refine ⟨TauCeti.cycleGraphAddRightIso (x' - x), ?_, ?_⟩ <;>
      rw [TauCeti.cycleGraphAddRightIso_apply]
    · abel
    · rw [eq_add_of_sub_eq hb]
      abel
  · refine ⟨TauCeti.cycleGraphSubLeftIso (x + x'), ?_, ?_⟩ <;>
      rw [TauCeti.cycleGraphSubLeftIso_apply]
    · abel
    · rw [eq_add_of_sub_eq hb]
      abel

/-- **Cycles are distance-regular.** The cycle graph `C_n` is distance-regular for `n ≥ 1`. -/
theorem cycleGraph_isDistanceRegular (hn : 0 < n) : (cycleGraph n).IsDistanceRegular :=
  have : NeZero n := ⟨hn.ne'⟩
  cycleGraph_isDistanceTransitive.isDistanceRegular

/-- **Connected `2`-regular graphs are cycles.** A connected `2`-regular graph on a finite vertex
type is isomorphic to a cycle graph. -/
theorem exists_iso_cycleGraph {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (h2 : G.IsRegularOfDegree 2) :
    ∃ n, Nonempty (G ≃g cycleGraph n) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v⟩ := hG.nonempty
  have hcyc : G.IsCycles := fun w _ ↦ by rw [ncard_neighborSet, h2 w]
  obtain ⟨p, hp, -⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) rfl
    (G.degree_pos_iff_exists_adj v |>.1 (by rw [h2 v]; omega))
  obtain ⟨k, hk⟩ : ∃ k, p.length = k + 3 := ⟨p.length - 3, by have := hp.three_le_length; omega⟩
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (G := G) (n := k + 3) (by omega)).2 ⟨v, p, hp, hk⟩
  -- both graphs are `2`-regular, so every neighbour of `f i` is the image of a neighbour of `i`
  have hnbr (i : Fin (k + 3)) (y : V) (hy : G.Adj (f i) y) :
      ∃ j, (cycleGraph (k + 3)).Adj i j ∧ f j = y := by
    have hsub : ((cycleGraph (k + 3)).neighborFinset i).map f.toEmbedding ⊆
        G.neighborFinset (f i) := fun z hz ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hz
      exact (mem_neighborFinset _ _ _).2 (f.toHom.map_adj ((mem_neighborFinset _ _ _).1 hj))
    have heq := eq_of_subset_of_card_le hsub (by
      rw [card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, h2,
        cycleGraph_degree_three_le])
    obtain ⟨j, hj, rfl⟩ := mem_map.1 (heq ▸ (mem_neighborFinset _ _ _).2 hy)
    exact ⟨j, (mem_neighborFinset _ _ _).1 hj, rfl⟩
  -- the image of the copy is closed under adjacency, hence all of `V`
  have hsurj : Function.Surjective f := by
    have hwalk {a b : V} (q : G.Walk a b) : a ∈ Set.range f → b ∈ Set.range f := by
      induction q with
      | nil => exact id
      | cons h q ih =>
        rintro ⟨i, rfl⟩
        obtain ⟨j, -, rfl⟩ := hnbr i _ h
        exact ih ⟨j, rfl⟩
    exact fun w ↦ hwalk (hG.preconnected (f 0) w).some ⟨0, rfl⟩
  refine ⟨k + 3, ⟨RelIso.symm
    { Equiv.ofBijective f ⟨f.injective, hsurj⟩ with
      map_rel_iff' := fun {i j} ↦ ⟨fun h ↦ ?_, fun h ↦ f.toHom.map_adj h⟩ }⟩⟩
  obtain ⟨j', hj', hjj⟩ := hnbr i _ h
  rwa [f.injective hjj] at hj'

/-- A connected `2`-regular graph on a finite vertex type has a cycle through all its vertices. -/
theorem exists_isCycle_length_eq_card_of_isRegularOfDegree_two {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hG : G.Connected) (h2 : G.IsRegularOfDegree 2) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = Fintype.card V := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_cycleGraph hG h2
  have hn : n = Fintype.card V := by
    rw [← Fintype.card_fin n]
    exact (Fintype.card_congr e.toEquiv).symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := by
    have h3 : 3 ≤ Fintype.card V := by
      obtain ⟨v⟩ := hG.nonempty
      have := h2 v
      have := G.degree_lt_card_verts v
      omega
    exact ⟨n - 3, by omega⟩
  refine ⟨e.symm (0 : Fin (m + 3)), (cycleGraph.cycle m).map e.symm.toHom,
    Walk.IsCycle.map (f := e.symm.toHom) e.symm.injective cycleGraph.isCycle_cycle, ?_⟩
  rw [Walk.length_map, cycleGraph.length_cycle, hn]

end SimpleGraph
