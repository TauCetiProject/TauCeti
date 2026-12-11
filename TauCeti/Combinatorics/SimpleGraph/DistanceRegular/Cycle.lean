/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Dist
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.DistanceTransitive
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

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

* `SimpleGraph.connected_cycleGraph`: `C_n` is connected for `n ≥ 1`.
* `SimpleGraph.cycleGraph_dist`: the distance in `C_n` is `min (|u - v|) (n - |u - v|)`.
* `SimpleGraph.cycleGraph_isDistanceTransitive`: `C_n` is distance-transitive for `n ≥ 1`.
* `SimpleGraph.cycleGraph_isDistanceRegular`: `C_n` is distance-regular for `n ≥ 1`.
* `SimpleGraph.exists_iso_cycleGraph`: a connected `2`-regular graph on a finite vertex type is
  isomorphic to a cycle graph.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.3,
  p. 178.
-/

public section

open Finset

namespace SimpleGraph

variable {n : ℕ}

/-- The cycle graph `C_n` is connected for `n ≥ 1`. -/
theorem connected_cycleGraph [NeZero n] : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact connected_cycleGraph_add_one

/-- Every walk in `C_n` from `u` to `v` has length at least `min (|u - v|) (n - |u - v|)`. -/
private theorem min_natDist_le_length {u v : Fin n} (p : (cycleGraph n).Walk u v) :
    min (Nat.dist u v) (n - Nat.dist u v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have hn : n ≠ 1 := by
      rintro rfl
      exact cycleGraph_one_adj h
    rw [TauCeti.cycleGraph_adj_iff_val hn] at h
    rw [Walk.length_cons]
    have := x.isLt
    have := z.isLt
    unfold Nat.dist at ih ⊢
    omega

/-- In `C_n`, the distance from `a` to `b ≥ a` is at most `b - a`. -/
private theorem cycleGraph_dist_le_sub {a b : Fin n} (h : a ≤ b) :
    (cycleGraph n).dist a b ≤ b - a := by
  have : NeZero n := NeZero.of_pos a.pos
  induction hk : (b : ℕ) - a generalizing b with
  | zero =>
    obtain rfl : a = b := Fin.ext (by rw [Fin.le_def] at h; omega)
    rw [dist_self]
  | succ k ih =>
    have hb := b.isLt
    rw [Fin.le_def] at h
    let b' : Fin n := ⟨b - 1, by omega⟩
    have hadj : (cycleGraph n).Adj b' b := by
      rw [TauCeti.cycleGraph_adj_iff_val (by omega)]
      simp only [b']
      omega
    have := ih (b := b') (by rw [Fin.le_def]; simp only [b']; omega) (by simp only [b']; omega)
    calc (cycleGraph n).dist a b ≤ (cycleGraph n).dist a b' + (cycleGraph n).dist b' b :=
          connected_cycleGraph.dist_triangle
      _ ≤ k + 1 := by rw [dist_eq_one_iff_adj.2 hadj]; omega

/-- In `C_n`, the distance from `u` to `v` is at most `min (|u - v|) (n - |u - v|)`. -/
private theorem cycleGraph_dist_le_min (u v : Fin n) :
    (cycleGraph n).dist u v ≤ min (Nat.dist u v) (n - Nat.dist u v) := by
  have : NeZero n := NeZero.of_pos u.pos
  wlog h : u ≤ v generalizing u v
  · rw [dist_comm, Nat.dist_comm]
    exact this v u (le_of_not_ge h)
  have hconn := connected_cycleGraph (n := n)
  have hv := v.isLt
  let L : Fin n := ⟨n - 1, by omega⟩
  -- the edge between `0` and `n - 1` closes the cycle
  have hL : (cycleGraph n).dist 0 L ≤ 1 := by
    rcases eq_or_ne n 1 with hn | hn
    · have h0L : (0 : Fin n) = L := Fin.ext (by simp [L, hn])
      rw [← h0L, dist_self]
      exact zero_le_one
    · refine (dist_eq_one_iff_adj.2 ?_).le
      rw [TauCeti.cycleGraph_adj_iff_val hn]
      refine Or.inr (Or.inr (Or.inl ⟨by simp, ?_⟩))
      simp only [L]
      omega
  have h1 := cycleGraph_dist_le_sub h
  have h2 : (cycleGraph n).dist 0 u ≤ u := by
    simpa using cycleGraph_dist_le_sub (Fin.le_def.2 (by simp) : (0 : Fin n) ≤ u)
  have h3 : (cycleGraph n).dist v L ≤ n - 1 - v :=
    cycleGraph_dist_le_sub (show v ≤ L by rw [Fin.le_def]; simp only [L]; omega)
  have h4 : (cycleGraph n).dist u v ≤
      (cycleGraph n).dist 0 u + (cycleGraph n).dist 0 L + (cycleGraph n).dist v L := by
    have := hconn.dist_triangle (u := u) (v := 0) (w := v)
    have := hconn.dist_triangle (u := 0) (v := L) (w := v)
    have : (cycleGraph n).dist u 0 = (cycleGraph n).dist 0 u := dist_comm
    have : (cycleGraph n).dist L v = (cycleGraph n).dist v L := dist_comm
    omega
  rw [Fin.le_def] at h
  unfold Nat.dist
  omega

/-- **Distances in a cycle.** In the cycle graph `C_n`, the distance between `u` and `v` is the
shorter way around, `min (|u - v|) (n - |u - v|)`. -/
theorem cycleGraph_dist (u v : Fin n) :
    (cycleGraph n).dist u v = min (Nat.dist u v) (n - Nat.dist u v) := by
  have : NeZero n := NeZero.of_pos u.pos
  obtain ⟨p, hp⟩ := connected_cycleGraph.exists_walk_length_eq_dist u v
  exact (cycleGraph_dist_le_min u v).antisymm (hp ▸ min_natDist_le_length p)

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

end SimpleGraph
