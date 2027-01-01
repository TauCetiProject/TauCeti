/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Combinatorics.SimpleGraph.Girth
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# The bipartite Moore bound

The bipartite Moore number `2 ∑_(i < m) (k - 1)^i` is the number of vertices within distance
`m - 1` of an edge in the `k`-regular tree. A nonempty graph with all degrees at least `k ≥ 1`
and extended girth at least `2t` has at least that many vertices for `m = t`
[Biggs, *Algebraic Graph Theory*, 2nd ed., Proposition 23.1 (2), p. 180, which states it for
`k`-regular graphs of girth `2t`].

The proof fixes an edge `xy` and, for `i < t`, the set of vertices at distance `i` from `x` and
`i + 1` from `y`, and the symmetric set. These `2t` sets are disjoint, and for `i + 1 < t` each
vertex of the `i`-th set has at least `k - 1` neighbours in the `(i + 1)`-th set, each of which
has only one neighbour in the `i`-th set.

## Main definitions

* `TauCeti.bipartiteMooreBound k m`: the bipartite Moore number `2 ∑_(i < m) (k - 1)^i`.

## Main results

* `SimpleGraph.bipartiteMooreBound_le_card`: the bipartite Moore bound.
* `SimpleGraph.dist_lt_and_dist_eq_add_one_or_of_card_le_bipartiteMooreBound`: if the bound is
  attained, then for every edge each vertex is at distance less than `t` from one end and one step
  further from the other.
* `SimpleGraph.isRegularOfDegree_of_card_le_bipartiteMooreBound`: if the bound is attained
  and `k ≥ 1`, then the graph is `k`-regular.
-/

public section

open Finset

namespace TauCeti

/-- The bipartite Moore number `2 ∑_(i < m) (k - 1)^i`, with natural-number subtraction. -/
def bipartiteMooreBound (k m : ℕ) : ℕ := 2 * ∑ i ∈ range m, (k - 1) ^ i

/-- The defining sum of the bipartite Moore number. -/
theorem bipartiteMooreBound_def (k m : ℕ) :
    bipartiteMooreBound k m = 2 * ∑ i ∈ range m, (k - 1) ^ i := (rfl)

/-- The bipartite Moore number `bipartiteMooreBound k 0` is `0`. -/
@[simp]
theorem bipartiteMooreBound_zero (k : ℕ) : bipartiteMooreBound k 0 = 0 := by
  simp [bipartiteMooreBound_def]

/-- The recursion `bipartiteMooreBound k (m + 1) = bipartiteMooreBound k m + 2 (k - 1)^m`. -/
theorem bipartiteMooreBound_succ (k m : ℕ) :
    bipartiteMooreBound k (m + 1) = bipartiteMooreBound k m + 2 * (k - 1) ^ m := by
  simp [bipartiteMooreBound_def, sum_range_succ, mul_add]

/-- The bipartite Moore number `bipartiteMooreBound k 1` is `2`, the two ends of an edge. -/
@[simp]
theorem bipartiteMooreBound_one (k : ℕ) : bipartiteMooreBound k 1 = 2 := by
  simp [bipartiteMooreBound_succ]

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- Below half the girth, a neighbour `w` of a vertex `v` at distance `i` from `x` and `i + 1`
from the neighbour `y` of `x` is one step further from both, or is `y`, or is one step closer to
`x`. -/
private lemma adj_layer_cases {v w : V} {i : ℕ} (hxy : G.Adj x y) (hv : G.dist x v = i)
    (hyv : G.dist y v = i + 1) (hvw : G.Adj v w) (hg : (2 * i + 4 : ℕ∞) ≤ G.egirth) :
    (G.dist x w = i + 1 ∧ G.dist y w = i + 2) ∨ w = y ∨ G.dist x w + 1 = i := by
  have hry : G.Reachable y v := Reachable.of_dist_ne_zero (by omega)
  have hrx : G.Reachable x v := hxy.reachable.trans hry
  have hg' (n : ℕ) (hn : n ≤ i + 1) : (2 * n + 1 : ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by norm_cast; omega) hg
  have hxw := dist_ne_of_adj hvw hrx (by rw [hv]; exact hg' i (by omega))
  rcases hvw.diff_dist_adj (u := x) with h | h | h
  · omega
  · rcases hvw.diff_dist_adj (u := y) with h' | h' | h'
    · exact absurd h' (dist_ne_of_adj hvw hry (by rw [hyv]; exact hg' (i + 1) le_rfl)).symm
    · left; omega
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h0 : G.dist y w = 0 := by omega
        exact Or.inr <| Or.inl ((hry.trans hvw.reachable).dist_eq_zero_iff.mp h0).symm
      obtain ⟨u, hu, hdu⟩ := exists_adj_dist_add_one_eq (G := G) (x := x) (v := v) (by omega)
      have h1 := hxy.symm.reachable.dist_triangle_left u
      rw [dist_eq_one_iff_adj.mpr hxy.symm] at h1
      have h2 := hu.diff_dist_adj (u := y)
      have := eq_of_adj_of_dist_add_one_eq (x := y) hu hvw.symm (by omega) (by omega)
        (lt_of_lt_of_le (by rw [hyv]; norm_cast; omega) hg)
      subst this
      omega
  · right; right; omega

variable [G.LocallyFinite] {k : ℕ}

/-- Below half the girth, a vertex at distance `i` from `x` and `i + 1` from the neighbour `y` of
`x` has at least `k - 1` neighbours at distance `i + 1` from `x` and `i + 2` from `y`. -/
private lemma le_card_adj_layer {v : V} (hdeg : k ≤ G.degree v) {i : ℕ} (hxy : G.Adj x y)
    (hv : G.dist x v = i) (hyv : G.dist y v = i + 1) (hg : (2 * i + 4 : ℕ∞) ≤ G.egirth) :
    k - 1 ≤ #({w ∈ G.neighborFinset v | G.dist x w = i + 1 ∧ G.dist y w = i + 2}) := by
  have hout : #({w ∈ G.neighborFinset v | ¬(G.dist x w = i + 1 ∧ G.dist y w = i + 2)}) ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb ↦ ?_
    simp only [mem_filter, mem_neighborFinset] at ha hb
    have hca := (adj_layer_cases hxy hv hyv ha.1 hg).resolve_left ha.2
    have hcb := (adj_layer_cases hxy hv hyv hb.1 hg).resolve_left hb.2
    have hy1 (c : V) (hc : c = y) (hvc : G.Adj v c) : i = 0 := by
      subst hc; rw [dist_comm, dist_eq_one_iff_adj.mpr hvc] at hyv; omega
    rcases hca with rfl | hca <;> rcases hcb with rfl | hcb
    · rfl
    · have := hy1 _ rfl ha.1; omega
    · have := hy1 _ rfl hb.1; omega
    · exact eq_of_adj_of_dist_add_one_eq (x := x) ha.1.symm hb.1.symm (by omega) (by omega)
        (lt_of_lt_of_le (by rw [hv]; norm_cast; omega) hg)
  have hsplit := card_filter_add_card_filter_not (s := G.neighborFinset v)
    (fun w ↦ G.dist x w = i + 1 ∧ G.dist y w = i + 2)
  rw [card_neighborFinset_eq_degree] at hsplit
  omega

variable [Fintype V]

/-- Below half the girth, there are at least `(k - 1)^i` vertices at distance `i` from `x` and
`i + 1` from the neighbour `y` of `x`. -/
private lemma pow_le_card_layer (hdeg : ∀ v, k ≤ G.degree v) (hxy : G.Adj x y) :
    ∀ i : ℕ, (2 * i + 2 : ℕ∞) ≤ G.egirth →
      (k - 1) ^ i ≤ #({v | G.dist x v = i ∧ G.dist y v = i + 1} : Finset V)
  | 0, _ => by
    refine one_le_card.mpr ⟨x, ?_⟩
    simp [dist_comm (u := y), hxy]
  | i + 1, hg => by
    classical
    have ih := pow_le_card_layer hdeg hxy i (le_trans (by norm_cast; omega) hg)
    have hg' : (2 * i + 4 : ℕ∞) ≤ G.egirth := le_trans (by norm_cast) hg
    have key := card_mul_le_card_mul (r := G.Adj) (m := k - 1) (n := 1)
      (s := ({v | G.dist x v = i ∧ G.dist y v = i + 1} : Finset V))
      (t := ({v | G.dist x v = i + 1 ∧ G.dist y v = i + 1 + 1} : Finset V))
      (fun v hv ↦ by
        simp only [mem_filter, mem_univ, true_and] at hv
        refine (le_card_adj_layer (hdeg v) hxy hv.1 hv.2 hg').trans (card_le_card fun w hw ↦ ?_)
        simp only [bipartiteAbove, mem_filter, mem_univ, true_and, mem_neighborFinset] at hw ⊢
        exact ⟨⟨hw.2.1, hw.2.2⟩, hw.1⟩)
      (fun w hw ↦ by
        simp only [mem_filter, mem_univ, true_and] at hw
        refine card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [bipartiteBelow, mem_filter, mem_univ, true_and] at ha hb
        exact eq_of_adj_of_dist_add_one_eq (x := x) ha.2 hb.2 (by omega) (by omega)
          (lt_of_lt_of_le (by rw [hw.1]; norm_cast; omega) hg))
    rw [mul_one] at key
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ ih).trans key

/-- If the extended girth is at least `2t`, then for `i < t` there are at least `(k - 1)^i` vertices
at distance `i` from `x` and `i + 1` from the neighbour `y` of `x`. -/
private lemma pow_le_card_layer_of_lt {t i : ℕ} (hdeg : ∀ v, k ≤ G.degree v)
    (hg : ((2 * t : ℕ) : ℕ∞) ≤ G.egirth) (hxy : G.Adj x y) (hi : i < t) :
    (k - 1) ^ i ≤ #({v | G.dist x v = i ∧ G.dist y v = i + 1} : Finset V) :=
  pow_le_card_layer hdeg hxy i (le_trans (by norm_cast; omega) hg)

omit [G.LocallyFinite] in
/-- The vertices at distance less than `t` from `x` and one step further from `y`, counted by their
distance from `x`. -/
private lemma sum_card_layer (t : ℕ) (x y : V) :
    ∑ i ∈ range t, #({v | G.dist x v = i ∧ G.dist y v = i + 1} : Finset V) =
      #({v | G.dist x v < t ∧ G.dist y v = G.dist x v + 1} : Finset V) := by
  rw [card_eq_sum_card_fiberwise (f := G.dist x) (t := range t)
    fun v hv ↦ by simpa using (mem_filter.1 hv).2.1]
  refine sum_congr rfl fun i hi ↦ congrArg card ?_
  rw [mem_range] at hi
  ext v
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- Below half the girth, at least `∑_(i < t) (k - 1)^i` vertices lie at distance less than `t` from
the end `x` of a given edge `xy` and one step further from `y`. -/
private lemma sum_pow_le_card_side {t : ℕ} (hdeg : ∀ v, k ≤ G.degree v)
    (hg : ((2 * t : ℕ) : ℕ∞) ≤ G.egirth) (hxy : G.Adj x y) :
    ∑ i ∈ range t, (k - 1) ^ i ≤
      #({v | G.dist x v < t ∧ G.dist y v = G.dist x v + 1} : Finset V) := by
  rw [← sum_card_layer]
  exact sum_le_sum fun i hi ↦ pow_le_card_layer_of_lt hdeg hg hxy (mem_range.1 hi)

omit [G.LocallyFinite] in
/-- The vertices at distance less than `t` from one of `x` and `y` and one step further from the
other, counted by which of the two is nearer. -/
private lemma card_layers_eq_add (t : ℕ) (x y : V) :
    #({v | G.dist x v < t ∧ G.dist y v = G.dist x v + 1 ∨
      G.dist y v < t ∧ G.dist x v = G.dist y v + 1} : Finset V) =
    #({v | G.dist x v < t ∧ G.dist y v = G.dist x v + 1} : Finset V) +
      #({v | G.dist y v < t ∧ G.dist x v = G.dist y v + 1} : Finset V) := by
  classical
  rw [filter_or, card_union_of_disjoint (disjoint_filter.mpr fun v _ hv hv' ↦ by omega)]

/-- Below half the girth, at least `2 ∑_(i < t) (k - 1)^i` vertices lie at distance less than `t`
from one end of a given edge `xy` and one step further from the other end. -/
private lemma bipartiteMooreBound_le_card_layers {t : ℕ} (hdeg : ∀ v, k ≤ G.degree v)
    (hg : ((2 * t : ℕ) : ℕ∞) ≤ G.egirth) (hxy : G.Adj x y) :
    bipartiteMooreBound k t ≤ #({v | G.dist x v < t ∧ G.dist y v = G.dist x v + 1 ∨
      G.dist y v < t ∧ G.dist x v = G.dist y v + 1} : Finset V) := by
  rw [card_layers_eq_add, bipartiteMooreBound_def, two_mul]
  exact add_le_add (sum_pow_le_card_side hdeg hg hxy) (sum_pow_le_card_side hdeg hg hxy.symm)

/-- If the bipartite Moore bound is attained, then exactly `(k - 1)^i` vertices lie at distance `i`
from the end `x` of an edge `xy` and `i + 1` from `y`, for each `i < t`. -/
private lemma card_layer_eq_pow {t : ℕ} (hdeg : ∀ v, k ≤ G.degree v)
    (hg : ((2 * t : ℕ) : ℕ∞) ≤ G.egirth) (hcard : Fintype.card V ≤ bipartiteMooreBound k t)
    (hxy : G.Adj x y) {i : ℕ} (hi : i < t) :
    #({v | G.dist x v = i ∧ G.dist y v = i + 1} : Finset V) = (k - 1) ^ i := by
  have hle (j : ℕ) (hj : j ∈ range t) : (k - 1) ^ j ≤
      #({v | G.dist x v = j ∧ G.dist y v = j + 1} : Finset V) :=
    pow_le_card_layer_of_lt hdeg hg hxy (mem_range.1 hj)
  refine ((sum_eq_sum_iff_of_le hle).1 ((sum_le_sum hle).antisymm ?_) i (mem_range.2 hi)).symm
  have hV := (card_layers_eq_add (G := G) t x y).symm.trans_le ((card_le_univ _).trans hcard)
  have hy := sum_pow_le_card_side hdeg hg hxy.symm
  rw [bipartiteMooreBound_def] at hV
  rw [sum_card_layer]
  omega

/-- **The bipartite Moore bound.** A nonempty graph with all degrees at least `k ≥ 1` and
extended girth at least `2t` has at least `2 ∑_(i < t) (k - 1)^i` vertices. -/
theorem bipartiteMooreBound_le_card [Nonempty V] {t : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, k ≤ G.degree v) (hg : ((2 * t : ℕ) : ℕ∞) ≤ G.egirth) :
    bipartiteMooreBound k t ≤ Fintype.card V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y, hxy⟩ := G.degree_pos_iff_exists_adj x |>.mp (by have := hdeg x; omega)
  exact (bipartiteMooreBound_le_card_layers hdeg hg hxy).trans (card_le_univ _)

/-- **Equality in the bipartite Moore bound.** Suppose that all degrees are at least `k`, that the
extended girth is at least `2t` and that there are at most `2 ∑_(i < t) (k - 1)^i` vertices. Then
for every edge `xy`, each vertex is at distance less than `t` from one end of the edge and one step
further from the other end. -/
theorem dist_lt_and_dist_eq_add_one_or_of_card_le_bipartiteMooreBound {t : ℕ}
    (hdeg : ∀ v, k ≤ G.degree v) (hg : ((2 * t : ℕ) : ℕ∞) ≤ G.egirth)
    (hcard : Fintype.card V ≤ bipartiteMooreBound k t) (hxy : G.Adj x y) (v : V) :
    G.dist x v < t ∧ G.dist y v = G.dist x v + 1 ∨
      G.dist y v < t ∧ G.dist x v = G.dist y v + 1 := by
  have h := eq_univ_of_card _ <| (card_le_univ _).antisymm <|
    hcard.trans (bipartiteMooreBound_le_card_layers hdeg hg hxy)
  exact filter_eq_self.1 h v (mem_univ v)

/-- **Graphs attaining the bipartite Moore bound are regular.** If all degrees are at least `k ≥ 1`,
the extended girth is at least `2t` and there are at most `2 ∑_(i < t) (k - 1)^i` vertices, then
every vertex has degree `k`. For `k = 0` and `t = 1` the graph with two vertices and one edge is a
counterexample. -/
theorem isRegularOfDegree_of_card_le_bipartiteMooreBound {t : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, k ≤ G.degree v) (hg : ((2 * t : ℕ) : ℕ∞) ≤ G.egirth)
    (hcard : Fintype.card V ≤ bipartiteMooreBound k t) : G.IsRegularOfDegree k := by
  classical
  intro x
  refine (hdeg x).antisymm' ?_
  have hlt : G.degree x < Fintype.card V := by
    rw [← card_neighborFinset_eq_degree]
    exact card_lt_univ_of_notMem (G.notMem_neighborFinset_self x)
  obtain rfl | rfl | ht : t = 0 ∨ t = 1 ∨ 1 < t := by omega
  · rw [bipartiteMooreBound_zero] at hcard
    omega
  · rw [bipartiteMooreBound_one] at hcard
    omega
  obtain ⟨y, hxy⟩ := G.degree_pos_iff_exists_adj x |>.mp (by have := hdeg x; omega)
  -- The neighbours of `x` other than `y` are at distance `1` from `x` and `2` from `y`.
  have hlayer := card_layer_eq_pow hdeg hg hcard hxy ht
  have hsub : (G.neighborFinset x).erase y ⊆
      ({v | G.dist x v = 1 ∧ G.dist y v = 1 + 1} : Finset V) := by
    intro w hw
    rw [mem_erase, mem_neighborFinset] at hw
    have := adj_layer_cases (i := 0) hxy dist_self (by simpa using hxy.symm) hw.2
      (le_trans (by norm_cast; omega) hg)
    simpa [hw.1] using this
  have hle := card_le_card hsub
  rw [hlayer, pow_one, card_erase_of_mem (by simpa using hxy), card_neighborFinset_eq_degree] at hle
  omega

end SimpleGraph
