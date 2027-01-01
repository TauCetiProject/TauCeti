/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Ring.RingNF
import TauCeti.Combinatorics.SimpleGraph.Diam
import TauCeti.Combinatorics.SimpleGraph.Girth
import TauCeti.Combinatorics.SimpleGraph.InducedBall
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# The Moore bounds for the diameter and for the girth, and Moore graphs

Let `G` be a graph whose vertices all have at most `k` neighbours, and fix a vertex `x`. The ball
of radius `1` around `x` is `{x}`. At most `k` vertices lie at distance `1` from `x`, and at most
`k (k - 1) ^ i` vertices lie at distance `i + 1`: each vertex at distance `i + 1 ≥ 1` has a
neighbour at distance `i`, so at most `k - 1` of its neighbours lie at distance `i + 2`. Thus the
vertices that a walk of length at most `d` joins to `x` number at most the Moore number
`1 + k ∑_(i < d) (k - 1) ^ i`. The graph need not be finite or connected. If the eccentricity of
`x` is at most `d`, or if the graph is connected of diameter `d`, these are all the vertices.

The edges from the vertices at distance `i` from `x` to the vertices at distance `i + 1` can be
counted from both ends. If no cycle has length at most `2t`, then for `1 ≤ i < t` each vertex at
distance `i` from `x` has one neighbour at distance `i - 1` and none at distance `i`, and each
vertex at distance `i + 1` has one neighbour at distance `i`. So if all degrees are at least `d`,
then at least `d (d - 1) ^ i` vertices lie at distance `i + 1` for `i < t`, and the graph has at
least `mooreBound d t` vertices.

Conversely, let `G` have diameter `D ≥ 1`, degrees at most `k` and `mooreBound k D` vertices.
Then the count above is exact at each distance from each vertex `x`. So each vertex at distance
`1 ≤ i ≤ D` from `x` has one neighbour at distance `i - 1`, and no edge joins two vertices at the
same distance `i < D`. A cycle of length at most `2D` through `x` contradicts this at a vertex of
the cycle at maximal distance from `x`.

## Main definitions

* `TauCeti.mooreBound k d`: the Moore number `1 + k ∑_(i < d) (k - 1) ^ i`, with natural-number
  subtraction in `k - 1`. For `k = 0` the factor `k` gives `mooreBound 0 d = 1`. The lemmas
  `TauCeti.mooreBound_succ`, `TauCeti.mooreBound_two`, `TauCeti.mooreBound_one_left` and
  `TauCeti.mooreBound_two_left` compute it.

## Main results

* `SimpleGraph.encard_setOf_dist_eq_add_one_le`: if all vertices have at most `k` neighbours,
  then at most `k (k - 1) ^ i` vertices lie at distance `i + 1` from `x`.
* `SimpleGraph.encard_ball_le_mooreBound`: if all vertices have at most `k` neighbours, then the
  ball `G.ball x (d + 1)` of the vertices `v` with `G.edist v x ≤ d` has at most
  `mooreBound k d` elements.
* `SimpleGraph.encard_biUnion_ball_le`: under the same hypothesis, at most `|s| * mooreBound k d`
  vertices `v` satisfy `G.edist v x ≤ d` for some `x ∈ s`.
* `SimpleGraph.encard_setOf_not_isAcyclic_induce_ball_le`: under the same hypothesis, the vertices
  `v` such that the ball `G.ball v (r + 1)` of the vertices within distance `r` of `v` does not
  induce an acyclic graph number at most `mooreBound k r` times the number of vertices on cycles of
  length at most `2r + 1`.
* `SimpleGraph.card_le_mooreBound_of_eccent_le`: if all degrees are at most `k` and the
  eccentricity of some vertex is at most `d`, then there are at most `mooreBound k d` vertices.
* `SimpleGraph.Connected.card_le_mooreBound`: a connected finite graph whose degrees are at most
  `k` has at most `mooreBound k G.diam` vertices.
* `SimpleGraph.mooreBound_le_card`: a finite graph on a nonempty vertex type whose degrees are at
  least `d` and which has no cycle of length at most `2t` has at least `mooreBound d t` vertices.
* `SimpleGraph.card_eq_mooreBound_iff`: a finite graph of diameter `D ≥ 1` whose degrees are at
  most `k` has exactly `mooreBound k D` vertices if and only if it is `k`-regular and has no
  cycle of length at most `2D`. These graphs are the Moore graphs.
* `SimpleGraph.connected_of_card_eq_mooreBound`: a finite graph with `mooreBound k G.diam` vertices
  is connected, including when its diameter is zero.
* `SimpleGraph.card_adj_dist_add_one_eq_of_card_eq_mooreBound`,
  `SimpleGraph.card_adj_dist_eq_add_one_of_card_eq_mooreBound`: the numbers of neighbours one step
  closer to, or farther from, a fixed vertex in a graph attaining the Moore bound, at every
  distance.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, monograph version of 1 February 2011
  (`win.tue.nl/~aeb/2WF02/spectra.pdf`), published by Springer, Universitext, 2012: §12.7,
  pp. 177–178 of that file. The text states the bound for `k`-regular graphs; the same count
  gives it for graphs whose degrees are at most `k`. Moore graphs are defined there by equality
  in the bound.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022: §10.19, p. 268, where Moore graphs are defined by diameter `d` and girth `2d + 1`.
-/

public section

open Finset

namespace TauCeti

/-- The Moore number `1 + k ∑_(i < d) (k - 1) ^ i`, with natural-number subtraction in `k - 1`.
For `k = 0` the factor `k` gives `mooreBound 0 d = 1`. For `d ≥ 1` it is
`1 + k + k (k - 1) + ⋯ + k (k - 1) ^ (d - 1)`, and `mooreBound k 0 = 1`. It bounds the number of
vertices of a connected graph of diameter `d` whose degrees are at most `k`. -/
def mooreBound (k d : ℕ) : ℕ :=
  1 + k * ∑ i ∈ range d, (k - 1) ^ i

variable {k d : ℕ}

/-- The defining formula of `mooreBound`. -/
theorem mooreBound_def : mooreBound k d = 1 + k * ∑ i ∈ range d, (k - 1) ^ i := (rfl)

/-- The Moore number for diameter `0` is `1`. -/
@[simp]
theorem mooreBound_zero : mooreBound k 0 = 1 := by
  simp [mooreBound_def]

/-- The Moore number for `d + 1` adds `k (k - 1) ^ d`, the bound on the number of vertices at
distance `d + 1`, to the Moore number for `d`. -/
theorem mooreBound_succ : mooreBound k (d + 1) = mooreBound k d + k * (k - 1) ^ d := by
  simp only [mooreBound_def, sum_range_succ, mul_add, add_assoc]

/-- The Moore number for diameter `1` is `k + 1`, the number of vertices of `K_(k + 1)`. -/
@[simp]
theorem mooreBound_one : mooreBound k 1 = k + 1 := by
  simp [mooreBound_succ, add_comm]

/-- The Moore number for diameter `2` is `k ^ 2 + 1`. -/
@[simp]
theorem mooreBound_two : mooreBound k 2 = k ^ 2 + 1 := by
  rw [mooreBound_succ, mooreBound_one]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_one]
    ring

/-- For `k = 0` the Moore number is `1` for every diameter. -/
@[simp]
theorem mooreBound_zero_left : mooreBound 0 d = 1 := by
  simp [mooreBound_def]

/-- For `k = 1` and a positive diameter the Moore number is `2`, the number of vertices of `K₂`. -/
@[simp]
theorem mooreBound_one_left : mooreBound 1 (d + 1) = 2 := by
  simp [mooreBound_def, sum_range_succ']

/-- For `k = 2` the Moore number is `2 d + 1`. For `d ≥ 1` this is the number of vertices of the
cycle of length `2 d + 1`, and for `d = 0` it is the number of vertices of the graph with one
vertex. -/
@[simp]
theorem mooreBound_two_left : mooreBound 2 d = 2 * d + 1 := by
  simp [mooreBound_def, add_comm]

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A vertex at distance `i + 1` from `x` has at most `k - 1` neighbours at distance `i + 2` from
`x` if it has at most `k` neighbours: one of its neighbours lies at distance `i`. -/
theorem encard_setOf_adj_dist_eq_add_two_le {x v : V} {i : ℕ} (hv : G.dist x v = i + 1)
    (hdeg : (G.neighborSet v).encard ≤ k) :
    {w ∈ G.neighborSet v | G.dist x w = i + 2}.encard ≤ (k - 1 : ℕ) := by
  obtain ⟨u, hadj, hu⟩ := exists_adj_dist_add_one_eq (G := G) (x := x) (by omega : G.dist x v ≠ 0)
  have hsub : {w ∈ G.neighborSet v | G.dist x w = i + 2} ⊆ G.neighborSet v \ {u} :=
    fun w hw => ⟨hw.1, fun (h : w = u) => by subst h; have := hw.2; omega⟩
  calc {w ∈ G.neighborSet v | G.dist x w = i + 2}.encard ≤ (G.neighborSet v \ {u}).encard :=
        Set.encard_le_encard hsub
    _ = (G.neighborSet v).encard - 1 := Set.encard_sdiff_singleton_of_mem hadj.symm
    _ ≤ (k - 1 : ℕ) := by
        rw [ENat.natCast_sub, Nat.cast_one]
        exact tsub_le_tsub_right hdeg 1

/-- If all vertices have at most `k` neighbours, then at most `k (k - 1) ^ i` vertices lie at
distance `i + 1` from a vertex `x`. -/
theorem encard_setOf_dist_eq_add_one_le (hdeg : ∀ v, (G.neighborSet v).encard ≤ k) (x : V)
    (i : ℕ) : {v | G.dist x v = i + 1}.encard ≤ (k * (k - 1) ^ i : ℕ) := by
  induction i with
  | zero =>
    calc {v | G.dist x v = 0 + 1}.encard ≤ (G.neighborSet x).encard :=
          Set.encard_le_encard fun v hv => dist_eq_one_iff_adj.mp hv
      _ ≤ (k * (k - 1) ^ 0 : ℕ) := by simpa using hdeg x
  | succ i ih =>
    have hfin := Set.finite_of_encard_le_coe ih
    have hsub : {v | G.dist x v = i + 1 + 1} ⊆
        ⋃ v ∈ hfin.toFinset, {w ∈ G.neighborSet v | G.dist x w = i + 2} := by
      intro w hw
      have hw' : G.dist x w = i + 1 + 1 := hw
      obtain ⟨u, hadj, hu⟩ := exists_adj_dist_add_one_eq (G := G) (by omega : G.dist x w ≠ 0)
      exact Set.mem_biUnion (hfin.mem_toFinset.mpr (show G.dist x u = i + 1 by omega))
        ⟨hadj, hw⟩
    calc {v | G.dist x v = i + 1 + 1}.encard
        ≤ ∑ v ∈ hfin.toFinset, {w ∈ G.neighborSet v | G.dist x w = i + 2}.encard :=
          (Set.encard_le_encard hsub).trans (set_encard_biUnion_le _ _)
      _ ≤ ∑ _v ∈ hfin.toFinset, ((k - 1 : ℕ) : ℕ∞) := sum_le_sum fun v hv =>
          encard_setOf_adj_dist_eq_add_two_le (hfin.mem_toFinset.mp hv) (hdeg v)
      _ = (#hfin.toFinset : ℕ∞) * (k - 1 : ℕ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k * (k - 1) ^ i : ℕ) * (k - 1 : ℕ) := by
          gcongr
          rw [hfin.encard_eq_coe_toFinset_card] at ih
          exact_mod_cast ih
      _ = (k * (k - 1) ^ (i + 1) : ℕ) := by rw [pow_succ, ← mul_assoc]; norm_cast

/-- If all vertices have at most `k` neighbours, then the ball `G.ball x (d + 1)` of the vertices
`v` with `G.edist v x ≤ d` has at most `mooreBound k d` elements. -/
theorem encard_ball_le_mooreBound (hdeg : ∀ v, (G.neighborSet v).encard ≤ k) (x : V) (d : ℕ) :
    (G.ball x (d + 1)).encard ≤ mooreBound k d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsub : G.ball x ((d + 1 : ℕ) + 1) ⊆ G.ball x (d + 1) ∪ {v | G.dist x v = d + 1} := by
      intro v hv
      rw [mem_ball, ENat.lt_add_one_iff (ENat.natCast_ne_top _)] at hv
      rcases hv.lt_or_eq with hlt | heq
      · exact Or.inl (by simpa using hlt)
      · exact Or.inr (by rw [Set.mem_ofPred_eq, dist, edist_comm, heq, ENat.toNat_natCast])
    calc (G.ball x ((d + 1 : ℕ) + 1)).encard
        ≤ (G.ball x (d + 1)).encard + {v | G.dist x v = d + 1}.encard :=
          (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
      _ ≤ mooreBound k d + (k * (k - 1) ^ d : ℕ) :=
          add_le_add ih (encard_setOf_dist_eq_add_one_le hdeg x d)
      _ = mooreBound k (d + 1) := by rw [mooreBound_succ, Nat.cast_add]

/-- If all vertices have at most `k` neighbours, then at most `|s| * mooreBound k d` vertices `v`
satisfy `G.edist v x ≤ d` for some `x ∈ s`. -/
theorem encard_biUnion_ball_le (hdeg : ∀ v, (G.neighborSet v).encard ≤ k) (s : Set V) (d : ℕ) :
    (⋃ x ∈ s, G.ball x (d + 1)).encard ≤ s.encard * mooreBound k d := by
  obtain hs | hs := s.finite_or_infinite
  · obtain ⟨t, rfl⟩ := hs.exists_finset_coe
    calc (⋃ x ∈ t, G.ball x (d + 1)).encard ≤ ∑ x ∈ t, (G.ball x (d + 1)).encard :=
          set_encard_biUnion_le t _
      _ ≤ ∑ _x ∈ t, (mooreBound k d : ℕ∞) :=
          sum_le_sum fun x _ ↦ encard_ball_le_mooreBound hdeg x d
      _ = (t : Set V).encard * mooreBound k d := by
          rw [sum_const, nsmul_eq_mul, Set.encard_coe_eq_coe_finsetCard]
  · rw [hs.encard_eq, ENat.top_mul (by simp [mooreBound_def])]
    exact le_top

/-- **Vertices with a cycle nearby.** Suppose that all vertices have at most `k` neighbours. The
vertices `v` such that the vertices within distance `r` of `v` do not induce an acyclic graph number
at most `mooreBound k r` times the number of vertices that lie on a cycle of length at most
`2r + 1`. -/
theorem encard_setOf_not_isAcyclic_induce_ball_le (hdeg : ∀ v, (G.neighborSet v).encard ≤ k)
    (r : ℕ) :
    {v | ¬(G.induce (G.ball v (r + 1))).IsAcyclic}.encard ≤
      {v | ∃ c : G.Walk v v, c.IsCycle ∧ c.length ≤ 2 * r + 1}.encard * mooreBound k r := by
  have hsub : {v | ¬(G.induce (G.ball v (r + 1))).IsAcyclic} ⊆
      ⋃ w ∈ {v | ∃ c : G.Walk v v, c.IsCycle ∧ c.length ≤ 2 * r + 1}, G.ball w (r + 1) :=
    fun v hv ↦ by
      obtain ⟨w, hw, hc⟩ := exists_isCycle_length_le_of_not_isAcyclic_induce_ball hv
      exact Set.mem_biUnion hc (mem_ball_comm.1 hw)
  exact (Set.encard_le_encard hsub).trans (encard_biUnion_ball_le hdeg _ r)

/-- If all degrees are at most `k` and some vertex has eccentricity at most `d`, then the graph
has at most `mooreBound k d` vertices. -/
theorem card_le_mooreBound_of_eccent_le [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k) {x : V} {d : ℕ} (hx : G.eccent x ≤ d) :
    Fintype.card V ≤ mooreBound k d := by
  have hball : G.ball x (d + 1) = Set.univ := Set.eq_univ_of_forall fun v => by
    rw [mem_ball, edist_comm, ENat.lt_add_one_iff (ENat.natCast_ne_top _)]
    exact edist_le_eccent.trans hx
  have := encard_ball_le_mooreBound (G := G) (fun v => by simpa using hdeg v) x d
  rw [hball, Set.encard_univ, ENat.card_eq_coe_fintype_card] at this
  exact_mod_cast this

/-- The Moore bound for the diameter: a connected finite graph whose degrees are at most `k` has
at most `mooreBound k D` vertices, where `D` is its diameter. -/
theorem Connected.card_le_mooreBound [Fintype V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ k) : Fintype.card V ≤ mooreBound k G.diam := by
  have : Nonempty V := hconn.nonempty
  refine card_le_mooreBound_of_eccent_le hdeg (x := Classical.arbitrary V) ?_
  rw [natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn)]
  exact eccent_le_ediam

/-- A finite graph with `mooreBound k G.diam` vertices is connected: a disconnected graph has
diameter `0`, and `mooreBound k 0 = 1`. -/
theorem connected_of_card_eq_mooreBound [Fintype V]
    (hcard : Fintype.card V = mooreBound k G.diam) :
    G.Connected := by
  obtain hD | hD := eq_or_ne G.diam 0
  · rw [hD, mooreBound_zero] at hcard
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hcard.le
    have : Nonempty V := Fintype.card_pos_iff.1 (hcard ▸ Nat.one_pos)
    exact ⟨fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u⟩
  · exact connected_of_diam_ne_zero hD

/-! ### The Moore bound for the girth and the graphs attaining the Moore bound -/

/-- Let `c` be a cycle through `x`. Suppose that each vertex at distance `1 ≤ j ≤ D` from `x` has
only one neighbour at distance `j - 1`, and that no edge joins two vertices at the same distance
`j < D` from `x` in the component of `x`. Then `c` has length more than `2D`: a vertex of `c` at
maximal distance from `x` contradicts one of the two conditions. -/
private theorem Walk.IsCycle.two_mul_lt_length {x : V} {c : G.Walk x x} (hc : c.IsCycle) {D : ℕ}
    (hpar : ∀ u u' w, G.Adj u w → G.Adj u' w → G.dist x u + 1 = G.dist x w →
      G.dist x u' + 1 = G.dist x w → G.dist x w ≤ D → u = u')
    (hsib : ∀ v w, G.Adj v w → G.Reachable x v → G.dist x v < D → G.dist x v ≠ G.dist x w) :
    2 * D < c.length := by
  by_contra! hlen
  have h3 := hc.three_le_length
  have hle (j : ℕ) : G.dist x (c.getVert j) ≤ j :=
    (G.dist_le (c.take j)).trans (by rw [Walk.take_length]; omega)
  have hle' (j : ℕ) : G.dist x (c.getVert j) ≤ c.length - j := by
    rw [dist_comm]; exact (G.dist_le (c.drop j)).trans (by rw [Walk.drop_length])
  have h1 : G.dist x (c.getVert 1) = 1 :=
    dist_eq_one_iff_adj.mpr (by simpa using c.adj_getVert_succ (i := 0) (by omega))
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range (c.length + 1))
    (fun j ↦ G.dist x (c.getVert j)) ⟨0, by simp⟩
  have hM : 1 ≤ G.dist x (c.getVert j) := h1 ▸ hmax 1 (mem_range.mpr (by omega))
  rw [mem_range] at hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := hle j; omega⟩
  have hi : i + 1 < c.length := by have := hle' (i + 1); omega
  have hab := c.adj_getVert_succ (i := i) (by omega)
  have hbe := c.adj_getVert_succ (i := i + 1) hi
  have ha := hmax i (mem_range.mpr (by omega))
  have he := hmax (i + 1 + 1) (mem_range.mpr (by omega))
  have := hle i; have := hle' (i + 1 + 1); have := hle (i + 1); have := hle' (i + 1)
  rcases hab.diff_dist_adj (u := x) with h | h | h
  · exact hsib _ _ hab (c.take i).reachable (by omega) h.symm
  · rcases hbe.diff_dist_adj (u := x) with h' | h' | h'
    · exact hsib _ _ hbe.symm (c.take (i + 1 + 1)).reachable (by omega) h'
    · omega
    · have heq := hpar _ _ _ hab hbe.symm h.symm (by omega) (by omega)
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact absurd (hc.getVert_injOn' (by simp only [Set.mem_Iio]; omega)
          (by simp only [Set.mem_Iio]; omega) heq) (by omega)
      · exact absurd (hc.getVert_injOn (by simp only [Set.mem_Ioc]; omega)
          (by simp only [Set.mem_Ioc]; omega) heq) (by omega)
  · omega

section Girth

variable [Fintype V] [DecidableRel G.Adj]

/-- Let `1 ≤ i` and suppose that no cycle has length at most `2i + 2`. If all degrees are at
least `d`, then there are at least `d - 1` times as many vertices at distance `i + 1` from `x` as
at distance `i`. -/
theorem card_dist_eq_mul_le_card_dist_eq_add_one {x : V} {d i : ℕ} (hi : 1 ≤ i)
    (hdeg : ∀ v, d ≤ G.degree v) (hg : ((2 * i + 3 : ℕ) : ℕ∞) ≤ G.egirth) :
    #({v | G.dist x v = i} : Finset V) * (d - 1) ≤ #({w | G.dist x w = i + 1} : Finset V) := by
  have hpar (w : V) (hw : G.dist x w ≤ i + 1) :
      #{z | G.Adj w z ∧ G.dist x z + 1 = G.dist x w} ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact eq_of_adj_of_dist_add_one_eq ha.1.symm hb.1.symm ha.2 hb.2
      (lt_of_lt_of_le (by norm_cast; omega) hg)
  have hchild (v : V) (hv : v ∈ ({v | G.dist x v = i} : Finset V)) :
      d - 1 ≤ #{z | G.Adj v z ∧ G.dist x z = G.dist x v + 1} := by
    simp only [mem_filter, mem_univ, true_and] at hv
    have hsib : #{z | G.Adj v z ∧ G.dist x z = G.dist x v} = 0 := by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z _ h ↦ ?_)
      exact dist_ne_of_adj h.1 (Reachable.of_dist_ne_zero (by omega))
        (lt_of_lt_of_le (by rw [hv]; norm_cast; omega) hg) h.2.symm
    have := card_adj_dist_add_card_add_card_eq_degree (G := G) x v
    have := hpar v (by omega)
    have := hdeg v
    omega
  have key := card_mul_le_card_mul (r := G.Adj) (m := d - 1) (n := 1)
    (s := ({v | G.dist x v = i} : Finset V)) (t := ({w | G.dist x w = i + 1} : Finset V))
    (fun v hv ↦ (hchild v hv).trans (card_le_card fun z hz ↦ by
      simp only [mem_filter, mem_univ, true_and] at hv hz
      simp only [bipartiteAbove, mem_filter, mem_univ, true_and]
      exact ⟨by omega, hz.1⟩))
    (fun w hw ↦ (card_le_card fun z hz ↦ by
      simp only [mem_filter, mem_univ, true_and] at hw
      simp only [bipartiteBelow, mem_filter, mem_univ, true_and] at hz
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hz.2.symm, by omega⟩).trans (hpar w (mem_filter.mp hw).2.le))
  rwa [mul_one] at key

/-- If all degrees are at least `d` and no cycle has length at most `2t`, then for `i < t` at
least `d (d - 1) ^ i` vertices lie at distance `i + 1` from `x`. -/
theorem mul_pow_le_card_dist_eq_add_one {d t : ℕ} (hdeg : ∀ v, d ≤ G.degree v)
    (hg : ((2 * t + 1 : ℕ) : ℕ∞) ≤ G.egirth) (x : V) :
    ∀ i < t, d * (d - 1) ^ i ≤ #({v | G.dist x v = i + 1} : Finset V)
  | 0, _ => by rw [pow_zero, mul_one, zero_add, card_dist_eq_one_eq_degree]; exact hdeg x
  | i + 1, hi => by
    have ih := mul_pow_le_card_dist_eq_add_one hdeg hg x i (by omega)
    calc d * (d - 1) ^ (i + 1) = d * (d - 1) ^ i * (d - 1) := by ring
      _ ≤ #({v | G.dist x v = i + 1} : Finset V) * (d - 1) := Nat.mul_le_mul_right _ ih
      _ ≤ #({v | G.dist x v = i + 1 + 1} : Finset V) :=
        card_dist_eq_mul_le_card_dist_eq_add_one (by omega) hdeg
          (le_trans (by norm_cast; omega) hg)

/-- **The Moore bound for the girth.** A finite graph on a nonempty vertex type whose degrees are
at least `d` and which has no cycle of length at most `2t` has at least
`mooreBound d t = 1 + d + d (d - 1) + ⋯ + d (d - 1) ^ (t - 1)` vertices. The graph need not be
connected. -/
theorem mooreBound_le_card [Nonempty V] {d t : ℕ} (hdeg : ∀ v, d ≤ G.degree v)
    (hgirth : ((2 * t + 1 : ℕ) : ℕ∞) ≤ G.egirth) : mooreBound d t ≤ Fintype.card V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  calc mooreBound d t = 1 + ∑ i ∈ range t, d * (d - 1) ^ i := by rw [mooreBound_def, mul_sum]
    _ ≤ #({v | G.dist x v = 0} : Finset V) +
          ∑ i ∈ range t, #({v | G.dist x v = i + 1} : Finset V) := by
        gcongr with i hi
        · exact one_le_card.mpr ⟨x, by simp⟩
        · exact mul_pow_le_card_dist_eq_add_one hdeg hgirth x i (mem_range.mp hi)
    _ = ∑ i ∈ range (t + 1), #({v | G.dist x v = i} : Finset V) := by
        rw [sum_range_succ', add_comm]
    _ = #({v | G.dist x v ∈ range (t + 1)} : Finset V) := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ Fintype.card V := card_le_univ _

/-- Let `G` be a graph whose degrees are at most `k` and which has `mooreBound k G.diam`
vertices. Then for each `i < G.diam` exactly `k (k - 1) ^ i` vertices lie
at distance `i + 1` from each vertex `x`. -/
theorem card_dist_eq_add_one_of_card_eq_mooreBound (hdeg : ∀ v, G.degree v ≤ k)
    (hcard : Fintype.card V = mooreBound k G.diam) (x : V) {i : ℕ}
    (hi : i < G.diam) : #({v | G.dist x v = i + 1} : Finset V) = k * (k - 1) ^ i := by
  have hconn : G.Connected := connected_of_diam_ne_zero (by omega)
  have := hconn.nonempty
  have hD : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hle (j : ℕ) (_ : j ∈ range G.diam) :
      #({v | G.dist x v = j + 1} : Finset V) ≤ k * (k - 1) ^ j := by
    have h := encard_setOf_dist_eq_add_one_le (G := G) (k := k) (fun v ↦ by simpa using hdeg v) x j
    have h2 : ({v | G.dist x v = j + 1} : Set V).encard =
        #({v | G.dist x v = j + 1} : Finset V) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]; simp
    rw [h2] at h
    exact_mod_cast h
  have hsum : Fintype.card V = ∑ j ∈ range (G.diam + 1), #({v | G.dist x v = j} : Finset V) := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun v _ ↦ by
      simpa [Nat.lt_succ_iff] using dist_le_diam hD
  rw [sum_range_succ', hconn.preconnected.card_dist_eq_zero_eq_one, hcard, mooreBound_def,
    mul_sum, add_comm, add_left_inj] at hsum
  exact (sum_eq_sum_iff_of_le hle).mp hsum.symm i (mem_range.mpr hi)

/-- Let `G` be a graph whose degrees are at most `k` and which has `mooreBound k G.diam`
vertices. For `i < G.diam`, each vertex at distance `i + 1` from `x` has
exactly one neighbour at distance `i`, and for `1 ≤ i < G.diam`, each vertex at distance `i` has
exactly `k - 1` neighbours at distance `i + 1`. -/
theorem card_adj_eq_of_card_eq_mooreBound (hdeg : ∀ v, G.degree v ≤ k)
    (hcard : Fintype.card V = mooreBound k G.diam) (x : V) {i : ℕ}
    (hi : i < G.diam) :
    (1 ≤ i → ∀ v, G.dist x v = i → #{z | G.Adj v z ∧ G.dist x z = G.dist x v + 1} = k - 1) ∧
      ∀ w, G.dist x w = i + 1 → #{z | G.Adj w z ∧ G.dist x z + 1 = G.dist x w} = 1 := by
  have hL := card_dist_eq_add_one_of_card_eq_mooreBound hdeg hcard x hi
  have hsplit (v : V) := card_adj_dist_add_card_add_card_eq_degree (G := G) x v
  rcases i with _ | i
  · refine ⟨fun h ↦ absurd h (by omega), (card_adj_eq_of_mul_card_le (m := k) (fun v _ ↦ ?_)
      ?_).2⟩
    · have := hsplit v; have := hdeg v; omega
    · rw [(connected_of_diam_ne_zero (by omega)).preconnected.card_dist_eq_zero_eq_one, hL]; simp
  · have hL' := card_dist_eq_add_one_of_card_eq_mooreBound hdeg hcard x (i := i) (by omega)
    have h := card_adj_eq_of_mul_card_le (G := G) (x := x) (i := i + 1) (m := k - 1)
      (fun v hv ↦ ?_) ?_
    · exact ⟨fun _ ↦ h.1, h.2⟩
    · have := hsplit v; have := hdeg v
      have := one_le_card_adj_dist_add_one_eq (G := G) (x := x) (w := v) (by omega)
      omega
    · rw [hL', hL, pow_succ]
      exact le_of_eq (by ring)

/-- Let `G` be a graph whose degrees are at most `k` and which has `mooreBound k G.diam`
vertices. Then no edge joins two vertices at the same distance `i < G.diam` from `x`. -/
theorem dist_ne_of_adj_of_card_eq_mooreBound (hdeg : ∀ v, G.degree v ≤ k)
    (hcard : Fintype.card V = mooreBound k G.diam) {x v w : V} (hvw : G.Adj v w)
    (hv : G.dist x v < G.diam) : G.dist x v ≠ G.dist x w := by
  intro heq
  rcases Nat.eq_zero_or_pos (G.dist x v) with h0 | hpos
  · obtain rfl :=
      (((connected_of_diam_ne_zero (by omega)).preconnected x v).dist_eq_zero_iff).mp h0
    have := dist_eq_one_iff_adj.mpr hvw
    omega
  · have hc := (card_adj_eq_of_card_eq_mooreBound hdeg hcard x hv).1 hpos v rfl
    have := card_adj_dist_add_card_add_card_eq_degree (G := G) x v
    have := one_le_card_adj_dist_add_one_eq (G := G) (x := x) (w := v) (by omega)
    have : 1 ≤ #{z | G.Adj v z ∧ G.dist x z = G.dist x v} :=
      one_le_card.mpr ⟨w, by simp [hvw, heq]⟩
    have := hdeg v
    omega

/-- **The graphs attaining the Moore bound.** A finite graph of diameter `D ≥ 1` whose degrees are
at most `k` has exactly `mooreBound k D` vertices if and only if it is `k`-regular and has no
cycle of length at most `2D`. Such a graph is a Moore graph. The diameter condition makes the
graph connected, since Mathlib gives a disconnected graph the diameter `0`. -/
theorem card_eq_mooreBound_iff (hdeg : ∀ v, G.degree v ≤ k) (hD : 1 ≤ G.diam) :
    Fintype.card V = mooreBound k G.diam ↔
      G.IsRegularOfDegree k ∧ ((2 * G.diam + 1 : ℕ) : ℕ∞) ≤ G.egirth := by
  have hconn : G.Connected := connected_of_diam_ne_zero (by omega)
  refine ⟨fun hcard ↦ ⟨fun x ↦ ?_, le_egirth.mpr fun x c hc ↦ ?_⟩, fun ⟨hreg, hg⟩ ↦ ?_⟩
  · rw [← card_dist_eq_one_eq_degree]
    simpa using card_dist_eq_add_one_of_card_eq_mooreBound hdeg hcard x (i := 0) (by omega)
  · refine Nat.cast_le.mpr (hc.two_mul_lt_length (D := G.diam)
      (fun u u' w hu hu' hdu hdu' hw ↦ ?_) fun v w hvw _ hv ↦
        dist_ne_of_adj_of_card_eq_mooreBound hdeg hcard hvw hv)
    · obtain ⟨i, hi⟩ : ∃ i, G.dist x w = i + 1 := ⟨G.dist x w - 1, by omega⟩
      have h1 := (card_adj_eq_of_card_eq_mooreBound hdeg hcard x (i := i) (by omega)).2 w hi
      exact card_le_one.mp h1.le u (by simp [hu.symm, hdu]) u' (by simp [hu'.symm, hdu'])
  · have := hconn.nonempty
    exact le_antisymm (hconn.card_le_mooreBound hdeg)
      (mooreBound_le_card (fun v ↦ (hreg v).ge) hg)

/-- Let `G` be a graph whose degrees are at most `k` and which has `mooreBound k G.diam`
vertices. Then a vertex `y ≠ x` has exactly one neighbour one step closer to `x`, and `x` has
none. -/
theorem card_adj_dist_add_one_eq_of_card_eq_mooreBound (hdeg : ∀ v, G.degree v ≤ k)
    (hcard : Fintype.card V = mooreBound k G.diam) (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} = if G.dist x y = 0 then 0 else 1 := by
  have hconn := connected_of_card_eq_mooreBound hcard
  have := hconn.nonempty
  split_ifs with h
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ hz ↦ by omega)
  · have hle := dist_le_diam (connected_iff_ediam_ne_top.1 hconn) (u := x) (v := y)
    exact (card_adj_eq_of_card_eq_mooreBound hdeg hcard x (i := G.dist x y - 1) (by omega)).2 y
      (by omega)

/-- Let `G` be a graph whose degrees are at most `k` and which has `mooreBound k G.diam`
vertices. Then the number of neighbours of `y` one step farther from `x` than `y` is `0` if `y` is
at distance `G.diam` from `x`, and otherwise `k` if `y = x` and `k - 1` if `y ≠ x`. -/
theorem card_adj_dist_eq_add_one_of_card_eq_mooreBound (hdeg : ∀ v, G.degree v ≤ k)
    (hcard : Fintype.card V = mooreBound k G.diam) (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z = G.dist x y + 1} =
      if G.diam ≤ G.dist x y then 0 else if G.dist x y = 0 then k else k - 1 := by
  have hconn := connected_of_card_eq_mooreBound hcard
  have := hconn.nonempty
  split_ifs with h h0
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ hz ↦ ?_)
    have := dist_le_diam (connected_iff_ediam_ne_top.1 hconn) (u := x) (v := z)
    omega
  · obtain rfl := (hconn.preconnected x y).dist_eq_zero_iff.1 h0
    rw [dist_self, zero_add, card_adj_dist_eq_one_eq_degree]
    exact ((card_eq_mooreBound_iff hdeg (by omega)).1 hcard).1 x
  · exact (card_adj_eq_of_card_eq_mooreBound hdeg hcard x (i := G.dist x y) (by omega)).1
      (by omega) y rfl

end Girth

end SimpleGraph
