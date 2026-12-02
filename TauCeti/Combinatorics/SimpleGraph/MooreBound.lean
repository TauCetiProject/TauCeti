/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Ring.RingNF
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# The Moore bound for the diameter

Let `G` be a graph whose vertices all have at most `k` neighbours, and fix a vertex `x`. The ball
of radius `1` around `x` is `{x}`. At most `k` vertices lie at distance `1` from `x`, and at most
`k (k - 1) ^ i` vertices lie at distance `i + 1`: each vertex at distance `i + 1 ≥ 1` has a
neighbour at distance `i`, so at most `k - 1` of its neighbours lie at distance `i + 2`. Thus the
vertices that a walk of length at most `d` joins to `x` number at most the Moore number
`1 + k ∑_(i < d) (k - 1) ^ i`. The graph need not be finite or connected. If the eccentricity of
`x` is at most `d`, or if the graph is connected of diameter `d`, these are all the vertices.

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
* `SimpleGraph.card_le_mooreBound_of_eccent_le`: if all degrees are at most `k` and the
  eccentricity of some vertex is at most `d`, then there are at most `mooreBound k d` vertices.
* `SimpleGraph.Connected.card_le_mooreBound`: a connected finite graph whose degrees are at most
  `k` has at most `mooreBound k G.diam` vertices.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, monograph version of 1 February 2011
  (`win.tue.nl/~aeb/2WF02/spectra.pdf`), published by Springer, Universitext, 2012: §12.7,
  pp. 177–178 of that file. The text states the bound for `k`-regular graphs; the same count
  gives it for graphs whose degrees are at most `k`.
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

end SimpleGraph
