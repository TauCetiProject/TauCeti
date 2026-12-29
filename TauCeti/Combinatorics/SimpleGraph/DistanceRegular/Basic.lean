/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Order.SuccPred.Archimedean

/-!
# Distance-regular graphs

A connected finite graph is *distance-regular* when, for vertices `x` and `y` at distance `h`, the
number `c_h` of neighbours of `y` at distance `h - 1` from `x` and the number `b_h` of neighbours of
`y` at distance `h + 1` from `x` depend only on `h`. This file defines distance-regular graphs, the
intersection numbers `b_i`, `a_i`, `c_i` and the sphere sizes `k_i` of a finite graph, and proves
the basic identities between them, which the spectral theory of distance-regular graphs (the
intersection matrix, its eigenvalues and Biggs's multiplicity formula) is built on.

The intersection numbers are defined for every finite graph, without choice:
`G.intersectionCount i j` is the largest number, over the pairs `(x, y)` at distance `i`, of
neighbours of `y` at distance `j` from `x`, and `0` when no pair is at distance `i`. Then
`b_i`, `a_i` and `c_i` are the counts at `j = i + 1`, `i` and `i - 1`. On a distance-regular graph
the count does not depend on the pair
(`SimpleGraph.IsDistanceRegular.card_adj_dist_eq_intersectionCount`). Distances
are Mathlib's `SimpleGraph.dist`, which is `0` between vertices in different components; so on a
disconnected graph pairs in different components count as pairs at distance `0`.

## Main definitions

* `SimpleGraph.IsDistanceRegular`: `G` is connected and the counts `c_h`, `b_h` depend only on `h`.
* `SimpleGraph.intersectionCount`, `SimpleGraph.intersectionB`, `SimpleGraph.intersectionA`,
  `SimpleGraph.intersectionC`: the intersection numbers `b_i`, `a_i`, `c_i`.
* `SimpleGraph.sphereCount`: the average number `k_i` of vertices at distance `i` from a vertex.

## Main results

* `SimpleGraph.IsDistanceRegular.card_adj_dist_eq_intersectionCount`: for `x`, `y` at distance
  `i`, `y` has `intersectionCount i j` neighbours at distance `j` from `x`; in particular `b_i`,
  `a_i`, `c_i` neighbours at distance `i + 1`, `i`, `i - 1`.
* `SimpleGraph.isDistanceRegular_iff_card_adj_dist_eq`: a graph is distance-regular exactly when
  it is connected and, for every `j`, the number of neighbours of `y` at distance `j` from `x`
  depends only on the distance from `x` to `y`.
* `SimpleGraph.intersectionCount_eq_zero`: `intersectionCount i j = 0` unless `j` is `i - 1`,
  `i` or `i + 1`, for every graph.
* `SimpleGraph.IsDistanceRegular.isRegularOfDegree`: a distance-regular graph is `b_0`-regular.
* `SimpleGraph.IsDistanceRegular.intersectionA_add_intersectionB_add_intersectionC`:
  `a_i + b_i + c_i = b_0` for `i ≤ diam`.
* `SimpleGraph.intersectionC_one`, `SimpleGraph.intersectionC_pos`: `c_1 = 1` when `diam ≥ 1`,
  and `c_i > 0` for `0 < i ≤ diam`, for every graph.
* `SimpleGraph.intersectionB_pos`: `b_i > 0` for `i < diam`, for every graph;
  `SimpleGraph.intersectionB_eq_zero`: `b_i = 0` for `i ≥ diam` on a graph of finite diameter.
* `SimpleGraph.IsDistanceRegular.intersectionB_antitone`,
  `SimpleGraph.IsDistanceRegular.intersectionC_monotoneOn`: `b_(i+1) ≤ b_i`, and `c_i ≤ c_(i+1)`
  for `i < diam`.
* `SimpleGraph.IsDistanceRegular.card_dist_eq_sphereCount`: every vertex has `k_i` vertices at
  distance `i`; and `SimpleGraph.IsDistanceRegular.sphereCount_succ_mul_intersectionC`:
  `k_(i+1) c_(i+1) = k_i b_i`; `SimpleGraph.IsDistanceRegular.sphereCount_zero`,
  `SimpleGraph.IsDistanceRegular.sphereCount_one`: `k_0 = 1` and `k_1 = b_0`.
* `SimpleGraph.IsDistanceRegular.sphereCount_mul_intersectionCount_comm`:
  `k_i p_(ij) = k_j p_(ji)` for the counts `p_(ij) = intersectionCount i j`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.1,
  p. 177.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, §1.2, pp. 17–18.
* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, §4.1.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite graph is **distance-regular** when it is connected and, for vertices `x`, `y` at
distance `h`, the number `c_h` of neighbours of `y` at distance `h - 1` from `x` and the number
`b_h` of neighbours of `y` at distance `h + 1` from `x` depend only on `h`. -/
def IsDistanceRegular : Prop :=
  G.Connected ∧ ∀ x y x' y' : V, G.dist x y = G.dist x' y' →
    #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} =
        #{z | G.Adj y' z ∧ G.dist x' z + 1 = G.dist x' y'} ∧
      #{z | G.Adj y z ∧ G.dist x z = G.dist x y + 1} =
        #{z | G.Adj y' z ∧ G.dist x' z = G.dist x' y' + 1}

/-- The largest number, over the pairs `(x, y)` with `dist x y = i`, of neighbours of `y` at
distance `j` from `x`, and `0` if no pair is at distance `i`. On a distance-regular graph the
count does not depend on the pair
(`SimpleGraph.IsDistanceRegular.card_adj_dist_eq_intersectionCount`). -/
noncomputable def intersectionCount (i j : ℕ) : ℕ :=
  univ.sup fun p : V × V ↦
    if G.dist p.1 p.2 = i then #{z | G.Adj p.2 z ∧ G.dist p.1 z = j} else 0

/-- The intersection number `b_i`: the count of neighbours one step further away. -/
noncomputable def intersectionB (i : ℕ) : ℕ := G.intersectionCount i (i + 1)

/-- The intersection number `a_i`: the count of neighbours at the same distance. -/
noncomputable def intersectionA (i : ℕ) : ℕ := G.intersectionCount i i

/-- The intersection number `c_i`: the count of neighbours one step closer. With natural
subtraction `c_0` counts neighbours at distance `0`, so `c_0 = 0` on a connected graph. -/
noncomputable def intersectionC (i : ℕ) : ℕ := G.intersectionCount i (i - 1)

omit [DecidableRel G.Adj] in
/-- The average number `k_i` of vertices at distance `i` from a vertex: the number of ordered
pairs at distance `i` divided by the number of vertices (natural division, exact on a
distance-regular graph by `SimpleGraph.IsDistanceRegular.card_dist_eq_sphereCount`). -/
noncomputable def sphereCount (i : ℕ) : ℕ := #{p : V × V | G.dist p.1 p.2 = i} / Fintype.card V

theorem intersectionB_def (i : ℕ) : G.intersectionB i = G.intersectionCount i (i + 1) := (rfl)

theorem intersectionA_def (i : ℕ) : G.intersectionA i = G.intersectionCount i i := (rfl)

theorem intersectionC_def (i : ℕ) : G.intersectionC i = G.intersectionCount i (i - 1) := (rfl)

omit [DecidableRel G.Adj] in
theorem sphereCount_def (i : ℕ) :
    G.sphereCount i = #{p : V × V | G.dist p.1 p.2 = i} / Fintype.card V := (rfl)

theorem isDistanceRegular_def :
    G.IsDistanceRegular ↔ G.Connected ∧ ∀ x y x' y' : V, G.dist x y = G.dist x' y' →
      #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} =
          #{z | G.Adj y' z ∧ G.dist x' z + 1 = G.dist x' y'} ∧
        #{z | G.Adj y z ∧ G.dist x z = G.dist x y + 1} =
          #{z | G.Adj y' z ∧ G.dist x' z = G.dist x' y' + 1} := (Iff.rfl)

variable {G}

namespace Iso

/-- A graph isomorphism transports the number of neighbours satisfying a distance predicate. -/
theorem card_filter_adj_dist_eq {W : Type*} {H : SimpleGraph W}
    [Fintype W] [DecidableRel H.Adj]
    (φ : G ≃g H) (x y : V) (p : ℕ → Prop) [DecidablePred p] :
    #{z | G.Adj y z ∧ p (G.dist x z)} =
      #{w | H.Adj (φ y) w ∧ p (H.dist (φ x) w)} := by
  refine card_equiv φ.toEquiv (fun z ↦ ?_)
  simp only [mem_filter, mem_univ, true_and, RelIso.coe_fn_toEquiv,
    φ.map_adj_iff, φ.dist_eq]

end Iso

/-- Each pair at distance `i` has at most `intersectionCount i j` neighbours of its second vertex
at distance `j` from its first. -/
theorem card_adj_dist_le_intersectionCount (x y : V) (j : ℕ) :
    #{z | G.Adj y z ∧ G.dist x z = j} ≤ G.intersectionCount (G.dist x y) j := by
  refine le_trans ?_ (le_sup (f := fun p : V × V ↦ if G.dist p.1 p.2 = G.dist x y then
    #{z | G.Adj p.2 z ∧ G.dist p.1 z = j} else 0) (mem_univ (x, y)))
  simp

/-- `intersectionCount i j` is at most `n` exactly when every pair at distance `i` has at most `n`
neighbours of its second vertex at distance `j` from its first. -/
theorem intersectionCount_le_iff {i j n : ℕ} :
    G.intersectionCount i j ≤ n ↔
      ∀ x y, G.dist x y = i → #{z | G.Adj y z ∧ G.dist x z = j} ≤ n := by
  refine ⟨fun h x y hxy ↦ (card_adj_dist_le_intersectionCount x y j).trans (by rwa [hxy]),
    fun h ↦ ?_⟩
  refine Finset.sup_le fun p _ ↦ ?_
  split_ifs with hp
  · exact h p.1 p.2 hp
  · exact Nat.zero_le n

/-- `intersectionCount i j = 0` unless `j` is `i - 1`, `i` or `i + 1`: the distances from `x` of
`y` and of a neighbour of `y` differ by at most `1`. -/
theorem intersectionCount_eq_zero {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) :
    G.intersectionCount i j = 0 := by
  refine Nat.eq_zero_of_le_zero (intersectionCount_le_iff.2 fun x y hxy ↦ ?_)
  refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ ⟨hz, hzj⟩ ↦ ?_)).le
  subst hxy hzj
  rcases hz.diff_dist_adj (u := x) with h' | h' | h' <;> omega

/-- On a preconnected graph, `c_0 = 0`: no neighbour of `x` is at distance `0` from `x`. -/
theorem Preconnected.intersectionC_zero (hG : G.Preconnected) : G.intersectionC 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (intersectionCount_le_iff.2 fun x y hxy ↦ ?_)
  rw [(hG x y).dist_eq_zero_iff] at hxy
  subst hxy
  refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ ⟨hxz, h⟩ ↦ ?_)).le
  exact hxz.ne (((hG x z).dist_eq_zero_iff).1 h)

/-- `c_i > 0` for `0 < i ≤ diam`: a vertex at distance `i` from `x` has a neighbour one step
closer to `x`. -/
theorem intersectionC_pos {i : ℕ} (h0 : i ≠ 0) (hi : i ≤ G.diam) : 0 < G.intersectionC i := by
  have := nontrivial_of_diam_ne_zero (by omega : G.diam ≠ 0)
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hi
  obtain ⟨u, hu, hxu⟩ := exists_adj_dist_add_one_eq (hxy ▸ h0 : G.dist x y ≠ 0)
  refine lt_of_lt_of_le ?_ (hxy ▸ card_adj_dist_le_intersectionCount x y (i - 1))
  exact card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ u, hu.symm, by omega⟩⟩

/-- `c_1 = 1` when the diameter is at least `1`: the only neighbour of `y` at distance `0` from a
neighbour `x` of `y` is `x` itself. -/
theorem intersectionC_one (hd : 1 ≤ G.diam) : G.intersectionC 1 = 1 := by
  refine le_antisymm (intersectionCount_le_iff.2 fun x y hxy ↦ ?_)
    (intersectionC_pos one_ne_zero hd)
  have hxy' : G.Adj x y := dist_eq_one_iff_adj.1 hxy
  refine card_le_one.2 fun z hz w hw ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Nat.sub_self] at hz hw
  have hz' := ((hxy'.reachable.trans hz.1.reachable).dist_eq_zero_iff).1 hz.2
  have hw' := ((hxy'.reachable.trans hw.1.reachable).dist_eq_zero_iff).1 hw.2
  rw [← hz', ← hw']

/-- `b_i > 0` for `i < diam`: a vertex at distance `i + 1` from `x` has a neighbour at distance `i`
from `x`, and that neighbour has a neighbour one step further from `x`. -/
theorem intersectionB_pos {i : ℕ} (hi : i < G.diam) : 0 < G.intersectionB i := by
  have := nontrivial_of_diam_ne_zero (by omega : G.diam ≠ 0)
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam (Nat.succ_le_of_lt hi)
  obtain ⟨u, hu, hxu⟩ := exists_adj_dist_add_one_eq (by omega : G.dist x y ≠ 0)
  obtain rfl : G.dist x u = i := by omega
  refine lt_of_lt_of_le ?_ (card_adj_dist_le_intersectionCount x u (G.dist x u + 1))
  exact card_pos.2 ⟨y, by simp [hu, hxu]⟩

/-- `b_i = 0` for `i ≥ diam` on a graph of finite extended diameter: no vertex is farther than
the diameter. -/
theorem intersectionB_eq_zero (hG : G.ediam ≠ ⊤) {i : ℕ} (hi : G.diam ≤ i) :
    G.intersectionB i = 0 := by
  refine Nat.eq_zero_of_le_zero (intersectionCount_le_iff.2 fun x y _ ↦ ?_)
  refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ ⟨_, h⟩ ↦ ?_)).le
  have := dist_le_diam hG (u := x) (v := z)
  rw [h] at this
  omega

namespace IsDistanceRegular

variable (hG : G.IsDistanceRegular)
include hG

/-- A distance-regular graph is connected. -/
theorem connected : G.Connected := hG.1

/-- A distance-regular graph has finite extended diameter. -/
theorem ediam_ne_top : G.ediam ≠ ⊤ :=
  have := hG.connected.nonempty
  connected_iff_ediam_ne_top.1 hG.connected

/-- In a distance-regular graph the number of neighbours of `y` at distance `j` from `x` depends
only on `j` and the distance of `x` and `y`. -/
private theorem card_adj_dist_congr {x y x' y' : V} (h : G.dist x y = G.dist x' y') (j : ℕ) :
    #{z | G.Adj y z ∧ G.dist x z = j} = #{z | G.Adj y' z ∧ G.dist x' z = j} := by
  obtain ⟨hc, hb⟩ := hG.2 x y x' y' h
  have hdeg : G.degree y = G.degree y' := by
    rw [← card_adj_dist_eq_one_eq_degree, ← card_adj_dist_eq_one_eq_degree]
    simpa only [dist_self, zero_add] using (hG.2 y y y' y' (by simp)).2
  -- Rewrite the count at `j` as the count `c` (if `j + 1` is the distance) or `b` (if `j` is one
  -- more than the distance).
  have hcj : ∀ x y : V, j + 1 = G.dist x y → #{z | G.Adj y z ∧ G.dist x z = j} =
      #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} := fun x y h ↦
    congrArg card (filter_congr fun z _ ↦ and_congr_right fun _ ↦ by omega)
  have hbj : ∀ x y : V, j = G.dist x y + 1 → #{z | G.Adj y z ∧ G.dist x z = j} =
      #{z | G.Adj y z ∧ G.dist x z = G.dist x y + 1} := fun x y h ↦ by rw [h]
  by_cases h1 : j + 1 = G.dist x y
  · rw [hcj x y h1, hcj x' y' (h1.trans h), hc]
  by_cases h3 : j = G.dist x y + 1
  · rw [hbj x y h3, hbj x' y' (h3.trans (by rw [h])), hb]
  by_cases h2 : j = G.dist x y
  · -- The count at the distance itself is the degree minus the counts `c` and `b`.
    have e := card_adj_dist_add_card_add_card_eq_degree (G := G) x y
    have e' := card_adj_dist_add_card_add_card_eq_degree (G := G) x' y'
    subst h2
    rw [h] at e hc hb ⊢
    omega
  · have hij : G.dist x y + 1 < j ∨ j + 1 < G.dist x y := by omega
    have e := card_adj_dist_le_intersectionCount (G := G) x y j
    have e' := card_adj_dist_le_intersectionCount (G := G) x' y' j
    rw [intersectionCount_eq_zero hij] at e
    rw [← h, intersectionCount_eq_zero hij] at e'
    omega

/-- **The intersection numbers.** In a distance-regular graph, for vertices `x`, `y`, the vertex
`y` has `intersectionCount (dist x y) j` neighbours at distance `j` from `x`. -/
theorem card_adj_dist_eq_intersectionCount (x y : V) (j : ℕ) :
    #{z | G.Adj y z ∧ G.dist x z = j} = G.intersectionCount (G.dist x y) j :=
  le_antisymm (card_adj_dist_le_intersectionCount x y j) <| intersectionCount_le_iff.2
    fun _ _ h ↦ (hG.card_adj_dist_congr h j).le

end IsDistanceRegular

/-- A graph is distance-regular exactly when it is connected and, for every `j`, the number of
neighbours of `y` at distance `j` from `x` depends only on the distance from `x` to `y`. -/
theorem isDistanceRegular_iff_card_adj_dist_eq :
    G.IsDistanceRegular ↔ G.Connected ∧ ∀ x y x' y' : V, G.dist x y = G.dist x' y' → ∀ j,
      #{z | G.Adj y z ∧ G.dist x z = j} = #{z | G.Adj y' z ∧ G.dist x' z = j} := by
  refine ⟨fun hG ↦ ⟨hG.connected, fun x y x' y' h j ↦ ?_⟩, fun ⟨hc, hG⟩ ↦ ?_⟩
  · rw [hG.card_adj_dist_eq_intersectionCount, hG.card_adj_dist_eq_intersectionCount, h]
  refine (isDistanceRegular_def G).2 ⟨hc, fun x y x' y' h ↦
    ⟨?_, by simpa only [h] using hG x y x' y' h (G.dist x y + 1)⟩⟩
  rw [card_adj_dist_add_one_eq_card_sub_one (hc x y),
    card_adj_dist_add_one_eq_card_sub_one (hc x' y')]
  simpa only [h] using hG x y x' y' h (G.dist x y - 1)

namespace IsDistanceRegular

variable (hG : G.IsDistanceRegular)
include hG

/-- In a distance-regular graph `y` has `b_i` neighbours at distance `i + 1` from `x`, where
`i = dist x y`. -/
theorem card_adj_dist_eq_add_one_eq_intersectionB (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z = G.dist x y + 1} = G.intersectionB (G.dist x y) :=
  hG.card_adj_dist_eq_intersectionCount x y _

/-- In a distance-regular graph `y` has `a_i` neighbours at distance `i` from `x`, where
`i = dist x y`. -/
theorem card_adj_dist_eq_intersectionA (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z = G.dist x y} = G.intersectionA (G.dist x y) :=
  hG.card_adj_dist_eq_intersectionCount x y _

/-- In a distance-regular graph `y` has `c_i` neighbours at distance `i - 1` from `x`, where
`i = dist x y`. -/
theorem card_adj_dist_eq_sub_one_eq_intersectionC (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z = G.dist x y - 1} = G.intersectionC (G.dist x y) :=
  hG.card_adj_dist_eq_intersectionCount x y _

/-- A distance-regular graph is regular of degree `b_0`. -/
theorem isRegularOfDegree : G.IsRegularOfDegree (G.intersectionB 0) := fun v ↦ by
  rw [← card_adj_dist_eq_one_eq_degree, hG.card_adj_dist_eq_intersectionCount, dist_self,
    intersectionB_def]

/-- **Parameter identities.** In a distance-regular graph `a_i + b_i + c_i = b_0` for every
`i ≤ diam`. -/
theorem intersectionA_add_intersectionB_add_intersectionC {i : ℕ} (hi : i ≤ G.diam) :
    G.intersectionA i + G.intersectionB i + G.intersectionC i = G.intersectionB 0 := by
  have := hG.connected.nonempty
  obtain ⟨x, y, rfl⟩ := exists_dist_eq_of_le_diam hi
  have e := card_adj_dist_add_card_add_card_eq_degree (G := G) x y
  rw [card_adj_dist_add_one_eq_card_sub_one (hG.connected.preconnected x y),
    hG.card_adj_dist_eq_sub_one_eq_intersectionC, hG.card_adj_dist_eq_intersectionA,
    hG.card_adj_dist_eq_add_one_eq_intersectionB, hG.isRegularOfDegree.degree_eq] at e
  omega

/-- In a distance-regular graph `b_(i+1) ≤ b_i` for every `i`. -/
theorem intersectionB_antitone : Antitone G.intersectionB := by
  have := hG.connected.nonempty
  refine antitone_nat_of_succ_le fun i ↦ ?_
  by_cases hi : i + 1 ≤ G.diam
  · -- For `x`, `y` at distance `i + 1` and a neighbour `u` of `x` at distance `i` from `y`, every
    -- neighbour of `y` at distance `i + 2` from `x` is at distance `i + 1` from `u`.
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hi
    obtain ⟨u, hxu, huy⟩ := exists_adj_dist_eq hxy
    rw [← hxy, ← hG.card_adj_dist_eq_add_one_eq_intersectionB, ← huy,
      ← hG.card_adj_dist_eq_add_one_eq_intersectionB]
    refine card_le_card fun z hz ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have h1 := hG.connected.dist_triangle (u := u) (v := y) (w := z)
    have h2 := hG.connected.dist_triangle (u := x) (v := u) (w := z)
    rw [dist_eq_one_iff_adj.2 hz.1] at h1
    rw [dist_eq_one_iff_adj.2 hxu] at h2
    exact ⟨hz.1, by omega⟩
  · rw [intersectionB_eq_zero hG.ediam_ne_top (by omega)]
    exact Nat.zero_le _

/-- In a distance-regular graph `c_i ≤ c_(i+1)` for `i < diam`. -/
theorem intersectionC_monotoneOn : MonotoneOn G.intersectionC (Set.Iic G.diam) := by
  have := hG.connected.nonempty
  refine monotoneOn_of_le_succ Set.ordConnected_Iic fun i _ _ hi ↦ ?_
  rw [Order.succ_eq_add_one, Set.mem_Iic] at hi
  rw [Order.succ_eq_add_one]
  obtain rfl | hi0 := eq_or_ne i 0
  · rw [hG.connected.preconnected.intersectionC_zero]
    exact Nat.zero_le _
  -- For `x`, `y` at distance `i + 1` and a neighbour `u` of `x` at distance `i` from `y`, every
  -- neighbour of `y` at distance `i - 1` from `u` is at distance `i` from `x`.
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hi
  obtain ⟨u, hxu, huy⟩ := exists_adj_dist_eq hxy
  rw [← hxy, ← hG.card_adj_dist_eq_sub_one_eq_intersectionC, ← huy,
    ← hG.card_adj_dist_eq_sub_one_eq_intersectionC]
  refine card_le_card fun z hz ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  have h1 := hG.connected.dist_triangle (u := x) (v := u) (w := z)
  have h2 := hG.connected.dist_triangle (u := x) (v := z) (w := y)
  rw [dist_eq_one_iff_adj.2 hxu] at h1
  rw [dist_eq_one_iff_adj.2 hz.1.symm] at h2
  exact ⟨hz.1, by omega⟩

/-- Counting the edges between the vertices at distance `i + 1` and at distance `i` from `x`:
`#S_(i+1)(x) c_(i+1) = #S_i(x) b_i`. -/
private theorem card_dist_succ_mul (x : V) (i : ℕ) :
    #{y | G.dist x y = i + 1} * G.intersectionC (i + 1) =
      #{y | G.dist x y = i} * G.intersectionB i := by
  refine card_mul_eq_card_mul G.Adj (fun y hy ↦ ?_) fun z hz ↦ ?_
  · have h := hG.card_adj_dist_eq_sub_one_eq_intersectionC x y
    rw [(mem_filter.1 hy).2, Nat.add_sub_cancel] at h
    rw [bipartiteAbove, filter_filter, ← h]
    exact congrArg card (filter_congr fun z _ ↦ and_comm)
  · rw [mem_filter] at hz
    rw [bipartiteBelow, filter_filter, ← hz.2, ← hG.card_adj_dist_eq_add_one_eq_intersectionB]
    exact congrArg card (filter_congr fun y _ ↦ by rw [adj_comm, and_comm])

/-- In a distance-regular graph the number of vertices at distance `i` from `x` does not depend
on `x`. -/
private theorem card_dist_eq_card_dist (x x' : V) (i : ℕ) :
    #{y | G.dist x y = i} = #{y | G.dist x' y = i} := by
  induction i with
  | zero =>
    rw [hG.connected.preconnected.card_dist_eq_zero_eq_one,
      hG.connected.preconnected.card_dist_eq_zero_eq_one]
  | succ i ih =>
    obtain hc | hc := eq_or_ne (G.intersectionC (i + 1)) 0
    · -- No vertex is at distance `i + 1`: it would have a neighbour one step closer.
      have h : ∀ x : V, #{y | G.dist x y = i + 1} = 0 := fun x ↦
        card_eq_zero.2 <| filter_eq_empty_iff.2 fun y _ hy ↦ by
          obtain ⟨u, hu, hxu⟩ := exists_adj_dist_add_one_eq (G := G) (x := x) (v := y)
            (by omega)
          have := hG.card_adj_dist_eq_sub_one_eq_intersectionC x y
          rw [hy, hc, Nat.add_sub_cancel, card_eq_zero, filter_eq_empty_iff] at this
          exact this (mem_univ u) ⟨hu.symm, by omega⟩
      rw [h, h]
    · exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hc) <| by
        rw [hG.card_dist_succ_mul, hG.card_dist_succ_mul, ih]

/-- **Sphere sizes.** In a distance-regular graph every vertex has `k_i` vertices at distance
`i`. -/
theorem card_dist_eq_sphereCount (x : V) (i : ℕ) : #{y | G.dist x y = i} = G.sphereCount i := by
  have hpairs : #{p : V × V | G.dist p.1 p.2 = i} = Fintype.card V * #{y | G.dist x y = i} := by
    rw [card_filter, Fintype.sum_prod_type]
    simp_rw [← card_filter]
    rw [Finset.sum_congr rfl fun x' _ ↦ hG.card_dist_eq_card_dist x' x i, sum_const, card_univ,
      smul_eq_mul]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  rw [sphereCount_def, hpairs, Nat.mul_div_cancel_left _ this]

/-- **Sphere sizes.** In a distance-regular graph `k_(i+1) c_(i+1) = k_i b_i`. -/
theorem sphereCount_succ_mul_intersectionC (i : ℕ) :
    G.sphereCount (i + 1) * G.intersectionC (i + 1) = G.sphereCount i * G.intersectionB i := by
  obtain ⟨x⟩ := hG.connected.nonempty
  rw [← hG.card_dist_eq_sphereCount x, ← hG.card_dist_eq_sphereCount x, hG.card_dist_succ_mul]

/-- In a distance-regular graph `k_0 = 1`: the only vertex at distance `0` from `x` is `x`. -/
theorem sphereCount_zero : G.sphereCount 0 = 1 := by
  obtain ⟨x⟩ := hG.connected.nonempty
  rw [← hG.card_dist_eq_sphereCount x, hG.connected.preconnected.card_dist_eq_zero_eq_one]

/-- In a distance-regular graph `k_1 = b_0`: the vertices at distance `1` from `x` are its
neighbours. -/
theorem sphereCount_one : G.sphereCount 1 = G.intersectionB 0 := by
  obtain ⟨x⟩ := hG.connected.nonempty
  rw [← hG.card_dist_eq_sphereCount x, card_dist_eq_one_eq_degree, hG.isRegularOfDegree.degree_eq]

/-- In a distance-regular graph `k_i p_(ij) = k_j p_(ji)` for the counts
`p_(ij) = intersectionCount i j`, for all `i` and `j`: both sides count the ordered pairs
`(y, z)` of adjacent vertices with `y` at distance `i` and `z` at distance `j` from a fixed
vertex. -/
theorem sphereCount_mul_intersectionCount_comm (i j : ℕ) :
    G.sphereCount i * G.intersectionCount i j = G.sphereCount j * G.intersectionCount j i := by
  have key (i : ℕ) : G.sphereCount i * G.intersectionCount i (i + 1) =
      G.sphereCount (i + 1) * G.intersectionCount (i + 1) i := by
    have h := hG.sphereCount_succ_mul_intersectionC i
    rw [intersectionC_def, intersectionB_def, Nat.add_sub_cancel] at h
    exact h.symm
  obtain rfl | rfl | rfl | h :=
    (by omega : j = i + 1 ∨ i = j + 1 ∨ i = j ∨ (i + 1 < j ∨ j + 1 < i))
  · exact key i
  · exact (key j).symm
  · rfl
  · rw [intersectionCount_eq_zero h, intersectionCount_eq_zero h.symm, mul_zero, mul_zero]

end IsDistanceRegular

end SimpleGraph
