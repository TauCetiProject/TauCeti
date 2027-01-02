/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound
public import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Basic
import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.FeitHigman

/-!
# Equality in the bipartite Moore bound

A finite graph with all degrees at least `k` and extended girth `2m` has at least
`2 ∑_(i < m) (k - 1)^i` vertices when `k ≥ 1` (`SimpleGraph.bipartiteMooreBound_le_card`). This file
proves that a graph attaining the bound is a generalized `m`-gon: it is connected and bipartite, of
diameter `m`. For `k = 3` the graph `K_{3,3}`, the Heawood graph and Tutte's `8`-cage are examples,
with `m = 2, 3, 4`. For `k = 2` the graph is the cycle of length `2m`, so every `m ≥ 2` occurs.

For `k ≥ 1` such a graph is `k`-regular
(`SimpleGraph.isRegularOfDegree_of_card_le_bipartiteMooreBound`), so every `2`-colouring has order
`(k - 1, k - 1)`. For `k ≥ 3` the Feit–Higman theorem then restricts the girth: `m` is `2`, `3`, `4`
or `6`.

## Main results

* `SimpleGraph.isGeneralizedPolygon_of_card_le_bipartiteMooreBound`: a finite graph with all degrees
  at least `k`, extended girth `2m` and at most `bipartiteMooreBound k m` vertices is a generalized
  `m`-gon.
* `SimpleGraph.isGeneralizedPolygon_of_isRegularOfDegree_of_card_le_bipartiteMooreBound`: a
  `k`-regular graph, `k ≥ 3`, of extended girth `2m` with at most `bipartiteMooreBound k m`
  vertices is a generalized `m`-gon of order `(k - 1, k - 1)`, and `m ∈ {2, 3, 4, 6}`.
* `SimpleGraph.hasOrder_of_card_le_bipartiteMooreBound` and
  `SimpleGraph.mem_of_card_le_bipartiteMooreBound`: the order, for `k ≥ 1`, and the restriction on
  `m`, for `k ≥ 3`, when the degrees are only assumed to be at least `k`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993,
  Proposition 23.1 (2), p. 180, and Theorem 23.6, p. 185.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §12.9, p. 182.
-/

public section

open TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {k m : ℕ}

/-- **The equality case of the bipartite Moore bound.** A finite graph with all degrees at least
`k`, extended girth `2m` and at most `2 ∑_(i < m) (k - 1)^i` vertices is a generalized `m`-gon.
For `k ≤ 1` no graph satisfies the hypotheses, since the bound is then at most `2`. -/
theorem isGeneralizedPolygon_of_card_le_bipartiteMooreBound (hdeg : ∀ v, k ≤ G.degree v)
    (hg : G.egirth = (2 * m : ℕ)) (hcard : Fintype.card V ≤ bipartiteMooreBound k m) :
    G.IsGeneralizedPolygon m := by
  have hcyc : ¬G.IsAcyclic := by
    rw [← egirth_eq_top, hg]
    exact ENat.natCast_ne_top _
  have h2 : 2 ≤ m := by
    have h3 : (3 : ℕ∞) ≤ (2 * m : ℕ) := hg ▸ G.three_le_egirth
    have : 3 ≤ 2 * m := by exact_mod_cast h3
    omega
  -- Every vertex is nearer to one end of each edge, at distance less than `m`.
  have key {x y : V} (hxy : G.Adj x y) (v : V) :=
    dist_lt_and_dist_eq_add_one_or_of_card_le_bipartiteMooreBound hdeg hg.ge hcard hxy v
  obtain ⟨x, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.1 hcyc
  have hxy := c.adj_snd hc.not_nil
  have hconn : G.Connected := connected_iff_exists_forall_reachable _ |>.2 ⟨x, fun v ↦ by
    rcases key hxy v with ⟨-, h⟩ | ⟨-, h⟩
    · exact hxy.reachable.trans (.of_dist_ne_zero (by omega))
    · exact .of_dist_ne_zero (by omega)⟩
  have : Nontrivial V := hxy.nontrivial
  have hdist (u v : V) : G.dist u v ≤ m := by
    obtain ⟨w, huw⟩ := hconn.preconnected.exists_adj_of_nontrivial u
    rcases key huw v with h | h <;> omega
  have htop := connected_iff_ediam_ne_top.1 hconn
  refine ⟨h2, hconn, ⟨G.recolorOfEquiv finTwoEquiv.symm
    (.mk (fun v ↦ decide (Even (G.dist x v))) fun {v w} hvw heq ↦ ?_)⟩, ?_, hg⟩
  · -- The distances from `x` to the ends of an edge differ by one, so their parities differ.
    have h := key hvw x
    rw [dist_comm (v := x), dist_comm (v := x)] at h
    rw [decide_eq_decide, Nat.even_iff, Nat.even_iff] at heq
    omega
  · obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    refine le_antisymm (huv ▸ hdist u v) ?_
    have h := girth_le_two_mul_diam_add_one htop
    rw [(girth_eq_iff_of_not_isAcyclic hcyc).2 hg] at h
    omega

/-- **The even equality case of the bipartite Moore bound.** A `k`-regular graph, `k ≥ 3`, of
extended girth `2m` with at most `bipartiteMooreBound k m` vertices is a generalized `m`-gon of
order `(k - 1, k - 1)`, and `m ∈ {2, 3, 4, 6}`. -/
theorem isGeneralizedPolygon_of_isRegularOfDegree_of_card_le_bipartiteMooreBound
    (hk : G.IsRegularOfDegree k) (hk3 : 3 ≤ k) (hg : G.egirth = (2 * m : ℕ))
    (hcard : Fintype.card V ≤ bipartiteMooreBound k m) :
    G.IsGeneralizedPolygon m ∧ m ∈ ({2, 3, 4, 6} : Finset ℕ) ∧
      ∀ c : G.Coloring Bool, G.HasOrder c (k - 1) (k - 1) := by
  classical
  have hP := isGeneralizedPolygon_of_card_le_bipartiteMooreBound
    (fun v ↦ (hk.degree_eq v).ge) hg hcard
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  refine ⟨hP, hP.mem_of_isRegularOfDegree (fun v ↦ ?_) hk3,
    fun c ↦ HasOrder.of_isRegularOfDegree (c := c) hk⟩
  -- `degree` depends on the `LocallyFinite` instance; both instances compute the same value.
  convert hk.degree_eq v

/-- A finite graph with all degrees at least `k ≥ 1`, extended girth at least `2m` and at most
`2 ∑_(i < m) (k - 1)^i` vertices has order `(k - 1, k - 1)` for every `2`-colouring. -/
theorem hasOrder_of_card_le_bipartiteMooreBound (hk : 1 ≤ k) (hdeg : ∀ v, k ≤ G.degree v)
    (hg : ((2 * m : ℕ) : ℕ∞) ≤ G.egirth) (hcard : Fintype.card V ≤ bipartiteMooreBound k m)
    (c : G.Coloring Bool) : G.HasOrder c (k - 1) (k - 1) := by
  have hreg := isRegularOfDegree_of_card_le_bipartiteMooreBound hk hdeg hg hcard
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact HasOrder.of_isRegularOfDegree hreg

/-- **The bipartite Moore bound is attained only for `m ∈ {2, 3, 4, 6}`.** If a finite graph with
all degrees at least `k ≥ 3` and extended girth `2m` has at most `2 ∑_(i < m) (k - 1)^i` vertices,
then `m ∈ {2, 3, 4, 6}`. For `k = 2` the cycle of length `2m` attains the bound for every `m ≥ 2`.
-/
theorem mem_of_card_le_bipartiteMooreBound (hk : 3 ≤ k) (hdeg : ∀ v, k ≤ G.degree v)
    (hg : G.egirth = (2 * m : ℕ)) (hcard : Fintype.card V ≤ bipartiteMooreBound k m) :
    m ∈ ({2, 3, 4, 6} : Finset ℕ) :=
  (isGeneralizedPolygon_of_isRegularOfDegree_of_card_le_bipartiteMooreBound
    (isRegularOfDegree_of_card_le_bipartiteMooreBound (by omega) hdeg hg.ge hcard) hk hg hcard).2.1

end SimpleGraph
