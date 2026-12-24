/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Combinatorics.SimpleGraph.Clique.TriangleCount
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Finset.Powerset
import TauCeti.Data.Finset.Sym

/-!
# Cliques and the triangle count of the binomial random graph

On a finite vertex type of size `n`, a set `s` of vertices is a clique of `G(V, p)` with
probability `p ^ C(#s, 2)`, one factor `p` for each pair of distinct vertices of `s`. Two sets `s`
and `t` are both cliques with probability `p ^ (C(#s, 2) + C(#t, 2) - C(#(s ∩ t), 2))`, since the
pairs that the two sets share are the pairs of `s ∩ t`.

For the triangle count `T`, with `q = p³`, this gives the mean `E T = C(n, 3) q` and the variance

  `Var T = C(n, 3) q (1 - q + 3 (n - 3) p² (1 - p))`.

Two triangles are correlated only when they share an edge, that is, two vertices. A triangle
shares exactly two vertices with `3 (n - 3)` others, each pair covering five edges, so that the
covariance is `p⁵ - p⁶`; with itself the covariance is `q (1 - q)`.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_isClique`: a set of vertices is a clique with
  probability `p ^ C(#s, 2)`;
* `SimpleGraph.binomialRandom_real_setOf_isClique_and_isClique`: the probability that two sets
  are both cliques;
* `SimpleGraph.integral_triangleCount`: the mean of the triangle count;
* `SimpleGraph.variance_triangleCount`: the variance of the triangle count, and
  `SimpleGraph.variance_triangleCount_pos`: it is positive for `n ≥ 3` and `0 < p < 1`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, §3.2.1,
  pp. 15–16.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset

namespace SimpleGraph

variable {V : Type*} (p : I)

/-- The pairs of distinct vertices of a finset are non-diagonal. -/
private theorem coe_filter_sym2_not_isDiag_subset [DecidableEq V] (s : Finset V) :
    (({e ∈ s.sym2 | ¬e.IsDiag} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ :=
  fun e he ↦ by simpa using (Finset.mem_filter.1 he).2

/-- A set `s` of vertices is a clique of `G(V, p)` with probability `p ^ C(#s, 2)`. -/
theorem binomialRandom_real_setOf_isClique [Countable V] (s : Finset V) :
    G(V, p).real {G | G.IsClique (s : Set V)} = (p : ℝ) ^ (#s).choose 2 := by
  classical
  have h := binomialRandom_real_setOf_subset_and_disjoint_edgeSet p
    (coe_filter_sym2_not_isDiag_subset s) (B := ∅) (by simp) (Finset.disjoint_empty_right _)
  rw [card_empty, pow_zero, mul_one, card_sym2_filter_not_isDiag] at h
  rw [← h]
  congr 1
  ext G
  simp [isClique_iff_filter_sym2_subset_edgeSet (s := s)]

/-- Two sets `s` and `t` of vertices are both cliques of `G(V, p)` with probability
`p ^ (C(#s, 2) + C(#t, 2) - C(#(s ∩ t), 2))`: the pairs shared by `s` and `t` are the pairs of
`s ∩ t`. -/
theorem binomialRandom_real_setOf_isClique_and_isClique [Countable V] [DecidableEq V]
    (s t : Finset V) :
    G(V, p).real {G | G.IsClique (s : Set V) ∧ G.IsClique (t : Set V)} =
      (p : ℝ) ^ ((#s).choose 2 + (#t).choose 2 - (#(s ∩ t)).choose 2) := by
  set E : Finset V → Finset (Sym2 V) := fun u ↦ {e ∈ u.sym2 | ¬e.IsDiag}
  have hE : E s ∩ E t = E (s ∩ t) := by
    simp only [E]
    rw [sym2_inter, filter_inter_distrib]
  have hset : {G : SimpleGraph V | G.IsClique (s : Set V) ∧ G.IsClique (t : Set V)} =
      {G | ((E s ∪ E t : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) G.edgeSet} := by
    ext G
    simp only [E, isClique_iff_filter_sym2_subset_edgeSet, coe_union, Set.union_subset_iff,
      coe_empty, Set.empty_disjoint, and_true, Set.mem_ofPred_eq]
  have hsub : ((E s ∪ E t : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    rw [coe_union]
    exact Set.union_subset (coe_filter_sym2_not_isDiag_subset s)
      (coe_filter_sym2_not_isDiag_subset t)
  rw [hset, binomialRandom_real_setOf_subset_and_disjoint_edgeSet p hsub (by simp)
    (Finset.disjoint_empty_right _), card_empty, pow_zero, mul_one, card_union, hE]
  simp only [E, card_sym2_filter_not_isDiag]

/-- The indicator that a set of vertices is a clique. -/
private noncomputable abbrev cliqueIndicator (s : Finset V) : SimpleGraph V → ℝ :=
  {G | G.IsClique (s : Set V)}.indicator 1

/-- The mean of a clique indicator is the probability of the clique. -/
private theorem integral_cliqueIndicator [Finite V] (s : Finset V) :
    ∫ G, cliqueIndicator s G ∂G(V, p) = (p : ℝ) ^ (#s).choose 2 := by
  rw [integral_indicator_one .of_discrete, binomialRandom_real_setOf_isClique]

/-- The covariance of the clique indicators of two three-element sets `s` and `t` is
`p ^ (6 - C(#(s ∩ t), 2)) - p ^ 6`. -/
private theorem covariance_cliqueIndicator [Finite V] [DecidableEq V] {s t : Finset V}
    (hs : #s = 3) (ht : #t = 3) :
    cov[cliqueIndicator s, cliqueIndicator t; G(V, p)] =
      (p : ℝ) ^ (6 - (#(s ∩ t)).choose 2) - (p : ℝ) ^ 6 := by
  rw [covariance_eq_sub .of_discrete .of_discrete, integral_cliqueIndicator,
    integral_cliqueIndicator, ← Set.inter_indicator_one, integral_indicator_one .of_discrete,
    ← Set.ofPred_and, binomialRandom_real_setOf_isClique_and_isClique, hs, ht, ← pow_add]
  norm_num

variable [Fintype V]

/-- For a three-element set `s`, the sum over all three-element sets `t` of the covariance of their
clique indicators is `3 (n - 3) (p⁵ - p⁶) + p³ - p⁶`. -/
private theorem sum_covariance_cliqueIndicator {s : Finset V} (hs : #s = 3) :
    ∑ t ∈ (univ : Finset V).powersetCard 3, cov[cliqueIndicator s, cliqueIndicator t; G(V, p)] =
      3 * (Fintype.card V - 3 : ℕ) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 6) + ((p : ℝ) ^ 3 - (p : ℝ) ^ 6) := by
  classical
  set S := (univ : Finset V).powersetCard 3
  set f : ℕ → ℝ := fun k ↦ (p : ℝ) ^ (6 - k.choose 2) - (p : ℝ) ^ 6
  have hcov : ∀ t ∈ S, cov[cliqueIndicator s, cliqueIndicator t; G(V, p)] = f #(t ∩ s) :=
    fun t ht ↦ by
      rw [covariance_cliqueIndicator p hs (mem_powersetCard.1 ht).2, inter_comm]
  have hmaps : ∀ t ∈ S, #(t ∩ s) ∈ range 4 := fun t ht ↦ mem_range.2 (Nat.lt_succ_of_le
    ((card_le_card inter_subset_left).trans (mem_powersetCard.1 ht).2.le))
  rw [sum_congr rfl hcov, ← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ range 4, ∑ t ∈ S with #(t ∩ s) = k, f #(t ∩ s) =
      (3 : ℕ).choose k * (Fintype.card V - 3 : ℕ).choose (3 - k) * f k := fun k hk ↦ by
    rw [sum_congr rfl fun t ht ↦ by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul,
      card_filter_powersetCard_card_inter _ _ (Nat.lt_succ_iff.1 (mem_range.1 hk)), univ_inter,
      hs, ← compl_eq_univ_sdiff, card_compl, hs]
    push_cast
    ring
  rw [sum_congr rfl hfib]
  simp [f, sum_range_succ]

/-- **The mean of the triangle count** of `G(V, p)`: with `n` vertices, `E T = C(n, 3) p³`. -/
theorem integral_triangleCount :
    ∫ G, (G.triangleCount : ℝ) ∂G(V, p) = ((Fintype.card V).choose 3 : ℝ) * (p : ℝ) ^ 3 := by
  simp_rw [triangleCount_eq_sum_indicator]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  rw [sum_congr rfl fun s hs ↦ by
    rw [integral_cliqueIndicator, (mem_powersetCard.1 hs).2]]
  simp [card_powersetCard]

/-- **The variance of the triangle count** of `G(V, p)`: with `n` vertices and `q = p³`,
`Var T = C(n, 3) q (1 - q + 3 (n - 3) p² (1 - p))`. -/
theorem variance_triangleCount :
    Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)] =
      ((Fintype.card V).choose 3 : ℝ) * (p : ℝ) ^ 3 *
        (1 - (p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p)) := by
  simp_rw [triangleCount_eq_sum_indicator]
  rw [variance_fun_sum' fun _ _ ↦ .of_discrete]
  rw [sum_congr rfl fun s hs ↦ sum_covariance_cliqueIndicator p (mem_powersetCard.1 hs).2,
    sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  rcases lt_or_ge (Fintype.card V) 3 with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  · rw [Nat.cast_sub h]
    push_cast
    ring

/-- The triangle count of `G(V, p)` has positive variance when there are at least three vertices
and `0 < p < 1`. -/
theorem variance_triangleCount_pos (hn : 3 ≤ Fintype.card V) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) : 0 < Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)] := by
  rw [variance_triangleCount]
  have hc : (0 : ℝ) < (Fintype.card V).choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hq : (p : ℝ) ^ 3 < 1 := pow_lt_one₀ hp₀.le hp₁ three_ne_zero
  have hn' : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 3 := sub_nonneg.2 (by exact_mod_cast hn)
  have := sub_pos.2 hp₁
  positivity

end SimpleGraph
