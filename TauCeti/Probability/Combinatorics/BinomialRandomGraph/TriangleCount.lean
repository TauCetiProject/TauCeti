/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Combinatorics.SimpleGraph.Clique.Triangle.Count
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Data.Finset.Powerset
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# The triangle count of the binomial random graph

On a finite vertex type of size `n`, a set `s` of vertices is a clique of `G(V, p)` with
probability `p ^ C(#s, 2)`, and two sets `s` and `t` are both cliques with probability
`p ^ (C(#s, 2) + C(#t, 2) - C(#(s ∩ t), 2))`
(`SimpleGraph.binomialRandom_real_setOf_isClique_and_isClique`).
For the triangle count `T`, with `q = p³`, this gives the mean `E T = C(n, 3) q` and the variance

  `Var T = C(n, 3) q (1 - q + 3 (n - 3) p² (1 - p))`.

Two triangles are correlated only when they share an edge, that is, two vertices. A triangle
shares exactly two vertices with `3 (n - 3)` others, each pair covering five edges, so that the
covariance is `p⁵ - p⁶`; with itself the covariance is `q (1 - q)`.

## Main results

* `SimpleGraph.integral_triangleCount`: the mean of the triangle count;
* `SimpleGraph.variance_triangleCount`: the variance of the triangle count, and
  `SimpleGraph.variance_triangleCount_pos`: it is positive for `n ≥ 3` and `0 < p < 1`;
* `SimpleGraph.choose_three_mul_le_variance_triangleCount`: the lower bound
  `C(n, 3) (3 n - 8) p⁵ (1 - p)` on the variance.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, §3.2.1,
  pp. 15–16.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset

namespace SimpleGraph

variable {V : Type*} (p : I)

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
  rw [TauCeti.covariance_indicator_one MeasurableSet.of_discrete.nullMeasurableSet
    MeasurableSet.of_discrete.nullMeasurableSet, ← Set.ofPred_and,
    binomialRandom_real_setOf_isClique_and_isClique, binomialRandom_real_setOf_isClique,
    binomialRandom_real_setOf_isClique, hs, ht, ← pow_add]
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

/-- A lower bound on the variance of the triangle count of `G(V, p)`, of order `n⁴ p⁵ (1 - p)`:
`C(n, 3) (3 n - 8) p⁵ (1 - p) ≤ Var T`. -/
theorem choose_three_mul_le_variance_triangleCount :
    ((Fintype.card V).choose 3 : ℝ) * (3 * Fintype.card V - 8) * (p : ℝ) ^ 5 * (1 - p) ≤
      Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)] := by
  rw [variance_triangleCount]
  have hp₀ : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp₁ : 0 ≤ 1 - (p : ℝ) := one_sub_nonneg p
  have h : 0 ≤ ((Fintype.card V).choose 3 : ℝ) * (p : ℝ) ^ 3 * ((1 - p) * (1 + p)) := by
    positivity
  linear_combination h

end SimpleGraph
