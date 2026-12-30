/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Combinatorics.SimpleGraph.IsolatedCount
public import TauCeti.Combinatorics.SimpleGraph.LeafCount
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ExtensionWitness
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.NeighborSet

/-!
# Moments of the vertices of degree one in `G(V, p)`

Let `n = |V|` and `r = 1 - p`. This file computes the first two moments of the number of vertices
of degree one of the binomial random graph `G(V, p)` on a finite vertex type, and of the number of
neighbours of degree one of a fixed vertex `v`, the vertices whose only neighbour is `v`. With
`e₁ = (n - 1) p r ^ (n - 2)`, the probability that a given vertex has degree one:

* the number `Dᵥ` of neighbours of degree one of `v` has mean `e₁` and second moment
  `e₁ + (n - 1) (n - 2) p ^ 2 r ^ (2 n - 5)`;
* the number `Y` of vertices of degree one has mean `n e₁` and variance
  `n e₁ (1 - e₁) + n (n - 1) (p r ^ (2 n - 4) + (n - 2) ^ 2 p ^ 2 r ^ (2 n - 5) - e₁ ^ 2)`.

These are the moments in the normal approximation of the number of isolated vertices of `G(V, p)`
by its size-bias coupling, which erases the edges at a uniformly chosen vertex `v`: this isolates
`v` and its `Dᵥ` neighbours of degree one, and `Y = ∑ᵥ Dᵥ` (Ross, *Fundamentals of Stein's
method*, Example 3.9 and Theorem 3.17).

The moments of the corresponding sums of indicators of the events `{G | G.neighborSet u = {v}}` are
computed in `TauCeti.Probability.Combinatorics.BinomialRandomGraph.NeighborSet` from the joint law
of the neighbour sets of two distinct vertices; this file states them for the counts
`SimpleGraph.leafNeighborCount` and `SimpleGraph.leafCount`.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_exists_neighborSet_eq_singleton`: a vertex has degree one
  with probability `e₁`;
* `SimpleGraph.integral_leafNeighborCount`, `SimpleGraph.integral_leafNeighborCount_sq`: the first
  two moments of `Dᵥ`;
* `SimpleGraph.integral_leafCount`, `SimpleGraph.integral_leafCount_sq`,
  `SimpleGraph.variance_leafCount`: the mean, second moment and variance of `Y`;
* `SimpleGraph.integral_sq_isolatedCount_deleteIncidenceSet_sub`: the second moment of the number
  of isolated vertices gained by erasing the edges at `v`, which is `Dᵥ`, plus one if `v` is not
  isolated.

Exponents are computed in `ℕ`. Whenever one of `n - 2`, `2 n - 4`, `2 n - 5` is truncated
(`n ≤ 2`), its term carries a vanishing factor `n`, `n - 1` or `n - 2`, so the formulas hold for
every finite vertex type.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (p : I)

/-- **Probability of degree one.** In `G(V, p)` a vertex has degree one with probability
`(|V| - 1) p (1 - p) ^ (|V| - 2)`. -/
theorem binomialRandom_real_setOf_exists_neighborSet_eq_singleton (u : V) :
    G(V, p).real {G | ∃ w, G.neighborSet u = {w}} =
      (Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  have hunion : {G : SimpleGraph V | ∃ w, G.neighborSet u = {w}} =
      ⋃ w ∈ (univ : Finset V), {G | G.neighborSet u = {w}} := by
    ext G
    simp
  have hdisj : ((univ : Finset V) : Set V).PairwiseDisjoint
      fun w => {G : SimpleGraph V | G.neighborSet u = {w}} := by
    intro w _ w' _ hww'
    refine Set.disjoint_left.2 fun G (h : G.neighborSet u = {w}) (h' : G.neighborSet u = {w'}) =>
      hww' (Set.singleton_eq_singleton_iff.1 (h.symm.trans h'))
  rw [hunion, measureReal_biUnion_finset hdisj fun _ _ => .of_discrete,
    sum_eq_add_mul_of_forall_ne (mem_univ u) fun _ _ hw =>
      binomialRandom_real_setOf_neighborSet_eq_singleton hw.symm]
  simp [mul_assoc]

/-- **Mean number of neighbours of degree one.** In `G(V, p)` the expected number of vertices
whose only neighbour is `v` is `(|V| - 1) p (1 - p) ^ (|V| - 2)`. -/
theorem integral_leafNeighborCount (v : V) :
    ∫ G, (G.leafNeighborCount v : ℝ) ∂G(V, p) =
      (Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  simp_rw [leafNeighborCount_eq_sum_indicator]
  exact integral_sum_indicator_neighborSet_eq_singleton p v

/-- **Second moment of the number of neighbours of degree one.** In `G(V, p)` the expected square
of the number of vertices whose only neighbour is `v` is
`e₁ + (|V| - 1) (|V| - 2) p ^ 2 (1 - p) ^ (2 |V| - 5)`, where `e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)`
is its mean. -/
theorem integral_leafNeighborCount_sq (v : V) :
    ∫ G, (G.leafNeighborCount v : ℝ) ^ 2 ∂G(V, p) =
      (Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) +
        (Fintype.card V - 1) * (Fintype.card V - 2) * p ^ 2 *
          (1 - p : ℝ) ^ (2 * Fintype.card V - 5) := by
  simp_rw [leafNeighborCount_eq_sum_indicator]
  exact integral_sq_sum_indicator_neighborSet_eq_singleton p v

/-- **Mean number of vertices of degree one.** In `G(V, p)` the expected number of vertices of
degree one is `|V| e₁`, where `e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)` is the probability that a
given vertex has degree one. -/
theorem integral_leafCount :
    ∫ G, (G.leafCount : ℝ) ∂G(V, p) =
      Fintype.card V * ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) := by
  simp_rw [← sum_leafNeighborCount, Nat.cast_sum]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp_rw [integral_leafNeighborCount]
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Variance of the number of vertices of degree one.** In `G(V, p)`, with
`e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)` the probability that a given vertex has degree one, the
number of vertices of degree one has variance
`|V| e₁ (1 - e₁) + |V| (|V| - 1) (c - e₁ ^ 2)`, where
`c = p (1 - p) ^ (2 |V| - 4) + (|V| - 2) ^ 2 p ^ 2 (1 - p) ^ (2 |V| - 5)` is the probability that
two given distinct vertices both have degree one. -/
theorem variance_leafCount :
    variance (fun G : SimpleGraph V => (G.leafCount : ℝ)) G(V, p) =
      Fintype.card V * ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) *
          (1 - (Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) +
        Fintype.card V * (Fintype.card V - 1) * (p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
          (Fintype.card V - 2) ^ 2 * p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5) -
          ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) ^ 2) := by
  simp_rw [← sum_leafNeighborCount, Nat.cast_sum, leafNeighborCount_eq_sum_indicator]
  exact variance_sum_sum_indicator_neighborSet_eq_singleton p

/-- **Second moment of the number of vertices of degree one.** In `G(V, p)` the expected square of
the number of vertices of degree one is
`|V| e₁ + |V| (|V| - 1) (p (1 - p) ^ (2 |V| - 4) + (|V| - 2) ^ 2 p ^ 2 (1 - p) ^ (2 |V| - 5))`,
where `e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)`. The second summand counts the ordered pairs of
distinct vertices of degree one: attached to each other, or to vertices outside the pair. -/
theorem integral_leafCount_sq :
    ∫ G, (G.leafCount : ℝ) ^ 2 ∂G(V, p) =
      Fintype.card V * ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) +
        Fintype.card V * (Fintype.card V - 1) * (p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
          (Fintype.card V - 2) ^ 2 * p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
  have h := variance_leafCount (V := V) p
  rw [variance_eq_sub MemLp.of_discrete] at h
  simp only [Pi.pow_apply] at h
  rw [integral_leafCount] at h
  linear_combination h

/-- **Second moment of the size-bias increment.** For the number `X` of isolated vertices of
`G(V, p)` and the number `Xˢ` of isolated vertices of the graph with the edges at `v` erased,
`E(Xˢ - X)² = e₂ + 2 e₁ + 1 - (1 - p) ^ (|V| - 1)`, where
`e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)` and
`e₂ = e₁ + (|V| - 1) (|V| - 2) p ^ 2 (1 - p) ^ (2 |V| - 5)` are the first two moments of the number
of neighbours of `v` of degree one. -/
theorem integral_sq_isolatedCount_deleteIncidenceSet_sub (v : V) :
    ∫ G, (((G.deleteIncidenceSet v).isolatedCount : ℝ) - G.isolatedCount) ^ 2 ∂G(V, p) =
      ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) +
          (Fintype.card V - 1) * (Fintype.card V - 2) * p ^ 2 *
            (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) +
        2 * ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) + 1 -
          (1 - p : ℝ) ^ (Fintype.card V - 1) := by
  -- no vertex is attached to `v` when `v` is isolated, so the mixed term is `2 Dᵥ`
  have hpt (G : SimpleGraph V) :
      (((G.deleteIncidenceSet v).isolatedCount : ℝ) - G.isolatedCount) ^ 2 =
        (G.leafNeighborCount v : ℝ) ^ 2 + 2 * G.leafNeighborCount v + 1 -
          {H : SimpleGraph V | H.IsIsolated v}.indicator 1 G := by
    rw [isolatedCount_deleteIncidenceSet_sub]
    by_cases hv : G.IsIsolated v
    · simp [hv, hv.leafNeighborCount_eq_zero]
    · simp [hv]
      ring
  simp_rw [hpt]
  rw [integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_add .of_finite .of_finite, integral_const_mul, integral_leafNeighborCount_sq,
    integral_leafNeighborCount, integral_indicator_one .of_discrete,
    binomialRandom_real_setOf_isIsolated]
  simp

end SimpleGraph
