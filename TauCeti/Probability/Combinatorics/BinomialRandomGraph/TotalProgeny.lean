/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ComponentSize
public import TauCeti.Probability.GaltonWatson.ProgenyTail
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Components of a binomial random graph and total progenies of branching processes

The size of the component of a vertex `v` of the binomial random graph `G(V, p)` lies, in
distribution, between the total progenies `T` of two Galton–Watson processes with binomial
offspring laws. At every level `k`,

  `P_{Bin(|V| + 1 - k, p)}(T ≥ k) ≤ P(componentSize G v ≥ k) ≤ P_{Bin(|V| - 1, p)}(T ≥ k)`.

The offspring law of the upper bound does not depend on `k`; that of the lower bound does, because
the vertices already found are no longer available. For `|V| = n`, `p = c / n` and `k` small
compared with `n`, both offspring laws are close to the Poisson law of mean `c`; this is how the
size of a component of a sparse random graph is compared with a single branching process.

Both bounds are stated for a whole range of numbers of trials: any `m ≥ |V| - 1` above and any
`m ≤ |V| + 1 - k` below. In particular they hold with `Bin(n, p)` above and `Bin(n - k, p)` below.
For `0 < p < 1` the range above is the largest possible.

## Main results

* `SimpleGraph.binomialRandom_le_componentSize_le`: the upper bound on the tail of the component
  size.
* `SimpleGraph.le_binomialRandom_le_componentSize`: the lower bound on the tail of the component
  size.
* `SimpleGraph.forall_binomialRandom_le_componentSize_le_iff`: for `0 < p < 1` the upper bound holds
  at every level exactly for `m ≥ |V| - 1` trials.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorems 4.2 and 4.3.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval TauCeti.Probability
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **Domination of a component by a branching process.** For every vertex `v`, every `k` and every
`m ≥ |V| - 1`, the component of `v` in `G(V, p)` has at least `k` vertices with at most the
probability that a Galton–Watson process with offspring law `Bin(m, p)` has total progeny at least
`k`. -/
theorem binomialRandom_le_componentSize_le (p : I) (v : V) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) (k : ℕ) :
    G(V, p) {G | k ≤ G.componentSize v} ≤
      markovChainLaw (dirac 1) (gwKernel Bin(m, p)) {x | (k : ℕ∞) ≤ totalProgeny x} := by
  have hiid := Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) Bin(m, p)
  rw [markovChainLaw_gwKernel_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw]
  exact binomialRandom_le_componentSize_le_infinitePi_binomial p v hm k

/-- **Domination of a branching process by a component.** For every vertex `v`, every `k` and every
`m ≤ |V| + 1 - k`, the component of `v` in `G(V, p)` has at least `k` vertices with at least the
probability that a Galton–Watson process with offspring law `Bin(m, p)` has total progeny at least
`k`. The subtraction is truncated: for `k > |V|` it forces `m = 0`, and then the total progeny is
`1`. -/
theorem le_binomialRandom_le_componentSize (p : I) (v : V) {m k : ℕ}
    (hm : m ≤ Fintype.card V + 1 - k) :
    markovChainLaw (dirac 1) (gwKernel Bin(m, p)) {x | (k : ℕ∞) ≤ totalProgeny x} ≤
      G(V, p) {G | k ≤ G.componentSize v} := by
  have hiid := Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) Bin(m, p)
  rw [markovChainLaw_gwKernel_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw]
  exact infinitePi_binomial_le_binomialRandom_le_componentSize p v hm

/-- **The number of trials in the upper bound is sharp.** For `0 < p < 1`, the total progeny of a
Galton–Watson process with offspring law `Bin(m, p)` dominates the size of the component of a vertex
of `G(V, p)` at every level `k` exactly when `m ≥ |V| - 1`. For smaller `m` the bound already fails
at `k = 2`. -/
theorem forall_binomialRandom_le_componentSize_le_iff {p : I} (hp0 : 0 < p) (hp1 : p < 1) (v : V)
    {m : ℕ} :
    (∀ k : ℕ, G(V, p) {G | k ≤ G.componentSize v} ≤
      markovChainLaw (dirac 1) (gwKernel Bin(m, p)) {x | (k : ℕ∞) ≤ totalProgeny x}) ↔
        Fintype.card V - 1 ≤ m := by
  refine ⟨fun h ↦ ?_, binomialRandom_le_componentSize_le p v⟩
  -- The total progeny is at least `2` unless the first individual has no children.
  have htail (l : ℕ) : (markovChainLaw (dirac 1) (gwKernel Bin(l, p))).real
      {x | ((2 : ℕ) : ℕ∞) ≤ totalProgeny x} = 1 - (1 - p : ℝ) ^ l := by
    simpa [binomial_real_singleton] using
      isGaltonWatson_coord.measureReal_le_totalProgeny_eq_one_sub_sum (ν := Bin(l, p)) 2
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _)
    ((le_binomialRandom_le_componentSize p v (m := Fintype.card V - 1) (k := 2) (by omega)).trans
      (h 2))
  rw [← measureReal_def, ← measureReal_def, htail, htail, sub_le_sub_iff_left] at h2
  have hp0' : (0 : ℝ) < p := hp0
  have hp1' : (p : ℝ) < 1 := hp1
  exact (pow_le_pow_iff_right_of_lt_one₀ (sub_pos.2 hp1') (sub_lt_self 1 hp0')).1 h2

end SimpleGraph
