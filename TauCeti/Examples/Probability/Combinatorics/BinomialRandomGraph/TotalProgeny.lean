/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TotalProgeny

/-!
# Regression examples: components of `G(n, p)` and total progenies

* The bounds on the component of a vertex of `G(n, p)` hold with the offspring laws `Bin(n, p)`
  above and `Bin(n - k, p)` below, for every `k`, including `k = 0` and `k > n`.
* At `k = 2` both bounds apply with the offspring law `Bin(n - 1, p)`, so they are an equality.
-/

public section

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.BinomialRandomGraph

example (n : ℕ) (p : I) (v : Fin n) (k : ℕ) :
    G(Fin n, p) {G | k ≤ G.componentSize v} ≤
      markovChainLaw (dirac 1) (gwKernel Bin(n, p)) {x | (k : ℕ∞) ≤ totalProgeny x} :=
  binomialRandom_le_componentSize_le p v (by simp) k

example (n : ℕ) (p : I) (v : Fin n) (k : ℕ) :
    markovChainLaw (dirac 1) (gwKernel Bin(n - k, p)) {x | (k : ℕ∞) ≤ totalProgeny x} ≤
      G(Fin n, p) {G | k ≤ G.componentSize v} :=
  le_binomialRandom_le_componentSize p v (by rw [Fintype.card_fin]; omega)

/-- A vertex is not isolated with exactly the probability that a branching process with offspring
law `Bin(n - 1, p)` has at least two individuals. -/
example (n : ℕ) (p : I) (v : Fin n) :
    G(Fin n, p) {G | 2 ≤ G.componentSize v} =
      markovChainLaw (dirac 1) (gwKernel Bin(n - 1, p)) {x | (2 : ℕ∞) ≤ totalProgeny x} :=
  le_antisymm (binomialRandom_le_componentSize_le p v (by simp) 2)
    (le_binomialRandom_le_componentSize p v (k := 2) (by rw [Fintype.card_fin]; omega))

end TauCeti.Examples.BinomialRandomGraph
