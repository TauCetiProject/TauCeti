/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SurvivalProbability

/-!
# Regression examples: large components and survival probabilities

* For the edge probabilities `2 / n`, clipped to `[0, 1]`, and `K (1 - log 2) > 1`, the component of
  a vertex has at least `k` vertices with probability `ζ + O(k / n)`, uniformly in `k ≥ K log n`,
  where `ζ > 0` solves `1 - ζ = e^(-2ζ)`.
* The lower bound by a survival probability holds for every edge probability, including `p = 1`.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph TauCeti.Probability
  unitInterval

namespace TauCeti.Examples.BinomialRandomGraph

/-- For `c = 2` and `K (1 - log 2) > 1`, the probability that a vertex of `G(n, 2 / n)` lies in a
component of at least `k ≥ K log n` vertices is `ζ + O(k / n)`, where `ζ > 0` solves
`1 - ζ = e^(-2ζ)`. -/
example {ζ K : ℝ} (hζ0 : 0 < ζ) (hζ : 1 - ζ = exp (-(2 * ζ))) (hK : 1 < K * (1 - log 2)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, K * log n ≤ k → ∀ v : Fin n,
      |G(Fin n, Set.projIcc 0 1 zero_le_one (2 / n)).real {G | k ≤ G.componentSize v} - ζ| ≤
        C * (k / n) :=
  exists_abs_binomialRandom_real_le_componentSize_sub_le_of_one_sub_eq_exp one_lt_two hζ0 hζ
    (by norm_num; exact hK)

/-- With every edge present the lower bound is the survival probability for the mean
`n + 1 - k`. -/
example (n k : ℕ) (v : Fin n) :
    1 - (poissonMeasure ((n + 1 - k : ℕ) * 1)).extinctionProb ≤
      G(Fin n, 1).real {G | k ≤ G.componentSize v} := by
  simpa using one_sub_extinctionProb_le_binomialRandom_real_le_componentSize 1 v k

end TauCeti.Examples.BinomialRandomGraph
