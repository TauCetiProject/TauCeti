/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.GaltonWatson.BinomialPoisson

/-!
# Checks for the comparison of binomial and Poisson total progeny

The comparison of progeny tails is instantiated at the canonical Galton–Watson chains with
offspring laws `Bin(n, p)` and `Po(n p)`, whose means agree, and at the offspring law
`Bin(n - k, c / n)`, which bounds the cluster of a vertex of the random graph `G(n, c / n)` from
below and whose mean is `c k / n` below `c`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 3.20 and the proof of Proposition 4.9.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.Probability
open scoped NNReal unitInterval

/-- For equal means the error factor is `n p²`. -/
example (n : ℕ) (p : I) (k : ℕ) :
    |(markovChainLaw (dirac 1) (gwKernel (binomial n p))).real {x | (k : ℕ∞) ≤ totalProgeny x} -
        (markovChainLaw (dirac 1) (gwKernel (poissonMeasure (n * unitInterval.toNNReal p)))).real
          {x | (k : ℕ∞) ≤ totalProgeny x}| ≤
      n * (p : ℝ) ^ 2 * ∑ s ∈ Finset.Ico 1 k,
        (markovChainLaw (dirac 1) (gwKernel (poissonMeasure (n * unitInterval.toNNReal p)))).real
          {x | (s : ℕ∞) ≤ totalProgeny x} := by
  simpa using isGaltonWatson_coord.abs_measureReal_le_totalProgeny_sub_le_of_binomial_poissonMeasure
    (n := n) (p := p) (r := n * unitInterval.toNNReal p) isGaltonWatson_coord k

/-- For the offspring law `Bin(n - k, c / n)` and Poisson offspring of mean `c`, the error factor is
at most `(c² + c k) / n`. -/
example {n k : ℕ} (hkn : k ≤ n) (hn : 0 < n) {p : I} {c : ℝ≥0} (hp : (p : ℝ) = c / n) :
    ((n - k : ℕ) : ℝ) * (p : ℝ) ^ 2 + |((n - k : ℕ) : ℝ) * (p : ℝ) - c| ≤
      (c ^ 2 + c * k) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmean : ((n : ℝ) - k) * (c / n) - c = -(c * k / n) := by
    field_simp
    ring
  have hsq : (c : ℝ) ^ 2 / n = n * ((c : ℝ) / n) ^ 2 := by
    field_simp
  rw [Nat.cast_sub hkn, hp, hmean, abs_neg, abs_of_nonneg (by positivity), add_div, hsq]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (sub_le_self _ k.cast_nonneg) (sq_nonneg _)) _
