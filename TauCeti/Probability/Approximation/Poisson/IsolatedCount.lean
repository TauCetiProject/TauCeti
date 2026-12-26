/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Approximation.Poisson.SizeBias
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson approximation of the number of isolated vertices of `G(n, p)`

Let `W` be the number of isolated vertices of the binomial random graph `G(V, p)` on `n` vertices,
and let `λ = n (1 - p)^(n - 1)` be its mean. For every `n` and `p`, the law of `W` is within

  `2 (1 - e^(-λ)) ((1 - p)^(n - 1) + (n - 1) p (1 - p)^(n - 2))`

of the Poisson law with mean `λ` in total variation. For `p = (log n + c) / n`, where `λ` tends to
`e^(-c)`, the bound is of order `log n / n`.

Let `Wˢ` be the number of isolated vertices after the edges at a fixed vertex `v` are erased. It is
a size-bias coupling of `W` (`SimpleGraph.integral_isolatedCount_mul`), so
`TauCeti.Probability.tvDist_le_of_sizeBias` bounds the distance by
`2 (1 - e^(-λ)) E|W + 1 - Wˢ|`. The difference `|W + 1 - Wˢ|` counts `v` if it is isolated and the
vertices whose only neighbour is `v`, and its mean
(`SimpleGraph.integral_abs_isolatedCount_add_one_sub`) is the last factor of the bound.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`, twice the total variation distance of Ross's survey.

## Main results

* `TauCeti.Probability.tvDist_isolatedCount_le`: the Poisson approximation;
* `TauCeti.Probability.abs_binomialRandom_real_forall_not_isIsolated_sub_exp_le`: the probability
  that `G(V, p)` has no isolated vertex is within half the bound of `e^(-λ)`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Example 4.5, Corollary 4.12 and Proposition 4.13, pp. 45–46. There the bound has the factor
  `min(1, λ)` in place of `1 - e^(-λ)`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval SimpleGraph
open scoped NNReal

namespace TauCeti.Probability

variable {V : Type*} [Fintype V] (p : I)

/-- **Poisson approximation of the number of isolated vertices of `G(n, p)`.** Let `W` be the
number of isolated vertices of `G(V, p)` on `n` vertices, and let `λ = n (1 - p)^(n - 1)`, the mean
of `W` (`SimpleGraph.integral_isolatedCount`). Then the law of `W` is within
`2 (1 - e^(-λ)) ((1 - p)^(n - 1) + (n - 1) p (1 - p)^(n - 2))` of the Poisson law with mean `λ`, in
`MeasureTheory.tvDist`, which on laws on `ℕ` is `∑ₖ |μ{k} - ν{k}|`. The exponents are natural
numbers, with truncated subtraction. -/
theorem tvDist_isolatedCount_le {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure lam) ≤
      2 * (1 - Real.exp (-lam)) * ((1 - p : ℝ) ^ (Fintype.card V - 1) +
        ((Fintype.card V : ℝ) - 1) * p * (1 - p) ^ (Fintype.card V - 2)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · -- Without vertices the count and its mean are `0`.
    obtain rfl : lam = 0 := NNReal.eq (by simpa using hlam)
    have h0 : (isolatedCount : SimpleGraph V → ℕ) = fun _ ↦ 0 :=
      funext fun G ↦ isolatedCount_eq_zero_iff.2 isEmptyElim
    simp [h0, poissonMeasure_zero]
  · have h := tvDist_le_of_sizeBias (P := G(V, p)) (W := isolatedCount)
      (Ws := fun G ↦ (G.deleteIncidenceSet v).isolatedCount) (r := lam)
      (measurable_of_finite _).aemeasurable
      (fun f _ ↦ by rw [hlam, integral_isolatedCount_mul p f v]) .of_finite
    rwa [integral_abs_isolatedCount_add_one_sub p v] at h

/-- **The probability of no isolated vertex.** With `λ = n (1 - p)^(n - 1)`, the probability that
`G(V, p)` on `n` vertices has no isolated vertex is within
`(1 - e^(-λ)) ((1 - p)^(n - 1) + (n - 1) p (1 - p)^(n - 2))` of `e^(-λ)`. -/
theorem abs_binomialRandom_real_forall_not_isIsolated_sub_exp_le {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) :
    |G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-lam)| ≤
      (1 - Real.exp (-lam)) * ((1 - p : ℝ) ^ (Fintype.card V - 1) +
        ((Fintype.card V : ℝ) - 1) * p * (1 - p) ^ (Fintype.card V - 2)) := by
  have h := abs_measureReal_sub_le_tvDist_div_two
    (μ := G(V, p).map isolatedCount) (ν := poissonMeasure lam) (by simp) {0}
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton 0),
    poissonMeasure_real_singleton_zero] at h
  simp only [Set.preimage, Set.mem_singleton_iff, isolatedCount_eq_zero_iff] at h
  refine h.trans ?_
  linarith [tvDist_isolatedCount_le p hlam]

end TauCeti.Probability
