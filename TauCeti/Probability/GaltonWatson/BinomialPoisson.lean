/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.GaltonWatson.TotalProgeny
import TauCeti.Probability.GaltonWatson.BorelTail
import TauCeti.Probability.GaltonWatson.ProgenyTail
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.RandomWalk.ExplorationCoupling

/-!
# Binomial and Poisson total progeny

The cluster of a vertex of the binomial random graph `G(n, p)` is compared with Galton–Watson
processes whose offspring laws are binomial, `Bin(n, p)` from above and `Bin(n - k, p)` from
below, while the limiting quantities as `n p → c` belong to Poisson offspring of mean `c`. This
file bounds the difference explicitly. For the total progenies `T` of the processes with offspring
laws `Bin(n, p)` and `Po(r)`,

  `|P_{Bin(n, p)}(T ≥ k) - P_{Po(r)}(T ≥ k)| ≤ (n p² + |n p - r|) ∑_{s=1}^{k-1} P_{Po(r)}(T ≥ s)`.

With the exponential bound on `P_{Po(r)}(k ≤ T < ⊤)`, this shows that for `r ≠ 1` the binomial
progeny tail is close to the survival probability `1 - q` of the Poisson process, as soon as `k`
is large and `k (n p² + |n p - r|)` is small.

The means `n p` and `r` need not agree: the offspring law `Bin(n - k, c / n)` has mean
`c - c k / n`, and it is compared with `Po(c)` at the cost of `c k / n` per offspring number.

## Main results

All in the namespace `MeasureTheory.Measure.IsGaltonWatson`:

* `abs_measureReal_le_totalProgeny_sub_le_of_binomial_poissonMeasure`: the comparison of the two
  progeny tails;
* `abs_measureReal_le_totalProgeny_sub_one_sub_extinctionProb_le_of_binomial`: the comparison of
  the binomial progeny tail with the survival probability for Poisson offspring.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 3.20 and the proof of Proposition 4.9.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal unitInterval

namespace MeasureTheory.Measure

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Z : ℕ → Ω → ℕ}
  {W : ℕ → Ω' → ℕ} {μ : Measure Ω} {μ' : Measure Ω'} {n : ℕ} {p : I} {r : ℝ≥0}

/-- The walk form of the progeny tail, for the coordinates of the infinite product of copies of
the offspring law. -/
private theorem IsGaltonWatson.measureReal_le_totalProgeny_eq_infinitePi {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) (k : ℕ) :
    μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n ↦ Z n ω)} =
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i} := by
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  rw [measureReal_def, h.measure_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw k, measureReal_def]

/-- **Binomial and Poisson total progeny.** Let `Z` and `W` be Galton–Watson processes with
offspring laws `Bin(n, p)` and `Po(r)`. The probabilities that their total progenies are at least
`k` differ by at most `n p² + |n p - r|` times the sum over `1 ≤ s < k` of the probability that
the total progeny of `W` is at least `s`. For equal means, `r = n p`, the factor is `n p²`. -/
theorem IsGaltonWatson.abs_measureReal_le_totalProgeny_sub_le_of_binomial_poissonMeasure
    (hZ : IsGaltonWatson (binomial n p) Z μ) (hW : IsGaltonWatson (poissonMeasure r) W μ')
    (k : ℕ) :
    |μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n ↦ Z n ω)} -
        μ'.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n ↦ W n ω)}| ≤
      (n * (p : ℝ) ^ 2 + |n * (p : ℝ) - r|) *
        ∑ s ∈ Ico 1 k, μ'.real {ω | (s : ℕ∞) ≤ totalProgeny (fun n ↦ W n ω)} := by
  simp_rw [hZ.measureReal_le_totalProgeny_eq_infinitePi,
    hW.measureReal_le_totalProgeny_eq_infinitePi]
  exact abs_infinitePi_binomial_real_forall_lt_one_add_sum_sub_poissonMeasure_le n p r k

/-- **Binomial progeny tails and Poisson survival.** For a Galton–Watson process with offspring
law `Bin(n, p)`, and for `r > 0` with `r ≠ 1` and `k ≥ 1`, the probability that the total progeny
is at least `k` differs from the survival probability `1 - q` for Poisson offspring of mean `r` by
at most

  `(n p² + |n p - r|) (k - 1) + e^{-k I_r} / ((1 - e^{-I_r}) r k √(2πk))`,

where `I_r = r - 1 - log r > 0`. For `r < 1` the survival probability is `0`. -/
theorem IsGaltonWatson.abs_measureReal_le_totalProgeny_sub_one_sub_extinctionProb_le_of_binomial
    (hZ : IsGaltonWatson (binomial n p) Z μ) (hr : 0 < r) (hr1 : r ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    |μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n ↦ Z n ω)} -
        (1 - (poissonMeasure r).extinctionProb)| ≤
      (n * (p : ℝ) ^ 2 + |n * (p : ℝ) - r|) * (k - 1) +
        Real.exp (-(k * (r - 1 - Real.log r))) /
          ((1 - Real.exp (-(r - 1 - Real.log r))) * (r * k * √(2 * Real.pi * k))) := by
  -- Compare with the canonical process with Poisson offspring.
  have hW := isGaltonWatson_coord (ν := poissonMeasure r)
  have hcmp := hZ.abs_measureReal_le_totalProgeny_sub_le_of_binomial_poissonMeasure hW k
  have hsum : ∑ s ∈ Ico 1 k, (markovChainLaw (dirac 1) (poissonMeasure r).gwKernel).real
      {x | (s : ℕ∞) ≤ totalProgeny (fun n ↦ x n)} ≤ (k : ℝ) - 1 := by
    refine (sum_le_card_nsmul _ _ 1 fun s _ ↦ measureReal_le_one).trans_eq ?_
    rw [Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hk, Nat.cast_one]
  -- The Poisson tail exceeds the survival probability by the finite part of the tail.
  have htail := hW.measureReal_le_totalProgeny_eq_add k
  have hfin := hW.measureReal_le_totalProgeny_ne_top_le_of_poissonMeasure hr hr1 hk
  have hmul := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ n * (p : ℝ) ^ 2 + |n * (p : ℝ) - r|)
  refine (abs_sub_le _ _ _).trans (add_le_add (hcmp.trans hmul) ?_)
  rwa [htail, add_sub_cancel_left, abs_of_nonneg measureReal_nonneg]

end MeasureTheory.Measure
