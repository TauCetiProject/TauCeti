/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.LeCam
public import TauCeti.Probability.Approximation.Poisson.LocalDependence
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.MeanMass

/-!
# Checks for the Poisson approximation of independent indicators

For independent indicators with success probabilities `p i` and `λ = ∑ p i`, the law of the number
of successes is within `2 (1 - e^(-λ)) / λ · ∑ (p i)²` of `Po(λ)`, the bound of Barbour and Hall
(`TauCeti.Probability.tvDist_poissonBinomialMeasure_le`), and so within `2 ∑ (p i)²`, the bound of
Le Cam (`TauCeti.Probability.tvDist_poissonBinomialMeasure_le_two_mul_sum_sq`). This file compares
the two bounds with each other and with the distance itself.

* If some `p i` is not `0`, the bound of Barbour and Hall is the smaller one
  (`TauCeti.Probability.two_mul_one_sub_exp_neg_div_mul_sum_sq_lt`).
* For one indicator, the bound of Barbour and Hall is attained, for every success probability. For
  a sure event the distance is `2 (1 - e^(-1)) ≈ 1.2642`, while Le Cam's bound is `2`.
* For two and for ten indicators with mean number of successes `λ = 1`, the distance and the two
  bounds are as follows.

  | indicators          | distance                          | Barbour and Hall           | Le Cam |
  |---------------------|-----------------------------------|----------------------------|--------|
  | `2`, with `p = 1/2` | `3/2 - 3 e^(-1) ≈ 0.3964`         | `1 - e^(-1) ≈ 0.6321`      | `1`    |
  | `10`, with `p = 0.1` | `2.7 · 0.9⁸ - 3 e^(-1) ≈ 0.0586` | `(1 - e^(-1))/5 ≈ 0.1264`  | `0.2`  |

The decimals after `≈` are correct to within `10⁻⁴`.

## Main statements

* `TauCeti.Examples.IndependentIndicators.tvDist_poissonBinomialMeasure_of_subsingleton`: for at
  most one indicator the bound of Barbour and Hall is an equality.
* `TauCeti.Examples.IndependentIndicators.tvDist_two_indicators` and
  `TauCeti.Examples.IndependentIndicators.tvDist_ten_indicators`: the distances for two and for ten
  indicators.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Theorem 1.
* L. Le Cam, *An approximation theorem for the Poisson binomial distribution*, Pacific Journal of
  Mathematics 10 (1960), 1181-1197, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal unitInterval

namespace TauCeti.Examples.IndependentIndicators

section Family

variable {ι : Type*} [Fintype ι]

/-- If every success probability is `0`, there is no success, and the law of the number of
successes is the Poisson law with mean `0`. -/
example : tvDist (poissonBinomialMeasure fun _ : ι ↦ 0) (poissonMeasure 0) = 0 := by
  simp

/-! ### At most one indicator -/

/-- **The bound of Barbour and Hall is attained for at most one indicator**, for every success
probability. -/
theorem tvDist_poissonBinomialMeasure_of_subsingleton [Subsingleton ι] (p : ι → I) :
    tvDist (poissonBinomialMeasure p) (poissonMeasure (∑ i, unitInterval.toNNReal (p i))) =
      2 * ((1 - Real.exp (-((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ))) /
          ((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ)) * ∑ i, (p i : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have := Classical.choice (nonempty_unique ι)
  simp only [poissonBinomialMeasure_of_unique, Fintype.sum_unique,
    tvDist_bernoulliMeasure_poissonMeasure, unitInterval.coe_toNNReal]
  rcases eq_or_ne (p default : ℝ) 0 with h | h
  · simp [h]
  · field_simp

end Family

/-- For one event of probability `1`, the distance is `2 (1 - e^(-1))`, which is `1.2642` to within
`10⁻⁴`, while the bound of Le Cam is `2`. -/
example :
    |tvDist (poissonBinomialMeasure fun _ : Fin 1 ↦ 1) (poissonMeasure 1) - 1.2642| < 1e-4 := by
  have h := tvDist_poissonBinomialMeasure_of_subsingleton fun _ : Fin 1 ↦ (1 : I)
  simp only [Fintype.sum_unique, unitInterval.toNNReal_one, NNReal.coe_one, Set.Icc.coe_one] at h
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  rw [h, abs_lt]
  constructor <;> linarith

/-! ### Two and ten indicators with one success in the mean -/

/-- If `Bin(n, p)` has at least the mass of `Po(1)` at `1` and at `2`, and at most the mass of
`Po(1)` at the other points up to `n`, then these two points determine the distance. -/
private theorem tvDist_binomial_poissonMeasure_one_eq {n : ℕ} {p : I}
    (h1 : Real.exp (-1) ≤ (binomial n p).real {1})
    (h2 : Real.exp (-1) / 2 ≤ (binomial n p).real {2})
    (h : ∀ k ≤ n, k ≠ 1 → k ≠ 2 → (binomial n p).real {k} ≤ Real.exp (-1) / k.factorial) :
    tvDist (binomial n p) (poissonMeasure 1) =
      2 * ((binomial n p).real {1} + (binomial n p).real {2}) - 3 * Real.exp (-1) := by
  rw [tvDist_eq_two_mul_sum_measureReal_sub_of_forall_singleton_le (by simp) (s := {1, 2}) ?_ ?_]
  · rw [Finset.sum_pair (by norm_num)]
    simp only [poissonMeasure_one_real_singleton]
    norm_num [Nat.factorial]
    ring
  · intro k hk
    rw [poissonMeasure_one_real_singleton]
    fin_cases hk <;> simpa
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [poissonMeasure_one_real_singleton]
    rcases lt_or_ge n k with hn | hn
    · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hn]
      simp only [Nat.cast_zero, zero_mul]
      positivity
    · exact h k hn hk.1 hk.2

/-- **Two indicators with probability `1/2`.** The law of the number of successes is at distance
`3/2 - 3 e^(-1)` from `Po(1)`. -/
theorem tvDist_two_indicators :
    tvDist (poissonBinomialMeasure fun _ : Fin 2 ↦ unitInterval.half) (poissonMeasure 1) =
      3 / 2 - 3 * Real.exp (-1) := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  rw [poissonBinomialMeasure_const, Fintype.card_fin, tvDist_binomial_poissonMeasure_one_eq]
  · norm_num [binomial_half_real_singleton, Nat.choose]
  · norm_num [binomial_half_real_singleton, Nat.choose] at hhi ⊢
    linarith
  · norm_num [binomial_half_real_singleton, Nat.choose] at hhi ⊢
    linarith
  · intro k hk h1 h2
    obtain rfl : k = 0 := by omega
    norm_num [binomial_half_real_singleton] at hlo ⊢
    linarith

/-- For two indicators with probability `1/2`, the distance is `0.3964` to within `10⁻⁴`. -/
theorem abs_tvDist_two_indicators_sub_lt :
    |tvDist (poissonBinomialMeasure fun _ : Fin 2 ↦ unitInterval.half) (poissonMeasure 1) -
      0.3964| < 1e-4 := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  rw [tvDist_two_indicators, abs_lt]
  constructor <;> linarith

/-- **Ten indicators with probability `1/10`.** The law of the number of successes is at distance
`2.7 · 0.9⁸ - 3 e^(-1)` from `Po(1)`. -/
theorem tvDist_ten_indicators {p : I} (hp : (p : ℝ) = 1 / 10) :
    tvDist (poissonBinomialMeasure fun _ : Fin 10 ↦ p) (poissonMeasure 1) =
      27 / 10 * (9 / 10) ^ 8 - 3 * Real.exp (-1) := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  rw [poissonBinomialMeasure_const, Fintype.card_fin, tvDist_binomial_poissonMeasure_one_eq]
  · norm_num [binomial_real_singleton, hp, Nat.choose]
  · norm_num [binomial_real_singleton, hp, Nat.choose] at hhi ⊢
    linarith
  · norm_num [binomial_real_singleton, hp, Nat.choose] at hhi ⊢
    linarith
  · intro k hk h1 h2
    rw [binomial_real_singleton, hp]
    interval_cases k <;> first
      | contradiction
      | (norm_num [Nat.choose, Nat.factorial] at hlo ⊢; linarith)

/-- For ten indicators with probability `1/10`, the distance is `0.0586` to within `10⁻⁴`. -/
theorem abs_tvDist_ten_indicators_sub_lt {p : I} (hp : (p : ℝ) = 1 / 10) :
    |tvDist (poissonBinomialMeasure fun _ : Fin 10 ↦ p) (poissonMeasure 1) - 0.0586| < 1e-4 := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  rw [tvDist_ten_indicators hp, abs_lt]
  constructor <;> norm_num at hlo hhi ⊢ <;> linarith

/-- For two indicators with probability `1/2`, the bound of Barbour and Hall is `1 - e^(-1)`, which
is `0.6321` to within `10⁻⁴`. The bound of Le Cam is `1`. -/
example :
    tvDist (poissonBinomialMeasure fun _ : Fin 2 ↦ unitInterval.half) (poissonMeasure 1) ≤
        1 - Real.exp (-1) ∧
      |1 - Real.exp (-1) - 0.6321| < 1e-4 ∧
      2 * ∑ _i : Fin 2, ((unitInterval.half : I) : ℝ) ^ 2 = 1 := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  have h := tvDist_binomial_poissonMeasure_mul_le 2 unitInterval.half
  have hlam : ((2 : ℕ) : ℝ≥0) * unitInterval.toNNReal unitInterval.half = 1 :=
    NNReal.eq (by simp [unitInterval.coe_half])
  rw [hlam, unitInterval.coe_half] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [poissonBinomialMeasure_const, Fintype.card_fin]
    norm_num at h ⊢
    linarith
  · rw [abs_lt]
    constructor <;> linarith
  · norm_num [unitInterval.coe_half]

/-- For ten indicators with probability `1/10`, the bound of Barbour and Hall is
`(1 - e^(-1)) / 5`, which is `0.1264` to within `10⁻⁴`. The bound of Le Cam is `1/5`. -/
example {p : I} (hp : (p : ℝ) = 1 / 10) :
    tvDist (poissonBinomialMeasure fun _ : Fin 10 ↦ p) (poissonMeasure 1) ≤
        (1 - Real.exp (-1)) / 5 ∧
      |(1 - Real.exp (-1)) / 5 - 0.1264| < 1e-4 ∧
      2 * ∑ _i : Fin 10, (p : ℝ) ^ 2 = 1 / 5 := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  have h := tvDist_binomial_poissonMeasure_mul_le 10 p
  have hlam : ((10 : ℕ) : ℝ≥0) * unitInterval.toNNReal p = 1 := NNReal.eq (by simp [hp])
  rw [hlam, hp] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [poissonBinomialMeasure_const, Fintype.card_fin]
    norm_num at h ⊢
    linarith
  · rw [abs_lt]
    constructor <;> linarith
  · norm_num [hp]

end TauCeti.Examples.IndependentIndicators
