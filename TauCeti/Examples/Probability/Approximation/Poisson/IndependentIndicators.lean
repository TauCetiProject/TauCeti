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
import TauCeti.Topology.UnitInterval.Half

/-!
# Checks for the Poisson approximation of independent indicators

For independent indicators with success probabilities `p i` and `λ = ∑ p i`, the law of the number
of successes is within `2 (1 - e^(-λ)) / λ · ∑ (p i)²` of `Po(λ)`, the bound of Barbour and Hall
(`TauCeti.Probability.tvDist_poissonBinomialMeasure_le`), and so within `2 ∑ (p i)²`, the bound of
Le Cam (`TauCeti.Probability.tvDist_poissonBinomialMeasure_le_two_mul_sum_sq`). This file compares
the two bounds with each other and with the distance itself.

* If some `p i` is not `0`, the bound of Barbour and Hall is the smaller one.
* For one indicator, the bound of Barbour and Hall is attained, for every success probability. For
  a sure event the distance is `2 (1 - e^(-1)) = 1.2642`, while Le Cam's bound is `2`.
* For two and for ten indicators with mean number of successes `λ = 1`, the distance and the two
  bounds are as follows.

  | indicators          | distance                          | Barbour and Hall           | Le Cam |
  |---------------------|-----------------------------------|----------------------------|--------|
  | `2`, with `p = 1/2` | `3/2 - 3 e^(-1) = 0.3964`         | `1 - e^(-1) = 0.6321`      | `1`    |
  | `10`, with `p = 0.1` | `2.7 · 0.9⁸ - 3 e^(-1) = 0.0586` | `(1 - e^(-1))/5 = 0.1264`  | `0.2`  |

## Main statements

* `TauCeti.Examples.IndependentIndicators.two_mul_one_sub_exp_neg_div_mul_sum_sq_lt`: the
  comparison of the two bounds.
* `TauCeti.Examples.IndependentIndicators.tvDist_poissonBinomialMeasure_of_unique`: for one
  indicator the bound of Barbour and Hall is an equality.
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

/-! ### Comparison of the two bounds -/

/-- **The bound of Barbour and Hall is smaller than the bound of Le Cam**, unless every success
probability is `0`. -/
theorem two_mul_one_sub_exp_neg_div_mul_sum_sq_lt {p : ι → I} {i : ι} (hi : p i ≠ 0) :
    2 * ((1 - Real.exp (-((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ))) /
        ((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ)) * ∑ i, (p i : ℝ) ^ 2 <
      2 * ∑ i, (p i : ℝ) ^ 2 := by
  have hpos : 0 < (p i : ℝ) := unitInterval.pos_iff_ne_zero.2 hi
  have hsq : 0 < ∑ i, (p i : ℝ) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨i, Finset.mem_univ i, by positivity⟩
  have hlam : 0 < ((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ) := by
    push_cast
    exact Finset.sum_pos' (fun j _ ↦ unitInterval.nonneg (p j)) ⟨i, Finset.mem_univ i, hpos⟩
  have hfac := (div_lt_one hlam).2 <| sub_lt_comm.1 <| Real.one_sub_lt_exp_neg hlam.ne'
  nlinarith

/-- If every success probability is `0`, there is no success, and the law of the number of
successes is the Poisson law with mean `0`. -/
example : tvDist (poissonBinomialMeasure fun _ : ι ↦ 0) (poissonMeasure 0) = 0 := by
  simp

/-! ### One indicator -/

/-- **The bound of Barbour and Hall is attained for one indicator**, for every success
probability. -/
theorem tvDist_poissonBinomialMeasure_of_unique [Unique ι] (p : ι → I) :
    tvDist (poissonBinomialMeasure p) (poissonMeasure (∑ i, unitInterval.toNNReal (p i))) =
      2 * ((1 - Real.exp (-((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ))) /
          ((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ)) * ∑ i, (p i : ℝ) ^ 2 := by
  have hlaw : poissonBinomialMeasure p = bernoulliMeasure (1 : ℕ) 0 (p default) := by
    rw [← map_sum_pi_bernoulliMeasure p]
    simp only [Fintype.sum_unique]
    exact (measurePreserving_eval _ default).map_eq
  simp only [hlaw, Fintype.sum_unique, tvDist_bernoulliMeasure_poissonMeasure,
    unitInterval.coe_toNNReal]
  rcases eq_or_ne (p default : ℝ) 0 with h | h
  · simp [h]
  · field_simp

end Family

/-- For one event of probability `1`, the distance is `2 (1 - e^(-1))`, which is `1.2642` to within
`10⁻⁴`, while the bound of Le Cam is `2`. -/
example :
    |tvDist (poissonBinomialMeasure fun _ : Fin 1 ↦ 1) (poissonMeasure 1) - 1.2642| < 1e-4 := by
  have h := tvDist_poissonBinomialMeasure_of_unique fun _ : Fin 1 ↦ (1 : I)
  simp only [Fintype.sum_unique, unitInterval.toNNReal_one, NNReal.coe_one, Set.Icc.coe_one] at h
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  rw [h, abs_lt]
  constructor <;> linarith

/-! ### Two and ten indicators with one success in the mean -/

private theorem poissonMeasure_one_real_singleton (k : ℕ) :
    (poissonMeasure 1).real {k} = Real.exp (-1) / k.factorial := by
  simp [poissonMeasure_real_singleton]

/-- The bound of Barbour and Hall for `n ≥ 1` indicators with the same success probability `1 / n`,
so that `λ = 1`, is `2 (1 - e^(-1)) / n`. -/
theorem tvDist_poissonBinomialMeasure_const_le {n : ℕ} [NeZero n] {p : I}
    (hp : (p : ℝ) = (n : ℝ)⁻¹) :
    tvDist (poissonBinomialMeasure fun _ : Fin n ↦ p) (poissonMeasure 1) ≤
      2 * (1 - Real.exp (-1)) / n := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have hlam : ∑ _i : Fin n, unitInterval.toNNReal p = 1 := NNReal.eq (by simp [hp, hn])
  have h := tvDist_poissonBinomialMeasure_le fun _ : Fin n ↦ p
  rw [hlam] at h
  refine h.trans_eq ?_
  simp only [NNReal.coe_one, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **Two indicators with probability `1/2`.** The law of the number of successes is at distance
`3/2 - 3 e^(-1)` from `Po(1)`. -/
theorem tvDist_two_indicators :
    tvDist (poissonBinomialMeasure fun _ : Fin 2 ↦ unitInterval.half) (poissonMeasure 1) =
      3 / 2 - 3 * Real.exp (-1) := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  rw [poissonBinomialMeasure_const, Fintype.card_fin]
  -- the count has the larger mass exactly at `1` and `2`
  rw [tvDist_eq_two_mul_sum_measureReal_sub_of_forall_singleton_le (by simp) (s := {1, 2}) ?_ ?_]
  · simp only [binomial_half_real_singleton, poissonMeasure_one_real_singleton]
    norm_num [Nat.choose, Nat.factorial]
    ring
  · intro k hk
    rw [binomial_half_real_singleton, poissonMeasure_one_real_singleton]
    fin_cases hk <;> norm_num [Nat.choose, Nat.factorial] at hhi ⊢ <;> linarith
  · intro k hk
    rw [binomial_half_real_singleton, poissonMeasure_one_real_singleton]
    match k with
    | 0 => norm_num at hlo ⊢; linarith
    | 1 | 2 => simp at hk
    | k + 3 =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, zero_div]
      positivity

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
  rw [poissonBinomialMeasure_const, Fintype.card_fin]
  -- the count has the larger mass exactly at `1` and `2`
  rw [tvDist_eq_two_mul_sum_measureReal_sub_of_forall_singleton_le (by simp) (s := {1, 2}) ?_ ?_]
  · simp only [binomial_real_singleton, poissonMeasure_one_real_singleton, hp]
    norm_num [Nat.choose, Nat.factorial]
    ring
  · intro k hk
    rw [binomial_real_singleton, poissonMeasure_one_real_singleton, hp]
    fin_cases hk <;> norm_num [Nat.choose, Nat.factorial] at hhi ⊢ <;> linarith
  · intro k hk
    rw [binomial_real_singleton, poissonMeasure_one_real_singleton, hp]
    rcases lt_or_ge 10 k with h10 | h10
    · rw [Nat.choose_eq_zero_of_lt h10]
      simp only [Nat.cast_zero, zero_mul]
      positivity
    · interval_cases k <;> first
        | exact absurd hk (by decide)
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
  refine ⟨(tvDist_poissonBinomialMeasure_const_le (by simp [unitInterval.coe_half])).trans_eq ?_,
    ?_, ?_⟩
  · push_cast
    ring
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
  refine ⟨(tvDist_poissonBinomialMeasure_const_le (by rw [hp]; norm_num)).trans_eq ?_, ?_, ?_⟩
  · push_cast
    ring
  · rw [abs_lt]
    constructor <;> linarith
  · norm_num [hp]

end TauCeti.Examples.IndependentIndicators
