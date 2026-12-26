/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Binomial
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Discrete factorial-moment criterion for Poisson convergence

This file proves the classical method of factorial moments for convergence of probability measures
(and finite measures) on `ℕ` to `ProbabilityTheory.poissonMeasure r`, including the degenerate
rate `r = 0` where `poissonMeasure 0 = Measure.dirac 0`.

For a family of finite measures `ν i` on `ℕ` along an arbitrary filter `l`, if for every `k : ℕ`
the descending factorial `x ↦ (x.descFactorial k : ℝ)` is eventually `ν i`-integrable and its
expectation converges to `(r : ℝ) ^ k`, then:

1. Every point mass `(ν i).real {j}` converges to `(poissonMeasure r).real {j}` (for a fixed `j`,
   convergence of factorial moments of orders `k ≥ j` already suffices).
2. The total variation distance `tvDist (ν i) (poissonMeasure r)` converges to `0`, and so does
   the probabilists' countable formula
   `(1 / 2) * ∑' j, |(ν i {j}).toReal - (poissonMeasure r {j}).toReal|`.
3. When the `ν i` are probability measures, they converge weakly in `ProbabilityMeasure ℕ` (and
   random variables converge in distribution in `MeasureTheory.TendstoInDistribution`) to
   `poissonMeasure r`.

The proof proceeds through reusable finite Bonferroni upper, lower, and remainder bounds for the
point indicator `1_{x = j}` expressed via `Nat.choose` and `Nat.descFactorial`, followed by the
exponential series for `exp (-r)` and a discrete Scheffé lemma on countable spaces requiring no
countability hypothesis on the filter `l`.

## Main results

* `TauCeti.Probability.sum_neg_one_pow_mul_choose_eq`,
  `TauCeti.Probability.sum_neg_one_pow_mul_choose_le_indicator`,
  `TauCeti.Probability.indicator_le_sum_neg_one_pow_mul_choose`: pointwise Bonferroni identity
  and upper/lower bounds for `1_{x = j}` in terms of `Nat.choose`.
* `TauCeti.Probability.sum_neg_one_pow_descFactorial_div_le_indicator`,
  `TauCeti.Probability.indicator_le_sum_neg_one_pow_descFactorial_div`,
  `TauCeti.Probability.abs_indicator_sub_sum_neg_one_pow_descFactorial_div_le`: descending-factorial
  Bonferroni lower, upper, and remainder bounds on `ℕ`.
* `TauCeti.Probability.integrable_descFactorial_of_le`: monotonicity of descending-factorial
  integrability for finite measures on `ℕ`.
* `TauCeti.Probability.bonferroni_lower_measureReal_singleton`,
  `TauCeti.Probability.bonferroni_upper_measureReal_singleton`,
  `TauCeti.Probability.abs_measureReal_singleton_sub_bonferroni_le`: finite-order Bonferroni
  bounds for `μ.real {j}` from factorial moments.
* `TauCeti.Probability.tendsto_tvDist_of_tendsto_measureReal_singleton_countable`: discrete
  Scheffé lemma for total variation on a countable space along an arbitrary filter.
* `TauCeti.Probability.tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments_of_ge`,
  `TauCeti.Probability.tendsto_tvDist_poissonMeasure_of_factorial_moments`,
  `TauCeti.Probability.tendsto_toProbabilityMeasure_poissonMeasure_of_factorial_moments`,
  `TauCeti.Probability.tendstoInDistribution_poisson_of_factorial_moments`: general-filter
  factorial-moment Poisson convergence criteria.
* `TauCeti.Probability.poisson_pointMass_limit_of_factorial_moments`,
  `TauCeti.Probability.poisson_totalVariation_limit_of_factorial_moments`: sequence-form point-mass
  and total-variation Poisson convergence criteria for probability laws on `ℕ`.

## References

* B. Bollobás, *Random Graphs*, 2nd ed., Cambridge Studies in Advanced Mathematics 73,
  Cambridge University Press (2001), Theorems 1.21–1.22, pp. 25–26.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Nat

namespace TauCeti.Probability

/-! ### Pointwise Bonferroni identities and inequalities -/

/-- Rewriting `(x)_{j+t} / (j! t!)` as `C(j + t, j) * C(x, j + t)` in `ℝ`. -/
private theorem descFactorial_div_factorial_mul_factorial (x j t : ℕ) :
    (x.descFactorial (j + t) : ℝ) / ((j ! : ℝ) * (t ! : ℝ)) =
      (((j + t).choose j * x.choose (j + t) : ℕ) : ℝ) := by
  have h1 : (j + t).choose j * j ! * t ! = (j + t)! := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j t)
  have h2 : x.descFactorial (j + t) = (j + t).choose j * x.choose (j + t) * (j ! * t !) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← h1]
    ring
  rw [div_eq_iff (by positivity)]
  exact_mod_cast h2

/-- **Truncated alternating binomial identity for `1_{x = j}`.** For all `x, j, m : ℕ`, the
truncated inclusion–exclusion sum equals `1` at `x = j`, `0` for `x < j`, and
`(-1) ^ m * C(x, j) * C(x - j - 1, m)` for `x > j`. -/
theorem sum_neg_one_pow_mul_choose_eq (x j m : ℕ) :
    ∑ t ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) =
      if x = j then 1
      else if j < x then (-1 : ℤ) ^ m * (x.choose j : ℤ) * ((x - j - 1).choose m : ℤ)
      else 0 := by
  have hterm (t : ℕ) :
      (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) =
        (x.choose j : ℤ) * ((-1 : ℤ) ^ t * ((x - j).choose t : ℤ)) := by
    have hnat : (j + t).choose j * x.choose (j + t) = x.choose j * (x - j).choose t := by
      simpa [Nat.mul_comm, Nat.add_sub_cancel_left] using
        Nat.choose_mul (n := x) (k := j + t) (s := j) (Nat.le_add_right j t)
    have hcast :
        ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) =
          (x.choose j : ℤ) * ((x - j).choose t : ℤ) := by exact_mod_cast hnat
    linear_combination (-1 : ℤ) ^ t * hcast
  simp_rw [hterm, ← Finset.mul_sum]
  rcases lt_trichotomy x j with hlt | rfl | hgt
  · simp [Nat.choose_eq_zero_of_lt hlt, hlt.ne, not_lt.mpr hlt.le]
  · simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ht)]
    · exact fun h0 => absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
  · rw [ite_eq_right hgt.ne', ite_eq_left hgt]
    conv_lhs => rw [show x - j = (x - j - 1) + 1 by omega]
    rw [Int.alternating_sum_range_choose_eq_choose]
    ring

/-- **Pointwise lower Bonferroni inequality (`Nat.choose` form).** Truncating the alternating
inclusion–exclusion sum at an odd order `2 * L + 1` gives a lower bound for `1_{x = j}`. -/
theorem sum_neg_one_pow_mul_choose_le_indicator (x j L : ℕ) :
    ∑ t ∈ Finset.range (2 * L + 2),
        (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) ≤
      if x = j then 1 else 0 := by
  rw [sum_neg_one_pow_mul_choose_eq x j (2 * L + 1)]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [(odd_two_mul_add_one L).neg_one_pow]
    have hnonneg : (0 : ℤ) ≤ (x.choose j : ℤ) * ((x - j - 1).choose (2 * L + 1) : ℤ) := by
      positivity
    linarith
  · exact le_rfl

/-- **Pointwise upper Bonferroni inequality (`Nat.choose` form).** Truncating the alternating
inclusion–exclusion sum at an even order `2 * L` gives an upper bound for `1_{x = j}`. -/
theorem indicator_le_sum_neg_one_pow_mul_choose (x j L : ℕ) :
    (if x = j then 1 else 0) ≤
      ∑ t ∈ Finset.range (2 * L + 1),
        (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) := by
  rw [sum_neg_one_pow_mul_choose_eq x j (2 * L)]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [(even_two_mul L).neg_one_pow]
    positivity
  · exact le_rfl

/-- Relating the real descending-factorial Bonferroni sum to the integer binomial sum. -/
private theorem sum_descFactorial_div_eq_intCast (x j n : ℕ) :
    ∑ t ∈ Finset.range n,
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ) =
      ((∑ t ∈ Finset.range n,
          (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) : ℤ) : ℝ) := by
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, descFactorial_div_factorial_mul_factorial]
  push_cast
  ring

/-- **Pointwise lower Bonferroni inequality (descending-factorial form).** -/
theorem sum_neg_one_pow_descFactorial_div_le_indicator (x j L : ℕ) :
    ∑ t ∈ Finset.range (2 * L + 2),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ) ≤
      Set.indicator {j} (fun _ => (1 : ℝ)) x := by
  rw [sum_descFactorial_div_eq_intCast]
  have hcast :
      ((∑ t ∈ Finset.range (2 * L + 2),
          (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) : ℤ) : ℝ) ≤
        ((if x = j then (1 : ℤ) else 0) : ℝ) := by
    exact_mod_cast sum_neg_one_pow_mul_choose_le_indicator x j L
  refine hcast.trans_eq ?_
  by_cases hx : x = j <;> simp [Set.indicator, hx]

/-- **Pointwise upper Bonferroni inequality (descending-factorial form).** -/
theorem indicator_le_sum_neg_one_pow_descFactorial_div (x j L : ℕ) :
    Set.indicator {j} (fun _ => (1 : ℝ)) x ≤
      ∑ t ∈ Finset.range (2 * L + 1),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ) := by
  rw [sum_descFactorial_div_eq_intCast]
  have hcast :
      ((if x = j then (1 : ℤ) else 0) : ℝ) ≤
        ((∑ t ∈ Finset.range (2 * L + 1),
          (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast indicator_le_sum_neg_one_pow_mul_choose x j L
  refine le_trans ?_ hcast
  by_cases hx : x = j <;> simp [Set.indicator, hx]

/-- **Pointwise Bonferroni remainder bound.** The error of truncating the descending-factorial
inclusion–exclusion expansion of `1_{x = j}` at order `m` is at most
`(x)_{j + m + 1} / (j! (m + 1)!)`. -/
theorem abs_indicator_sub_sum_neg_one_pow_descFactorial_div_le (x j m : ℕ) :
    |Set.indicator {j} (fun _ => (1 : ℝ)) x -
        ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)| ≤
      (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (x.descFactorial (j + m + 1) : ℝ) := by
  have hnonneg :
      0 ≤ (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (x.descFactorial (j + m + 1) : ℝ) := by
    positivity
  rcases Nat.even_or_odd m with ⟨L, rfl⟩ | ⟨L, rfl⟩
  · have hup := indicator_le_sum_neg_one_pow_descFactorial_div x j L
    have hlo := sum_neg_one_pow_descFactorial_div_le_indicator x j L
    rw [show L + L = 2 * L by omega] at *
    rw [Finset.sum_range_succ, (odd_two_mul_add_one L).neg_one_pow, ← Nat.add_assoc] at hlo
    rw [abs_le]
    have hneg :
        ((-1 : ℝ) / ((j ! : ℝ) * ((2 * L + 1)! : ℝ))) * (x.descFactorial (j + 2 * L + 1) : ℝ) =
          -((1 / ((j ! : ℝ) * ((2 * L + 1)! : ℝ))) * (x.descFactorial (j + 2 * L + 1) : ℝ)) := by
      ring
    constructor <;> linarith
  · have hlo := sum_neg_one_pow_descFactorial_div_le_indicator x j L
    have hup := indicator_le_sum_neg_one_pow_descFactorial_div x j (L + 1)
    rw [show 2 * (L + 1) + 1 = (2 * L + 2) + 1 by omega, Finset.sum_range_succ,
      show 2 * L + 2 = 2 * (L + 1) by omega, (even_two_mul (L + 1)).neg_one_pow,
      show j + 2 * (L + 1) = j + (2 * L + 1) + 1 by omega,
      show 2 * (L + 1) = 2 * L + 2 by omega] at hup
    rw [abs_le]
    constructor <;> linarith

/-! ### Descending-factorial integrability and measure-level Bonferroni bounds -/

/-- **Monotonicity of descending-factorial integrability.** Under a finite measure on `ℕ`, if the
`K`-th descending factorial is integrable then every lower-order descending factorial (`k ≤ K`) is
also integrable. -/
theorem integrable_descFactorial_of_le {μ : Measure ℕ} [IsFiniteMeasure μ] {k K : ℕ}
    (hk : k ≤ K) (hK : Integrable (fun x : ℕ => (x.descFactorial K : ℝ)) μ) :
    Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) μ := by
  have hdom : Integrable (fun x : ℕ => (K : ℝ) ^ k + (x.descFactorial K : ℝ)) μ :=
    (integrable_const _).add hK
  refine hdom.mono' Measurable.of_discrete.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rcases lt_or_ge x K with hlt | hge
  · have hcast : (x.descFactorial k : ℝ) ≤ (K : ℝ) ^ k := by
      exact_mod_cast (Nat.descFactorial_le_pow x k).trans (Nat.pow_le_pow_left hlt.le k)
    linarith [show (0 : ℝ) ≤ (x.descFactorial K : ℝ) from Nat.cast_nonneg _]
  · have hle : x.descFactorial k ≤ x.descFactorial K := by
      calc
        x.descFactorial k = 1 * x.descFactorial k := (Nat.one_mul _).symm
        _ ≤ (x - k).descFactorial (K - k) * x.descFactorial k :=
          Nat.mul_le_mul_right _ (Nat.descFactorial_pos.mpr (by omega))
        _ = x.descFactorial K := Nat.descFactorial_mul_descFactorial hk
    have hcast : (x.descFactorial k : ℝ) ≤ (x.descFactorial K : ℝ) := by exact_mod_cast hle
    linarith [show (0 : ℝ) ≤ (K : ℝ) ^ k by positivity]

/-- Integrability of the truncated descending-factorial Bonferroni sum. -/
private theorem integrable_bonferroniSum {μ : Measure ℕ} [IsFiniteMeasure μ] {j m : ℕ}
    (hint : Integrable (fun x : ℕ => (x.descFactorial (j + m) : ℝ)) μ) :
    Integrable (fun x : ℕ => ∑ t ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)) μ :=
  integrable_finsetSum _ fun _ ht =>
    (integrable_descFactorial_of_le (Nat.add_le_add_left (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp ht)) j) hint).const_mul _

/-- Integrating the truncated descending-factorial Bonferroni sum term by term. -/
private theorem integral_bonferroniSum {μ : Measure ℕ} [IsFiniteMeasure μ] {j m : ℕ}
    (hint : Integrable (fun x : ℕ => (x.descFactorial (j + m) : ℝ)) μ) :
    ∫ x : ℕ,
        (∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)) ∂μ =
      ∑ t ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
          ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ := by
  rw [integral_finsetSum _ fun _ ht => (integrable_descFactorial_of_le
    (Nat.add_le_add_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) j) hint).const_mul _]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

/-- The integral of `1_{x = j}` against a finite measure `μ` is `μ.real {j}`. -/
private theorem integral_indicator_singleton_one (μ : Measure ℕ) (j : ℕ) :
    ∫ x : ℕ, Set.indicator {j} (fun _ => (1 : ℝ)) x ∂μ = μ.real {j} := by
  rw [integral_indicator (measurableSet_singleton j), setIntegral_const, smul_eq_mul, mul_one]

/-- **Lower Bonferroni bound for a point mass via factorial moments.** For any finite measure `μ`
on `ℕ` whose `(j + 2L + 1)`-th descending factorial moment is finite, the odd-order truncation of
the alternating factorial-moment sum lower-bounds `μ.real {j}`. -/
theorem bonferroni_lower_measureReal_singleton {μ : Measure ℕ} [IsFiniteMeasure μ]
    (j L : ℕ) (hint : Integrable (fun x : ℕ => (x.descFactorial (j + 2 * L + 1) : ℝ)) μ) :
    ∑ t ∈ Finset.range (2 * L + 2),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
          ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ ≤
      μ.real {j} := by
  have hint' : Integrable (fun x : ℕ => (x.descFactorial (j + (2 * L + 1)) : ℝ)) μ := by
    simpa [Nat.add_assoc] using hint
  rw [← integral_bonferroniSum hint', ← integral_indicator_singleton_one μ j]
  exact integral_mono (integrable_bonferroniSum hint')
    ((integrable_const _).indicator (measurableSet_singleton j))
    fun x => sum_neg_one_pow_descFactorial_div_le_indicator x j L

/-- **Upper Bonferroni bound for a point mass via factorial moments.** For any finite measure `μ`
on `ℕ` whose `(j + 2L)`-th descending factorial moment is finite, the even-order truncation of the
alternating factorial-moment sum upper-bounds `μ.real {j}`. -/
theorem bonferroni_upper_measureReal_singleton {μ : Measure ℕ} [IsFiniteMeasure μ]
    (j L : ℕ) (hint : Integrable (fun x : ℕ => (x.descFactorial (j + 2 * L) : ℝ)) μ) :
    μ.real {j} ≤
      ∑ t ∈ Finset.range (2 * L + 1),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
          ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ := by
  rw [← integral_bonferroniSum hint, ← integral_indicator_singleton_one μ j]
  exact integral_mono ((integrable_const _).indicator (measurableSet_singleton j))
    (integrable_bonferroniSum hint)
    fun x => indicator_le_sum_neg_one_pow_descFactorial_div x j L

/-- **Quantitative Bonferroni remainder bound for a point mass.** For any finite measure `μ` on `ℕ`
with finite `(j + m + 1)`-th descending factorial moment, the truncation error at order `m` is at
most `(1 / (j! (m + 1)!)) * ∫ (x)_{j + m + 1} dμ`. -/
theorem abs_measureReal_singleton_sub_bonferroni_le {μ : Measure ℕ} [IsFiniteMeasure μ]
    (j m : ℕ) (hint : Integrable (fun x : ℕ => (x.descFactorial (j + m + 1) : ℝ)) μ) :
    |μ.real {j} -
        ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
            ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ| ≤
      (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) *
        ∫ x : ℕ, (x.descFactorial (j + m + 1) : ℝ) ∂μ := by
  have hint_m : Integrable (fun x : ℕ => (x.descFactorial (j + m) : ℝ)) μ :=
    integrable_descFactorial_of_le (Nat.le_succ _) hint
  have hind_int : Integrable (Set.indicator {j} (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (measurableSet_singleton j)
  rw [← integral_bonferroniSum hint_m, ← integral_indicator_singleton_one μ j,
    ← integral_sub hind_int (integrable_bonferroniSum hint_m), ← integral_const_mul]
  calc
    |∫ x : ℕ, (Set.indicator {j} (fun _ => (1 : ℝ)) x - ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)) ∂μ|
        ≤ ∫ x : ℕ, |Set.indicator {j} (fun _ => (1 : ℝ)) x - ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)| ∂μ := by
          simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs
    _ ≤ ∫ x : ℕ, (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (x.descFactorial (j + m + 1) : ℝ) ∂μ :=
        integral_mono (hind_int.sub (integrable_bonferroniSum hint_m)).abs (hint.const_mul _)
          fun x => abs_indicator_sub_sum_neg_one_pow_descFactorial_div_le x j m

/-! ### Discrete Scheffé's lemma for total variation on countable spaces -/

/-- For a finite measure on a countable space with measurable singletons, the real singleton masses
sum to the total real mass. -/
private theorem hasSum_measureReal_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    HasSum (fun x => μ.real {x}) (μ.real Set.univ) := by
  have henn : ∑' x, μ {x} = μ Set.univ := by
    simpa using μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hs : HasSum (fun x => (μ {x}).toReal) (∑' x, (μ {x}).toReal) :=
    (ENNReal.summable_toReal (henn ▸ measure_ne_top μ Set.univ)).hasSum
  rwa [← ENNReal.tsum_toReal_eq (fun x => measure_ne_top μ {x}), henn] at hs

/-- Splitting `tvDist ν μ` into total-mass difference plus twice the negative-part series. -/
private theorem tvDist_eq_sub_add_two_mul_tsum_max {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    tvDist ν μ =
      (ν.real Set.univ - μ.real Set.univ) + 2 * ∑' x, max (μ.real {x} - ν.real {x}) 0 := by
  have hν := hasSum_measureReal_singleton ν
  have hμ := hasSum_measureReal_singleton μ
  have hmax_sum : Summable (fun x => max (μ.real {x} - ν.real {x}) 0) :=
    hμ.summable.of_nonneg_of_le (fun _ => le_max_right _ _) fun x =>
      max_le (by linarith [measureReal_nonneg (μ := ν) (s := {x})]) measureReal_nonneg
  have hsplit (x : α) :
      |ν.real {x} - μ.real {x}| =
        (ν.real {x} - μ.real {x}) + 2 * max (μ.real {x} - ν.real {x}) 0 := by
    rcases le_total (ν.real {x}) (μ.real {x}) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  rw [tvDist_eq_tsum_abs_singleton]
  simp_rw [hsplit]
  rw [Summable.tsum_add (hν.summable.sub hμ.summable) (hmax_sum.mul_left 2),
    Summable.tsum_sub hν.summable hμ.summable, hν.tsum_eq, hμ.tsum_eq, tsum_mul_left]

/-- Bounding the series of a nonnegative dominated function by a finite sum plus the dominator's
tail. -/
private theorem tsum_le_finset_sum_add_tail {α : Type*} {f b : α → ℝ}
    (hb : Summable b) (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x ≤ b x) (F : Finset α) :
    ∑' x, f x ≤ (∑ x ∈ F, f x) + ((∑' x, b x) - ∑ x ∈ F, b x) := by
  classical
  have hf : Summable f := hb.of_nonneg_of_le hf0 hfb
  let d : α → ℝ := fun x => if x ∈ F then f x - b x else 0
  have hd : Summable d := summable_of_ne_finset_zero fun x hx => ite_eq_right hx
  have hle : ∀ x, f x ≤ b x + d x := fun x => by
    by_cases hx : x ∈ F <;> simp [d, hx, hfb x]
  have hd_sum : ∑' x, d x = ∑ x ∈ F, (f x - b x) := by
    rw [tsum_eq_sum (s := F) fun x hx => ite_eq_right hx]
    exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
  calc
    ∑' x, f x ≤ ∑' x, (b x + d x) := hf.tsum_le_tsum hle (hb.add hd)
    _ = (∑' x, b x) + ∑' x, d x := hb.tsum_add hd
    _ = (∑ x ∈ F, f x) + ((∑' x, b x) - ∑ x ∈ F, b x) := by
      rw [hd_sum, Finset.sum_sub_distrib]; ring

/-- **Discrete Scheffé's lemma for total variation.** On a countable space with measurable
singletons, if finite measures `ν i` converge pointwise on every singleton to a finite measure `μ`
and their total masses converge to `μ.real Set.univ`, then `tvDist (ν i) μ → 0` along any filter
`l` (no countability hypothesis on `l` is needed). -/
theorem tendsto_tvDist_of_tendsto_measureReal_singleton_countable {α ι : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {l : Filter ι} {ν : ι → Measure α} {μ : Measure α}
    [∀ i, IsFiniteMeasure (ν i)] [IsFiniteMeasure μ]
    (hpt : ∀ x, Tendsto (fun i => (ν i).real {x}) l (𝓝 (μ.real {x})))
    (huniv : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 (μ.real Set.univ))) :
    Tendsto (fun i => tvDist (ν i) μ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hμ := hasSum_measureReal_singleton μ
  obtain ⟨F, hF⟩ : ∃ F : Finset α, μ.real Set.univ - ∑ x ∈ F, μ.real {x} < ε / 6 := by
    obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.mp hμ (ε / 6) (by positivity)).exists
    rw [Real.dist_eq, abs_lt] at hF
    exact ⟨F, by linarith⟩
  have hfin : Tendsto (fun i => ∑ x ∈ F, max (μ.real {x} - (ν i).real {x}) 0) l (𝓝 0) := by
    simpa using tendsto_finsetSum F fun x _ =>
      ((tendsto_const_nhds (x := μ.real {x})).sub (hpt x)).max (tendsto_const_nhds (x := (0 : ℝ)))
  have h1 : ∀ᶠ i in l, (ν i).real Set.univ - μ.real Set.univ < ε / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp huniv (ε / 3) (by positivity)] with i hi
    rw [Real.dist_eq, abs_lt] at hi; linarith
  have h2 : ∀ᶠ i in l, ∑ x ∈ F, max (μ.real {x} - (ν i).real {x}) 0 < ε / 6 := by
    filter_upwards [Metric.tendsto_nhds.mp hfin (ε / 6) (by positivity)] with i hi
    rw [Real.dist_eq, sub_zero, abs_lt] at hi
    obtain ⟨_, hi_ub⟩ := hi
    exact hi_ub
  filter_upwards [h1, h2] with i hi1 hi2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg, tvDist_eq_sub_add_two_mul_tsum_max]
  have htsum := tsum_le_finset_sum_add_tail (f := fun x => max (μ.real {x} - (ν i).real {x}) 0)
    hμ.summable (fun _ => le_max_right _ _)
    (fun x => max_le (by linarith [measureReal_nonneg (μ := ν i) (s := {x})]) measureReal_nonneg) F
  rw [hμ.tsum_eq] at htsum
  linarith

/-! ### Factorial-moment criterion for Poisson convergence -/

/-- The alternating Bonferroni partial sums at the Poisson factorial moments `r ^ k` converge to
the Poisson point mass `(poissonMeasure r).real {j}` as the truncation order grows. -/
private theorem tendsto_bonferroni_poisson (r : ℝ≥0) (j : ℕ) :
    Tendsto
      (fun m => ∑ t ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (r : ℝ) ^ (j + t))
      atTop (𝓝 ((poissonMeasure r).real {j})) := by
  have hexp : HasSum (fun t : ℕ => (-(r : ℝ)) ^ t / (t ! : ℝ)) (Real.exp (-(r : ℝ))) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-(r : ℝ))
  have hlim := (hexp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
    ((r : ℝ) ^ j / (j ! : ℝ))
  refine hlim.congr' (Eventually.of_forall fun m => ?_) |>.trans ?_
  · rw [Function.comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_add, neg_eq_neg_one_mul, mul_pow]
    ring
  · rw [poissonMeasure_real_singleton, show (r : ℝ) ^ j / (j ! : ℝ) * Real.exp (-(r : ℝ)) =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (j ! : ℝ) by ring]

/-- The Poisson Bonferroni remainder `(r ^ (j + m + 1)) / (j! (m + 1)!)` vanishes as `m → ∞`. -/
private theorem tendsto_poisson_bonferroni_remainder (r : ℝ≥0) (j : ℕ) :
    Tendsto
      (fun m => (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (r : ℝ) ^ (j + m + 1))
      atTop (𝓝 0) := by
  have hterm : Tendsto (fun n : ℕ => (r : ℝ) ^ n / (n ! : ℝ)) atTop (𝓝 0) :=
    (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable.tendsto_atTop_zero
  have hshift := (hterm.comp (tendsto_add_atTop_nat 1)).const_mul ((r : ℝ) ^ j / (j ! : ℝ))
  rw [mul_zero] at hshift
  refine hshift.congr fun m => ?_
  rw [Function.comp_apply, show j + m + 1 = j + (m + 1) by omega, pow_add]
  ring

/-- **Point-mass Poisson convergence from factorial moments of orders `≥ j`.** Along an arbitrary
filter `l`, if finite measures `ν i` on `ℕ` have eventually integrable descending factorials of
every order `k ≥ j` with expectations converging to `(r : ℝ) ^ k`, then
`(ν i).real {j} → (poissonMeasure r).real {j}`. -/
theorem tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments_of_ge {ι : Type*}
    {l : Filter ι} {ν : ι → Measure ℕ} [∀ i, IsFiniteMeasure (ν i)] (r : ℝ≥0) (j : ℕ)
    (hfinite : ∀ k, j ≤ k →
      ∀ᶠ i in l, Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν i))
    (hmom : ∀ k, j ≤ k →
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun i => (ν i).real {j}) l (𝓝 ((poissonMeasure r).real {j})) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hP := Metric.tendsto_nhds.mp (tendsto_bonferroni_poisson r j) (ε / 3) (by positivity)
  have hR := Metric.tendsto_nhds.mp (tendsto_poisson_bonferroni_remainder r j) (ε / 3)
    (by positivity)
  obtain ⟨m, hmP, hmR⟩ := (hP.and hR).exists
  let P : ℝ := ∑ t ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (r : ℝ) ^ (j + t)
  let S : ι → ℝ := fun i => ∑ t ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂ν i
  have hS : Tendsto S l (𝓝 P) :=
    tendsto_finsetSum _ fun t _ => (hmom (j + t) (Nat.le_add_right j t)).const_mul _
  have hE : Tendsto (fun i => (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) *
      ∫ x : ℕ, (x.descFactorial (j + m + 1) : ℝ) ∂ν i) l
      (𝓝 ((1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (r : ℝ) ^ (j + m + 1))) :=
    (hmom (j + m + 1) (by omega)).const_mul _
  have hE_ev : ∀ᶠ i in l, (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) *
      ∫ x : ℕ, (x.descFactorial (j + m + 1) : ℝ) ∂ν i < ε / 3 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmR
    exact hE.eventually (gt_mem_nhds hmR)
  filter_upwards [hfinite (j + m + 1) (by omega),
    Metric.tendsto_nhds.mp hS (ε / 3) (by positivity), hE_ev] with i hi_int hiS hiE
  have hbonf := abs_measureReal_singleton_sub_bonferroni_le (μ := ν i) j m hi_int
  rw [Real.dist_eq] at hmP hiS ⊢
  have htri1 := abs_sub_le ((ν i).real {j}) (S i) ((poissonMeasure r).real {j})
  have htri2 := abs_sub_le (S i) P ((poissonMeasure r).real {j})
  linarith

/-- **Total-variation Poisson convergence from factorial moments (general filter).** If finite
measures `ν i` on `ℕ` have eventually integrable descending factorials of every order with
expectations converging to `(r : ℝ) ^ k`, then `tvDist (ν i) (poissonMeasure r) → 0`. -/
theorem tendsto_tvDist_poissonMeasure_of_factorial_moments {ι : Type*} {l : Filter ι}
    {ν : ι → Measure ℕ} [∀ i, IsFiniteMeasure (ν i)] (r : ℝ≥0)
    (hfinite : ∀ k, ∀ᶠ i in l, Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν i))
    (hmom : ∀ k : ℕ,
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun i => tvDist (ν i) (poissonMeasure r)) l (𝓝 0) := by
  have huniv : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 ((poissonMeasure r).real Set.univ)) := by
    simpa [Nat.descFactorial_zero, integral_const, smul_eq_mul, mul_one, pow_zero, probReal_univ]
      using hmom 0
  exact tendsto_tvDist_of_tendsto_measureReal_singleton_countable
    (fun j => tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments_of_ge r j
      (fun k _ => hfinite k) (fun k _ => hmom k))
    huniv

/-- **Weak convergence in `ProbabilityMeasure ℕ` from factorial moments.** -/
theorem tendsto_toProbabilityMeasure_poissonMeasure_of_factorial_moments {ι : Type*} {l : Filter ι}
    {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)] (r : ℝ≥0)
    (hfinite : ∀ k, ∀ᶠ i in l, Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν i))
    (hmom : ∀ k : ℕ,
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun i => (ν i).toProbabilityMeasure) l
      (𝓝 (poissonMeasure r).toProbabilityMeasure) :=
  ProbabilityMeasure.tendsto_of_tendsto_tvDist <|
    tendsto_tvDist_poissonMeasure_of_factorial_moments r hfinite hmom

/-- **Convergence in distribution to a Poisson random variable via factorial moments.** -/
theorem tendstoInDistribution_poisson_of_factorial_moments {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}
    {X : (i : ι) → Ω i → ℕ} {Z : Ω' → ℕ} (r : ℝ≥0)
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : HasLaw Z (poissonMeasure r) μ')
    (hfinite : ∀ k, ∀ᶠ i in l, Integrable (fun ω => ((X i ω).descFactorial k : ℝ)) (μ i))
    (hmom : ∀ k : ℕ,
      Tendsto (fun i => ∫ ω, ((X i ω).descFactorial k : ℝ) ∂μ i) l (𝓝 ((r : ℝ) ^ k))) :
    TendstoInDistribution X l Z μ μ' := by
  have (i : ι) : IsProbabilityMeasure ((μ i).map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
  have hfin_map (k : ℕ) :
      ∀ᶠ i in l, Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) ((μ i).map (X i)) := by
    filter_upwards [hfinite k] with i hi
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable (hX i)).mpr hi
  have hmom_map (k : ℕ) :
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂((μ i).map (X i))) l
        (𝓝 ((r : ℝ) ^ k)) :=
    (hmom k).congr fun i => (integral_map (hX i)
      (f := fun x : ℕ => (x.descFactorial k : ℝ)) Measurable.of_discrete.aestronglyMeasurable).symm
  refine ⟨hX, hZ.aemeasurable, ?_⟩
  have hlim := tendsto_toProbabilityMeasure_poissonMeasure_of_factorial_moments
    (ν := fun i => (μ i).map (X i)) r hfin_map hmom_map
  have heq : (μ'.map Z).toProbabilityMeasure = (poissonMeasure r).toProbabilityMeasure :=
    Subtype.ext hZ.map_eq
  rwa [heq]

/-- **Factorial-moment Poisson criterion (point masses).** For probability laws on `ℕ` with finite
factorial moments converging to `r ^ k` for every `k`, every point mass converges to the
corresponding `Poisson(r)` mass, including `r = 0`. -/
theorem poisson_pointMass_limit_of_factorial_moments
    (ν : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (ν n)] (r : ℝ≥0)
    (hfinite : ∀ n k,
      Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν n))
    (hmom : ∀ k : ℕ,
      Tendsto (fun n => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν n)
        atTop (𝓝 ((r : ℝ) ^ k))) :
    ∀ j : ℕ, Tendsto (fun n => (ν n {j}).toReal) atTop
      (𝓝 ((ProbabilityTheory.poissonMeasure r {j}).toReal)) :=
  fun j => tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments_of_ge r j
    (fun k _ => Eventually.of_forall fun n => hfinite n k) (fun k _ => hmom k)

/-- **Factorial-moment Poisson criterion (total variation).** For probability laws on `ℕ` whose
finite factorial moments converge to `r ^ k` for every `k`, the countable discrete total-variation
distance `(1 / 2) * ∑' j, |(ν n {j}).toReal - (poissonMeasure r {j}).toReal|` tends to `0`,
including `r = 0`. -/
theorem poisson_totalVariation_limit_of_factorial_moments
    (ν : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (ν n)] (r : ℝ≥0)
    (hfinite : ∀ n k,
      Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν n))
    (hmom : ∀ k : ℕ,
      Tendsto (fun n => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν n)
        atTop (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun n => (1 / 2 : ℝ) * ∑' j : ℕ,
        |(ν n {j}).toReal - (ProbabilityTheory.poissonMeasure r {j}).toReal|)
      atTop (𝓝 0) := by
  have htv := tendsto_tvDist_poissonMeasure_of_factorial_moments (ν := ν) r
    (fun k => Eventually.of_forall fun n => hfinite n k) hmom
  simpa only [tvDist_eq_tsum_abs_singleton, measureReal_def, mul_zero] using
    htv.const_mul (1 / 2 : ℝ)

/-! ### Worked examples and sharpness checks -/

/-- Exact descending factorial moments of the binomial distribution:
`∫ (x)_k dBin(n, p) = (n)_k p ^ k`. -/
private theorem integral_descFactorial_binomial (n k : ℕ) (p : unitInterval) :
    ∫ x : ℕ, (x.descFactorial k : ℝ) ∂binomial n p =
      (n.descFactorial k : ℝ) * (p : ℝ) ^ k := by
  rw [integral_binomial]
  rcases lt_or_ge n k with hlt | hle
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun x hx => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hx) hlt),
        Nat.cast_zero, smul_zero]
  · rw [← Nat.range_succ_eq_Iic, show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add]
    have hlow : ∑ x ∈ Finset.range k,
        ((n.choose x : ℝ) * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ (n - x)) •
          (x.descFactorial k : ℝ) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hx), Nat.cast_zero, smul_zero]
    rw [hlow, zero_add]
    have hterm (j : ℕ) :
        ((n.choose (k + j) : ℝ) * (p : ℝ) ^ (k + j) * (1 - (p : ℝ)) ^ (n - (k + j))) •
            ((k + j).descFactorial k : ℝ) =
          (n.descFactorial k : ℝ) * (p : ℝ) ^ k *
            ((p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - k - j) * ((n - k).choose j : ℝ)) := by
      have hnat : n.choose (k + j) * (k + j).descFactorial k =
          n.descFactorial k * (n - k).choose j := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
        have hcm := Nat.choose_mul (n := n) (k := k + j) (s := k) (Nat.le_add_right k j)
        rw [Nat.add_sub_cancel_left] at hcm
        nlinarith
      have hcast : (n.choose (k + j) : ℝ) * ((k + j).descFactorial k : ℝ) =
          (n.descFactorial k : ℝ) * ((n - k).choose j : ℝ) := by exact_mod_cast hnat
      rw [smul_eq_mul, pow_add, show n - (k + j) = n - k - j by omega]
      linear_combination (p : ℝ) ^ k * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - k - j) * hcast
    simp_rw [hterm, ← Finset.mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]

/-- If `n * p_n → r`, then `(n)_k * p_n ^ k → r ^ k` for every `k : ℕ`. -/
private theorem tendsto_descFactorial_mul_pow {p : ℕ → ℝ} {r : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 r)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) * p n ^ k) atTop (𝓝 (r ^ k))
  | 0 => by simp
  | k + 1 => by
    have hp0 : Tendsto p atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) * p n) * (n : ℝ)⁻¹) atTop (𝓝 (r * 0)) :=
        hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    have hfac : Tendsto (fun n : ℕ => (n : ℝ) * p n - (k : ℝ) * p n) atTop (𝓝 r) := by
      simpa using hp.sub (hp0.const_mul (k : ℝ))
    have hprod := (tendsto_descFactorial_mul_pow hp k).mul hfac
    rw [← pow_succ] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn, pow_succ]
    ring

/-- **Worked example (Poisson limit of binomial laws).** Whenever `n * p n → r`, the binomial laws
`Bin(n, p n)` converge to `poissonMeasure r` in point masses and in total variation. -/
example (p : ℕ → unitInterval) (r : ℝ≥0)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 (r : ℝ))) :
    (∀ j : ℕ, Tendsto (fun n => (binomial n (p n) {j}).toReal) atTop
      (𝓝 ((poissonMeasure r {j}).toReal))) ∧
    Tendsto (fun n => (1 / 2 : ℝ) * ∑' j : ℕ,
        |(binomial n (p n) {j}).toReal - (poissonMeasure r {j}).toReal|)
      atTop (𝓝 0) := by
  have hfin : ∀ n k, Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (binomial n (p n)) :=
    fun n k => integrable_binomial _
  have hmom : ∀ k : ℕ,
      Tendsto (fun n => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂binomial n (p n))
        atTop (𝓝 ((r : ℝ) ^ k)) := by
    intro k
    simp_rw [integral_descFactorial_binomial]
    exact tendsto_descFactorial_mul_pow hp k
  exact ⟨poisson_pointMass_limit_of_factorial_moments (fun n => binomial n (p n)) r hfin hmom,
    poisson_totalVariation_limit_of_factorial_moments (fun n => binomial n (p n)) r hfin hmom⟩

/-- **Worked example (`r = 0` check via `Ber(1 / (n + 1))`).** At rate `0`, `poissonMeasure 0` is
`Measure.dirac 0`; the Bernoulli laws with success probability `1 / (n + 1)` satisfy all
factorial-moment hypotheses at `r = 0` and have exact total-variation distance `1 / (n + 1)` from
`poissonMeasure 0`. -/
example :
    let p : ℕ → unitInterval := fun n =>
      ⟨1 / (n + 1 : ℝ), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    let ν : ℕ → Measure ℕ := fun n => bernoulliMeasure (1 : ℕ) 0 (p n)
    (∀ n, (1 / 2 : ℝ) * ∑' j : ℕ,
        |(ν n {j}).toReal - (poissonMeasure 0 {j}).toReal| = 1 / (n + 1 : ℝ)) ∧
    Tendsto (fun n => (1 / 2 : ℝ) * ∑' j : ℕ,
        |(ν n {j}).toReal - (poissonMeasure 0 {j}).toReal|) atTop (𝓝 0) := by
  intro p ν
  refine ⟨fun n => ?_, ?_⟩
  · rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have h0 : (ν n {0}).toReal = 1 - (p n : ℝ) := by simp [ν, unitInterval.coe_symm_eq]
      have h1 : (ν n {1}).toReal = (p n : ℝ) := by simp [ν]
      rw [h0, h1, poissonMeasure_zero]
      simp [Measure.dirac_apply' _ (measurableSet_singleton _),
        abs_of_nonneg (unitInterval.nonneg _)]
      simp only [p, one_div]; ring
    · intro j hj
      have hj0 : j ≠ 0 := fun h => hj (by simp [h])
      have hj1 : j ≠ 1 := fun h => hj (by simp [h])
      have hber : ν n {j} = 0 := bernoulliMeasure_apply_of_notMem_of_notMem (p n)
        (measurableSet_singleton j) (by simpa [eq_comm] using hj1) (by simpa [eq_comm] using hj0)
      simp [hber, poissonMeasure_zero, Measure.dirac_apply' _ (measurableSet_singleton _), hj0]
  · have hfin (n k : ℕ) : Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν n) := by
      simpa only [ν, ← binomial_one_eq_bernoulliMeasure] using integrable_binomial _
    have hmom (k : ℕ) :
        Tendsto (fun n => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν n) atTop (𝓝 ((0 : ℝ) ^ k)) := by
      have hbin (n : ℕ) : ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν n =
          ((1 : ℕ).descFactorial k : ℝ) * (p n : ℝ) ^ k := by
        simpa only [ν, ← binomial_one_eq_bernoulliMeasure] using
          integral_descFactorial_binomial 1 k (p n)
      simp_rw [hbin]
      match k with
      | 0 => simp
      | 1 =>
        have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa [p, one_div] using hinv
      | k + 2 => simp
    exact poisson_totalVariation_limit_of_factorial_moments ν 0 hfin hmom

/-- **Sharpness check (convergence of all factorial moments is necessary).** The probability law
`(1/2) δ₀ + (1/2) δ₂` matches the `Poisson(1)` factorial moments of orders `k = 0, 1, 2` (all equal
to `1`), yet its point mass at `0` is `1 / 2 ≠ exp (-1) = (poissonMeasure 1).real {0}`. -/
example :
    let μ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    IsProbabilityMeasure μ ∧
    (∀ k ≤ 2, ∫ x : ℕ, (x.descFactorial k : ℝ) ∂μ = (1 : ℝ) ^ k) ∧
    (μ {0}).toReal ≠ (poissonMeasure 1 {0}).toReal := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hmom : ∀ k ≤ 2, ∫ x : ℕ, (x.descFactorial k : ℝ) ∂μ = (1 : ℝ) ^ k := by
    intro k hk
    have hint0 : Integrable (fun x : ℕ => (x.descFactorial k : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hint2 : Integrable (fun x : ℕ => (x.descFactorial k : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 from rfl,
      integral_add_measure hint0 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by simp,
      smul_eq_mul, smul_eq_mul]
    interval_cases k <;> norm_num [Nat.descFactorial]
  refine ⟨hprob, hmom, ?_⟩
  have hμ0 : (μ {0}).toReal = (1 / 2 : ℝ) := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hpo0 : (poissonMeasure 1 {0}).toReal = Real.exp (-1) := by
    simpa [measureReal_def] using poissonMeasure_real_singleton (1 : ℝ≥0) 0
  rw [hμ0, hpo0]
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  exact ne_of_gt <| by rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) hexp

/-- Heavy-tailed weights on `ℕ`: `w 0 = 0` and `w n = 1 / (n (n + 1))` for `n ≥ 1`. -/
private def heavyTailWeight (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / ((n : ℝ) * ((n : ℝ) + 1))

/-- The heavy-tailed weights are nonnegative and sum to `1`. -/
private theorem hasSum_heavyTailWeight : HasSum heavyTailWeight 1 := by
  have htel : HasSum (fun n : ℕ => (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hinv : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        have h : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa only [one_div] using h
      have hpart (N : ℕ) : ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) =
          1 - 1 / (N + 1 : ℝ) := by
        simpa [add_assoc, one_add_one_eq_two] using
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + 1)) N
      simp_rw [hpart]
      simpa using tendsto_const_nhds.sub hinv
    · exact fun n => sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, show heavyTailWeight 0 = 0 by
    simp [heavyTailWeight], sub_zero]
  refine htel.congr_fun fun n => ?_
  simp only [heavyTailWeight, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
  ring

/-- The heavy-tailed probability measure `μ {0} = 0`, `μ {n} = 1 / (n (n + 1))` for `n ≥ 1`. -/
private def heavyTailMeasure : Measure ℕ :=
  Measure.sum fun n => ENNReal.ofReal (heavyTailWeight n) • Measure.dirac n

private theorem heavyTailMeasure_singleton (n : ℕ) :
    heavyTailMeasure {n} = ENNReal.ofReal (heavyTailWeight n) := by
  rw [heavyTailMeasure, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp
  · intro m hm
    simp [Measure.dirac_apply' _ (measurableSet_singleton n), Ne.symm hm]

private theorem heavyTailMeasure_not_integrable_descFactorial (k : ℕ) :
    ¬ Integrable (fun x : ℕ => (x.descFactorial (k + 1) : ℝ)) heavyTailMeasure := by
  intro hint
  apply Real.not_summable_natCast_inv
  have hw0 (n : ℕ) : 0 ≤ heavyTailWeight n := by dsimp [heavyTailWeight]; split_ifs <;> positivity
  have hsumm : Summable (fun n : ℕ => (n.descFactorial (k + 1) : ℝ) * heavyTailWeight n) := by
    have hlt := (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => Nat.cast_nonneg _)).mp
      hint.hasFiniteIntegral
    rw [lintegral_countable'] at hlt
    have htsum : ∑' n : ℕ, ENNReal.ofReal
        ((n.descFactorial (k + 1) : ℝ) * heavyTailWeight n) ≠ ∞ :=
      ne_of_lt <| lt_of_eq_of_lt (tsum_congr fun n => by
        rw [heavyTailMeasure_singleton n, ENNReal.ofReal_mul (Nat.cast_nonneg _)]) hlt
    exact (ENNReal.summable_toReal htsum).congr fun n =>
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (hw0 n))
  rw [← summable_nat_add_iff (k + 1)] at hsumm ⊢
  refine (hsumm.mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  set m : ℕ := n + (k + 1)
  have hge : m ≤ m.descFactorial (k + 1) := by
    have hmul := Nat.descFactorial_mul_descFactorial (k := 1) (m := k + 1) (n := m)
      (Nat.succ_le_succ (Nat.zero_le k))
    simp only [Nat.descFactorial_one, Nat.add_sub_cancel] at hmul
    exact (Nat.one_mul m).symm.trans_le <|
      (Nat.mul_le_mul_right m (Nat.descFactorial_pos.mpr (by omega))).trans_eq hmul
  have hcast : (m : ℝ) ≤ (m.descFactorial (k + 1) : ℝ) := by exact_mod_cast hge
  have hw_eq : heavyTailWeight m = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
    simp [heavyTailWeight, show m ≠ 0 by omega]
  rw [hw_eq]
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  calc
    ((m : ℝ))⁻¹ ≤ 2 * (1 / ((m : ℝ) + 1)) := by
      rw [one_div, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ hmpos]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      linarith
    _ = 2 * ((m : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1)))) := by field_simp [hmpos.ne']
    _ ≤ 2 * ((m.descFactorial (k + 1) : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1)))) := by gcongr

/-- **Sharpness check (integrability `hfinite` is necessary).** For the heavy-tailed probability
law `heavyTailMeasure` on `ℕ`, every descending factorial of order `k ≥ 1` fails to be integrable,
so its Bochner integral defaults to `0 = 0 ^ k`. Thus `∫ (x)_k dμ = 0 ^ k` for every `k : ℕ`, yet
`(μ {0}).toReal = 0 ≠ 1 = (poissonMeasure 0 {0}).toReal`. -/
example :
    IsProbabilityMeasure heavyTailMeasure ∧
    (∀ k : ℕ, ∫ x : ℕ, (x.descFactorial k : ℝ) ∂heavyTailMeasure = (0 : ℝ) ^ k) ∧
    (heavyTailMeasure {0}).toReal ≠ (poissonMeasure 0 {0}).toReal := by
  have hw0 (n : ℕ) : 0 ≤ heavyTailWeight n := by dsimp [heavyTailWeight]; split_ifs <;> positivity
  have hprob : IsProbabilityMeasure heavyTailMeasure :=
    HasSum.isProbabilityMeasure_sum_dirac (d := id) hw0 hasSum_heavyTailWeight
  refine ⟨hprob, fun k => ?_, ?_⟩
  · cases k with
    | zero => simp [Nat.descFactorial_zero, integral_const, probReal_univ]
    | succ k =>
      rw [zero_pow (Nat.succ_ne_zero k)]
      exact integral_undef (heavyTailMeasure_not_integrable_descFactorial k)
  · rw [heavyTailMeasure_singleton 0, poissonMeasure_zero]
    simp [heavyTailWeight]

/-- **Sharpness check (total-mass convergence is necessary in discrete Scheffé).** The Dirac
measures `Measure.dirac n` converge pointwise on every singleton to the zero measure `0`, yet
`tvDist (Measure.dirac n) 0 = 1` does not tend to `0`. -/
example :
    (∀ x : ℕ, Tendsto (fun n : ℕ => (Measure.dirac n).real {x}) atTop
      (𝓝 ((0 : Measure ℕ).real {x}))) ∧
    ¬ Tendsto (fun n : ℕ => tvDist (Measure.dirac n) (0 : Measure ℕ)) atTop (𝓝 0) := by
  constructor
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop x] with n hn
    simp [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x), hn.ne']
  · have htv (n : ℕ) : tvDist (Measure.dirac n) (0 : Measure ℕ) = 1 := by
      rw [tvDist_eq_tsum_abs_singleton, tsum_eq_single n]
      · simp [measureReal_def]
      · intro x hx
        simp [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x), hx]
    simp_rw [htv]
    intro h
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at h01

end TauCeti.Probability
