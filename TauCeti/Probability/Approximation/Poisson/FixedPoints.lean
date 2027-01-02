/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.GeneratingFunction
import TauCeti.Combinatorics.Derangements.Exponential
import TauCeti.Combinatorics.Derangements.FixedPoints
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Fixed points of a uniform permutation are close to Poisson

Let `σ` be a uniformly random permutation of a finite type `α` with `n` elements. The number of
fixed points of `σ` takes the value `j` with probability
`n.choose j * numDerangements (n - j) / n!`. Its law is within `2 ^ (n + 1) / (n + 1)!` of the
Poisson law with rate `1` in total variation (with Mathlib's normalization, in which the
distance of two probability measures is at most `2`).

The mass at `j ≤ n` is `(numDerangements (n - j) / (n - j)!) / j!`, and the proportion of
derangements differs from `exp (-1)` by at most `1 / (n - j + 1)!`. These differences add up to
`(2 ^ (n + 1) - 1) / (n + 1)!`, and the Poisson mass above `n` is at most `1 / (n + 1)!`
(`TauCeti.Probability.poissonMeasure_real_Ici_le`).

The distance is also computed exactly. The proportion of derangements of `m` points is at least
`exp (-1)` for even `m` and at most `exp (-1)` for odd `m`, so for `j ≤ n` the sign of the
difference of the masses at `j` is `(-1) ^ (n - j)`. The alternating sum of the masses of the count
is the value at `-1` of its probability generating function, `∑ i ≤ n, (x - 1) ^ i / i!`.

## Main statements

* `measureReal_map_card_fixedPoints_singleton`: the law of the number of fixed points.
* `tvDist_fixedPoints_le`: the law of the number of fixed points is within
  `2 ^ (n + 1) / (n + 1)!` of `Po(1)`.
* `pgf_card_fixedPoints`: the probability generating function of the number of fixed points is the
  partial sum `∑ i ≤ n, (x - 1) ^ i / i!` of the exponential series at `x - 1`.
* `tvDist_fixedPoints_eq`: the exact distance between the law of the number of fixed points and
  `Po(1)`, for every `n`.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293;
  arXiv:1109.1880, version 1. Example 4.21, p. 57, proves the bound `4 / n` in the half
  normalization by exchangeable pairs; the bound here is smaller for every `n ≥ 1`.
-/

public section

open Equiv Finset MeasureTheory ProbabilityTheory

open scoped Nat NNReal

namespace TauCeti.Probability

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace (Perm α)]
  [MeasurableSingletonClass (Perm α)]

/-- Under the uniform law on the permutations of `α`, the number of fixed points takes the value
`j` with probability `(card α).choose j * numDerangements (card α - j) / (card α)!`. -/
theorem measureReal_map_card_fixedPoints_singleton (j : ℕ) :
    ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}).real {j} =
      (Fintype.card α).choose j * numDerangements (Fintype.card α - j) / (Fintype.card α)! := by
  rw [← coe_univ, measureReal_map_uniformOn_finset_apply _ _ (measurableSet_singleton j)]
  simp only [Set.mem_singleton_iff, card_univ]
  rw [card_filter_card_fixedPoints_eq, Fintype.card_perm]
  norm_cast

/-- For `j ≤ card α`, the number of fixed points of a uniform permutation of `α` is `j` with
probability `1 / j!` times the proportion of derangements among the permutations of `card α - j`
points. -/
theorem measureReal_map_card_fixedPoints_singleton_eq_div_div {j : ℕ} (hj : j ≤ Fintype.card α) :
    ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}).real {j} =
      numDerangements (Fintype.card α - j) / (Fintype.card α - j)! / j ! := by
  rw [measureReal_map_card_fixedPoints_singleton, Nat.cast_choose ℝ hj]
  field_simp

/-- For `j > card α`, the number of fixed points of a permutation of `α` is never `j`. -/
theorem measureReal_map_card_fixedPoints_singleton_eq_zero {j : ℕ} (hj : Fintype.card α < j) :
    ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}).real {j} = 0 := by
  simp [measureReal_map_card_fixedPoints_singleton, Nat.choose_eq_zero_of_lt hj]

/-- The mass at `j` of the law of the number of fixed points of a uniform permutation differs
from the Poisson mass `exp (-1) / j!` by at most `1 / (j! (card α + 1 - j)!)`. -/
theorem abs_measureReal_map_card_fixedPoints_sub_poissonMeasure_le (j : ℕ) :
    |((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}).real {j} -
        Po(1).real {j}| ≤ 1 / ((j ! : ℝ) * (Fintype.card α + 1 - j)!) := by
  rcases lt_or_ge (Fintype.card α) j with hj | hj
  · have hP : Po(1).real {j} = Real.exp (-1) / j ! := by simp [poissonMeasure_real_singleton]
    have hF : ((j ! : ℝ) * (Fintype.card α + 1 - j)!) = j ! := by
      simp [Nat.sub_eq_zero_of_le hj]
    rw [measureReal_map_card_fixedPoints_singleton_eq_zero hj, hP, hF, zero_sub, abs_neg,
      abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 (by norm_num)) (by positivity)
  · rw [measureReal_map_card_fixedPoints_singleton_eq_div_div hj, poissonMeasure_real_singleton]
    simp only [NNReal.coe_one, one_pow, mul_one]
    have hb := abs_numDerangements_div_factorial_sub_exp_le (Fintype.card α - j)
    rw [← Nat.sub_add_comm hj] at hb
    rw [← sub_div, abs_div, Nat.abs_cast, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right hb (by positivity)

/-- **The matching problem.** The number of fixed points of a uniform random permutation of a
finite type with `n` elements has a law within `2 ^ (n + 1) / (n + 1)!` of `Po(1)`. -/
theorem tvDist_fixedPoints_le :
    tvDist ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x})
        (poissonMeasure 1) ≤ 2 ^ (Fintype.card α + 1) / ((Fintype.card α + 1)! : ℝ) := by
  set n := Fintype.card α
  set μ := (uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}
  rw [tvDist_eq_tsum_abs_singleton,
    ← summable_abs_measureReal_singleton_sub.sum_add_tsum_nat_add (n + 1)]
  have h₁ : ∑ j ∈ range (n + 1), |μ.real {j} - Po(1).real {j}| ≤
      ∑ j ∈ range (n + 1), 1 / ((j ! : ℝ) * (n + 1 - j)!) :=
    sum_le_sum fun j _ => abs_measureReal_map_card_fixedPoints_sub_poissonMeasure_le j
  have h₂ : ∑' k, |μ.real {k + (n + 1)} - Po(1).real {k + (n + 1)}| =
      ∑' k, Po(1).real {k + (n + 1)} := by
    refine tsum_congr fun k => ?_
    rw [measureReal_map_card_fixedPoints_singleton_eq_zero
      (n.lt_succ_self.trans_le (Nat.le_add_left _ _)), zero_sub, abs_neg,
      abs_of_nonneg measureReal_nonneg]
  have h₃ : ∑ j ∈ range (n + 1), 1 / ((j ! : ℝ) * (n + 1 - j)!) + 1 / (n + 1)! =
      2 ^ (n + 1) / (n + 1)! := by
    simpa [sum_range_succ] using Nat.sum_range_one_div_factorial_mul_factorial (K := ℝ) (n + 1)
  have h₄ : ∑' k, Po(1).real {k + (n + 1)} ≤ 1 / (n + 1)! :=
    (tsum_measureReal_singleton_add_le _ (n + 1)).trans <| by
      simpa only [NNReal.coe_one, one_pow] using poissonMeasure_real_Ici_le 1 (n + 1)
  linarith

/-- The probability generating function of the number of fixed points, as a finite sum over the
masses. -/
private theorem pgf_card_fixedPoints_eq_sum (x : ℝ) :
    pgf (fun σ : Perm α => #{a | σ a = a}) (uniformOn Set.univ) x =
      ∑ j ∈ range (Fintype.card α + 1),
        ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{a | σ a = a}).real {j} * x ^ j := by
  have hX : AEMeasurable (fun σ : Perm α => #{a | σ a = a}) (uniformOn Set.univ) :=
    (measurable_of_finite _).aemeasurable
  rw [← pgf_map hX]
  refine (hasSum_pgf_of_integrable _ ((integrable_map_measure .of_discrete hX).2 .of_finite)).unique
    (hasSum_sum_of_ne_finset_zero fun j hj => ?_)
  rw [measureReal_map_card_fixedPoints_singleton_eq_zero
    (Nat.lt_of_succ_le (not_lt.1 (mem_range.not.1 hj))), zero_mul]

/-- **The probability generating function of the number of fixed points.** For a uniform
permutation of `n` letters with `F` fixed points, `E[x ^ F]` is the partial sum
`∑ i ≤ n, (x - 1) ^ i / i!` of the exponential series at `x - 1`, whose sum `exp (x - 1)` is the
probability generating function of `Po(1)`. -/
theorem pgf_card_fixedPoints (x : ℝ) :
    pgf (fun σ : Perm α => #{a | σ a = a}) (uniformOn Set.univ) x =
      ∑ i ∈ range (Fintype.card α + 1), (x - 1) ^ i / i ! := by
  rw [pgf_card_fixedPoints_eq_sum]
  set n := Fintype.card α
  -- expand both sides over the pairs `(j, k)` with `j + k ≤ n`
  calc _ = ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1 - j),
          x ^ j / j ! * ((-1) ^ k / k !) := by
        refine sum_congr rfl fun j hj => ?_
        have hj' : j ≤ n := mem_range_succ_iff.1 hj
        rw [measureReal_map_card_fixedPoints_singleton_eq_div_div hj',
          numDerangements_div_factorial_eq_sum, Nat.sub_add_comm hj', ← mul_sum]
        ring
    _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1),
          x ^ j / j ! * ((-1) ^ (i - j) / (i - j)!) :=
        (sum_range_diag_flip (n + 1) fun j k => x ^ j / (j ! : ℝ) * ((-1) ^ k / k !)).symm
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [sub_eq_add_neg, add_pow, sum_div]
        refine sum_congr rfl fun j hj => ?_
        rw [Nat.cast_choose ℝ (mem_range_succ_iff.1 hj)]
        field_simp

/-- For `j ≤ n`, the mass at `j` of the law of the number of fixed points of a uniform permutation
of `n` letters is at least the Poisson mass when `n - j` is even, and at most the Poisson mass when
`n - j` is odd. -/
theorem abs_measureReal_map_card_fixedPoints_sub_poissonMeasure_eq {j : ℕ}
    (hj : j ≤ Fintype.card α) :
    |((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}).real {j} -
        Po(1).real {j}| =
      (-1) ^ (Fintype.card α + j) *
        (((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}).real {j} -
          Po(1).real {j}) := by
  have hpar : Even (Fintype.card α + j) ↔ Even (Fintype.card α - j) := by
    rw [Nat.even_sub hj, Nat.even_add]
  rw [measureReal_map_card_fixedPoints_singleton_eq_div_div hj, poissonMeasure_real_singleton]
  simp only [NNReal.coe_one, one_pow, mul_one]
  rw [← sub_div, abs_div, Nat.abs_cast]
  rcases Nat.even_or_odd (Fintype.card α - j) with h | h
  · rw [(hpar.2 h).neg_one_pow, one_mul,
      abs_of_nonneg (sub_nonneg.2 (exp_neg_one_le_numDerangements_div_factorial h))]
  · rw [(Nat.not_even_iff_odd.1 (hpar.not.2 (Nat.not_even_iff_odd.2 h))).neg_one_pow,
      abs_of_nonpos (sub_nonpos.2 (numDerangements_div_factorial_le_exp_neg_one h))]
    ring

/-- **The exact distance in the matching problem.** The law of the number of fixed points of a
uniform permutation of `n` letters is at distance
`1 + (-1) ^ n ∑ i ≤ n, (-2) ^ i / i! - exp (-1) ∑ i ≤ n, (1 + (-1) ^ (n + i)) / i!` from `Po(1)`.
The terms of the last sum are `2 / i!` for `i` of the parity of `n` and `0` otherwise. -/
theorem tvDist_fixedPoints_eq :
    tvDist ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x})
        (poissonMeasure 1) =
      1 + (-1) ^ Fintype.card α * ∑ i ∈ range (Fintype.card α + 1), (-2 : ℝ) ^ i / (i !) -
        Real.exp (-1) *
          ∑ i ∈ range (Fintype.card α + 1), (1 + (-1 : ℝ) ^ (Fintype.card α + i)) / i ! := by
  have hpgf := (pgf_card_fixedPoints_eq_sum (α := α) (-1)).symm.trans (pgf_card_fixedPoints (-1))
  have hP (k : ℕ) : Po(1).real {k} = Real.exp (-1) * (1 / k !) := by
    simp [poissonMeasure_real_singleton, div_eq_mul_inv]
  set n := Fintype.card α
  set μ := (uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}
  rw [tvDist_eq_tsum_abs_singleton,
    ← summable_abs_measureReal_singleton_sub.sum_add_tsum_nat_add (n + 1)]
  have h₁ : ∑ j ∈ range (n + 1), |μ.real {j} - Po(1).real {j}| =
      (-1) ^ n * ∑ i ∈ range (n + 1), (-2 : ℝ) ^ i / (i !) -
        Real.exp (-1) * ∑ i ∈ range (n + 1), (-1 : ℝ) ^ (n + i) / i ! := by
    rw [show (-2 : ℝ) = -1 - 1 by norm_num, ← hpgf, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [abs_measureReal_map_card_fixedPoints_sub_poissonMeasure_eq (mem_range_succ_iff.1 hj), hP]
    ring
  have h₂ : ∑' k, |μ.real {k + (n + 1)} - Po(1).real {k + (n + 1)}| =
      1 - Real.exp (-1) * ∑ i ∈ range (n + 1), 1 / (i ! : ℝ) := by
    have hsum := hasSum_measureReal_singleton Po(1)
    have htail := hsum.summable.sum_add_tsum_nat_add (n + 1)
    rw [hsum.tsum_eq, probReal_univ, sum_congr rfl fun k _ => hP k, ← mul_sum] at htail
    refine (tsum_congr fun k => ?_).trans (eq_sub_of_add_eq' htail)
    rw [measureReal_map_card_fixedPoints_singleton_eq_zero
      (n.lt_succ_self.trans_le (Nat.le_add_left _ _)), zero_sub, abs_neg,
      abs_of_nonneg measureReal_nonneg]
  rw [h₁, h₂]
  simp only [add_div, sum_add_distrib]
  ring

end TauCeti.Probability
