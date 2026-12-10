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
import TauCeti.Combinatorics.Derangements.Exponential
import TauCeti.Combinatorics.Derangements.FixedPoints
import TauCeti.Data.Nat.Choose.Sum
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

## Main statements

* `measureReal_map_card_fixedPoints_singleton`: the law of the number of fixed points.
* `tvDist_fixedPoints_le`: the law of the number of fixed points is within
  `2 ^ (n + 1) / (n + 1)!` of `Po(1)`.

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
  have hpre : (fun σ : Perm α => #{x | σ x = x}) ⁻¹' {j} =
      ↑({σ : Perm α | #{x | σ x = x} = j} : Finset (Perm α)) := by
    ext σ
    simp
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton j), hpre,
    uniformOn_univ_real_finset, card_filter_card_fixedPoints_eq, Fintype.card_perm]
  norm_cast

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
  · rw [measureReal_map_card_fixedPoints_singleton_eq_zero hj, Nat.sub_eq_zero_of_le hj,
      Nat.factorial_zero, Nat.cast_one, mul_one, zero_sub, abs_neg, poissonMeasure_real_singleton]
    simp only [NNReal.coe_one, one_pow, mul_one]
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 (by norm_num)) (by positivity)
  · rw [measureReal_map_card_fixedPoints_singleton, poissonMeasure_real_singleton]
    simp only [NNReal.coe_one, one_pow, mul_one]
    set n := Fintype.card α
    have hc : (n.choose j : ℝ) = n ! / (j ! * (n - j)!) := Nat.cast_choose ℝ hj
    have key : (n.choose j : ℝ) * numDerangements (n - j) / (n ! : ℝ) -
        Real.exp (-1) / (j ! : ℝ) =
        ((numDerangements (n - j) : ℝ) / ((n - j)! : ℝ) - Real.exp (-1)) / (j ! : ℝ) := by
      rw [hc]
      field_simp
    have hb := abs_numDerangements_div_factorial_sub_exp_le (n - j)
    rw [show n - j + 1 = n + 1 - j by omega] at hb
    rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < j !), mul_comm, ← div_div]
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
  have h₃ := Nat.sum_range_one_div_factorial_mul_factorial (K := ℝ) (n + 1)
  rw [sum_range_succ, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at h₃
  have h₄ : ∑' k, Po(1).real {k + (n + 1)} ≤ 1 / (n + 1)! := by
    refine Real.tsum_le_of_sum_range_le (fun _ => measureReal_nonneg) fun m => ?_
    calc ∑ k ∈ range m, Po(1).real {k + (n + 1)}
        = Po(1).real ↑((range m).map (addRightEmbedding (n + 1))) := by
          rw [← sum_measureReal_singleton, sum_map]
          simp only [addRightEmbedding_apply]
      _ ≤ Po(1).real (Set.Ici (n + 1)) := by
          refine measureReal_mono fun x hx => ?_
          obtain ⟨k, -, rfl⟩ := mem_map.1 (mem_coe.1 hx)
          simp
      _ ≤ 1 / (n + 1)! := by
          simpa only [NNReal.coe_one, one_pow] using poissonMeasure_real_Ici_le 1 (n + 1)
  linarith

end TauCeti.Probability
