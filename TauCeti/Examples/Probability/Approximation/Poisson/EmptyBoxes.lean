/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Approximation.Poisson.EmptyBoxes
import TauCeti.Analysis.SpecialFunctions.Exp.DecimalBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Pi

/-!
# Checks for the Poisson approximation of the number of empty boxes

The bound of `TauCeti.Probability.tvDist_emptyBoxes_le` on the distance between the law of the
number `W` of empty boxes, when `k` balls fall independently and uniformly into `n ≥ 1` boxes, and
the Poisson law with the same mean `λ = n (1 - 1/n) ^ k`, is compared with the distance itself in
three cases, and the hypothesis `n ≥ 1` is shown to be needed.

* Without balls every box is empty, so `W = n`, and the distance from `Po(n)` is
  `2 (1 - e^(-n) n^n / n!)`. For one box this is `2 (1 - e^(-1))`, which is the bound, since
  `λ = 1` and `λ² - n (n - 1) (1 - 2/n)^k = 1`.
* Two balls in two boxes leave one box empty when they fall together, with probability `1/2`, and
  none otherwise. So `W` is a Bernoulli variable with mean `λ = 1/2`, at distance `1 - e^(-1/2)`
  from `Po(1/2)`. This is the bound again, since `λ² - n (n - 1) (1 - 2/n)^k = 1/4`.
* Three balls in three boxes leave no box empty with probability `2/9`, one with probability
  `2/3` and two with probability `1/9`. Here `λ = 8/9` and `λ² - n (n - 1) (1 - 2/n)^k = 46/81`.
  The distance is `4/3 - (16/9) e^(-8/9) = 0.6025` and the bound is
  `(23/18) (1 - e^(-8/9)) = 0.7525`.
* Without boxes the uniform law on the positions of `k ≥ 1` balls is the zero measure, whose image
  is at distance `1` from `Po(0)`, while the right side of the bound is `0`.

## Main statements

In the namespace `TauCeti.Examples.PoissonEmptyBoxes`:

* `tvDist_emptyBoxes_of_isEmpty`: the distance without balls.
* `tvDist_emptyBoxes_of_isEmpty_boxes`: the distance for at least one ball without boxes.
* `map_card_emptyBoxes_fin_two_fin_two` and `tvDist_emptyBoxes_fin_two_fin_two`: the law of `W`
  and its distance from `Po(1/2)` for two balls in two boxes.
* `measureReal_map_card_emptyBoxes_fin_three_fin_three_singleton`,
  `tvDist_emptyBoxes_fin_three_fin_three` and `abs_tvDist_emptyBoxes_fin_three_fin_three_sub_lt`:
  the law of `W`, its distance from `Po(8/9)` and the decimal value of that distance for three
  balls in three boxes.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293;
  arXiv:1109.1880, version 1. Example 4.15, pp. 53-54 of the arXiv version.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.PoissonEmptyBoxes

/-! ### No balls -/

/-- **No balls.** Without balls all `n` boxes are empty, and the law of the number of empty boxes
is at distance `2 (1 - e^(-n) n^n / n!)` from `Po(n)`, the Poisson law with the same mean
`n (1 - 1/n) ^ 0 = n`. -/
theorem tvDist_emptyBoxes_of_isEmpty {α β : Type*} [Fintype α] [IsEmpty α] [Fintype β]
    [DecidableEq β] [MeasurableSpace β] :
    tvDist ((uniformOn (Set.univ : Set (α → β))).map fun b ↦ #{c | ∀ a, b a ≠ c})
      (poissonMeasure (Fintype.card β)) =
      2 * (1 - Real.exp (-(Fintype.card β : ℝ)) * (Fintype.card β : ℝ) ^ Fintype.card β /
        (Fintype.card β).factorial) := by
  have hW : (fun b : α → β ↦ #{c | ∀ a, b a ≠ c}) = fun _ ↦ Fintype.card β :=
    funext fun b ↦ by simp
  rw [hW, Measure.map_const, measure_univ, one_smul, tvDist_dirac_left,
    poissonMeasure_real_singleton]
  simp

/-- With no ball and one box, the bound of `TauCeti.Probability.tvDist_emptyBoxes_le` is an
equality: both sides are `2 (1 - e^(-1))`. -/
example :
    tvDist ((uniformOn (Set.univ : Set (Fin 0 → Fin 1))).map fun b ↦ #{c | ∀ a, b a ≠ c})
      (poissonMeasure ((Fintype.card (Fin 1) : ℝ≥0) *
        (1 - 1 / (Fintype.card (Fin 1) : ℝ≥0)) ^ Fintype.card (Fin 0))) =
      2 * ((1 - Real.exp (-(((Fintype.card (Fin 1) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 1) : ℝ≥0)) ^ Fintype.card (Fin 0) : ℝ≥0) : ℝ))) /
        (((Fintype.card (Fin 1) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 1) : ℝ≥0)) ^ Fintype.card (Fin 0) : ℝ≥0) : ℝ)) *
        ((((Fintype.card (Fin 1) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 1) : ℝ≥0)) ^ Fintype.card (Fin 0) : ℝ≥0) : ℝ) ^ 2 -
          (Fintype.card (Fin 1) : ℝ) * ((Fintype.card (Fin 1) : ℝ) - 1) *
            (1 - 2 / (Fintype.card (Fin 1) : ℝ)) ^ Fintype.card (Fin 0)) := by
  have h := tvDist_emptyBoxes_of_isEmpty (α := Fin 0) (β := Fin 1)
  simp only [Fintype.card_fin, Nat.cast_one, pow_zero, mul_one, Nat.factorial_one] at h ⊢
  refine h.trans ?_
  norm_num

/-! ### Two balls in two boxes -/

/-- Two balls in two boxes leave one box empty when they fall into the same box, and none
otherwise. -/
private theorem card_emptyBoxes_fin_two_fin_two_eq_indicator (b : Fin 2 → Fin 2) :
    #{c | ∀ a, b a ≠ c} = {b : Fin 2 → Fin 2 | b 0 = b 1}.indicator 1 b := by
  have hdec : ∀ b : Fin 2 → Fin 2, #{c | ∀ a, b a ≠ c} = if b 0 = b 1 then 1 else 0 := by
    decide
  rw [hdec b]
  by_cases h : b 0 = b 1 <;> simp [h]

/-- For two balls in two boxes, the number of empty boxes is a Bernoulli variable with mean
`1/2`. -/
theorem map_card_emptyBoxes_fin_two_fin_two :
    (uniformOn (Set.univ : Set (Fin 2 → Fin 2))).map (fun b ↦ #{c | ∀ a, b a ≠ c}) =
      bernoulliMeasure (1 : ℕ) 0 unitInterval.half := by
  simp_rw [card_emptyBoxes_fin_two_fin_two_eq_indicator]
  exact (hasLaw_indicator_one_setOf_apply_eq_apply (by decide)
    (unitInterval.coe_half.trans (by norm_num))).map_eq

/-- For two balls in two boxes, the law of the number of empty boxes is at distance `1 - e^(-1/2)`
from `Po(1/2)`, the Poisson law with the same mean. -/
theorem tvDist_emptyBoxes_fin_two_fin_two :
    tvDist ((uniformOn (Set.univ : Set (Fin 2 → Fin 2))).map fun b ↦ #{c | ∀ a, b a ≠ c})
      (poissonMeasure (1 / 2)) = 1 - Real.exp (-(1 / 2)) := by
  have hr : (1 / 2 : ℝ≥0) = unitInterval.toNNReal unitInterval.half :=
    NNReal.eq (by simp [unitInterval.coe_half])
  rw [map_card_emptyBoxes_fin_two_fin_two, hr, tvDist_bernoulliMeasure_poissonMeasure,
    unitInterval.coe_half]
  ring

/-- For two balls in two boxes, the bound of `TauCeti.Probability.tvDist_emptyBoxes_le` is an
equality: with `λ = 1/2`, both sides are `1 - e^(-1/2)`. -/
example :
    tvDist ((uniformOn (Set.univ : Set (Fin 2 → Fin 2))).map fun b ↦ #{c | ∀ a, b a ≠ c})
      (poissonMeasure ((Fintype.card (Fin 2) : ℝ≥0) *
        (1 - 1 / (Fintype.card (Fin 2) : ℝ≥0)) ^ Fintype.card (Fin 2))) =
      2 * ((1 - Real.exp (-(((Fintype.card (Fin 2) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 2) : ℝ≥0)) ^ Fintype.card (Fin 2) : ℝ≥0) : ℝ))) /
        (((Fintype.card (Fin 2) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 2) : ℝ≥0)) ^ Fintype.card (Fin 2) : ℝ≥0) : ℝ)) *
        ((((Fintype.card (Fin 2) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 2) : ℝ≥0)) ^ Fintype.card (Fin 2) : ℝ≥0) : ℝ) ^ 2 -
          (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) *
            (1 - 2 / (Fintype.card (Fin 2) : ℝ)) ^ Fintype.card (Fin 2)) := by
  have hlam : (Fintype.card (Fin 2) : ℝ≥0) *
      (1 - 1 / (Fintype.card (Fin 2) : ℝ≥0)) ^ Fintype.card (Fin 2) = 1 / 2 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, ← NNReal.coe_inj]
    push_cast [NNReal.coe_sub (show (1 / 2 : ℝ≥0) ≤ 1 by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  rw [hlam, tvDist_emptyBoxes_fin_two_fin_two, Fintype.card_fin]
  norm_num
  ring

/-! ### Three balls in three boxes -/

/-- For three balls in three boxes, the number of empty boxes is `0` with probability `2/9`, `1`
with probability `2/3` and `2` with probability `1/9`. -/
theorem measureReal_map_card_emptyBoxes_fin_three_fin_three_singleton (k : ℕ) :
    ((uniformOn (Set.univ : Set (Fin 3 → Fin 3))).map fun b ↦ #{c | ∀ a, b a ≠ c}).real {k} =
      (if k = 0 then 2 / 9 else 0) + (if k = 1 then 2 / 3 else 0) +
        (if k = 2 then 1 / 9 else 0) := by
  rw [← coe_univ, measureReal_map_uniformOn_finset_apply _ _ (measurableSet_singleton k)]
  simp only [Set.mem_singleton_iff, card_univ]
  have hcard : Fintype.card (Fin 3 → Fin 3) = 27 := by simp
  rw [hcard]
  match k with
  | 0 =>
    have hc : #{b : Fin 3 → Fin 3 | #{c | ∀ a, b a ≠ c} = 0} = 6 := by decide
    rw [hc]
    norm_num
  | 1 =>
    have hc : #{b : Fin 3 → Fin 3 | #{c | ∀ a, b a ≠ c} = 1} = 18 := by decide
    rw [hc]
    norm_num
  | 2 =>
    have hc : #{b : Fin 3 → Fin 3 | #{c | ∀ a, b a ≠ c} = 2} = 3 := by decide
    rw [hc]
    norm_num
  | k + 3 =>
    have hc : #{b : Fin 3 → Fin 3 | #{c | ∀ a, b a ≠ c} = k + 3} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro b - hb
      have h0 : b 0 ∉ ({c | ∀ a, b a ≠ c} : Finset (Fin 3)) := by simp
      have hlt := card_lt_univ_of_notMem h0
      rw [Fintype.card_fin] at hlt
      omega
    rw [hc]
    simp

/-- For three balls in three boxes the mean number of empty boxes is `λ = 8/9`, and the law of that
number is at distance `4/3 - (16/9) e^(-8/9)` from `Po(8/9)`. -/
theorem tvDist_emptyBoxes_fin_three_fin_three :
    tvDist ((uniformOn (Set.univ : Set (Fin 3 → Fin 3))).map fun b ↦ #{c | ∀ a, b a ≠ c})
      (poissonMeasure (8 / 9)) = 4 / 3 - 16 / 9 * Real.exp (-(8 / 9)) := by
  have hP (k : ℕ) : (poissonMeasure (8 / 9)).real {k} =
      Real.exp (-(8 / 9)) * (8 / 9) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  have hM := measureReal_map_card_emptyBoxes_fin_three_fin_three_singleton
  obtain ⟨hlo, hhi⟩ := abs_lt.1 Real.abs_exp_neg_eight_div_nine_sub_lt
  -- the count has the larger mass exactly at `1`
  rw [tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le (by simp) (s := {1}) ?_ ?_]
  · rw [hM, hP]
    norm_num
    ring
  · rintro x rfl
    rw [hM, hP]
    norm_num at hhi ⊢
    linarith
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hM, hP]
    match x, hx with
    | 0, _ =>
      norm_num at hlo ⊢
      linarith
    | 2, _ =>
      norm_num [Nat.factorial] at hlo ⊢
      linarith
    | x + 3, _ =>
      simp only [show x + 3 ≠ 0 by omega, show x + 3 ≠ 1 by omega, show x + 3 ≠ 2 by omega,
        ite_false, add_zero]
      positivity

/-- For three balls in three boxes the distance `4/3 - (16/9) e^(-8/9)` is `0.6025` to within
`10⁻⁴`. -/
theorem abs_tvDist_emptyBoxes_fin_three_fin_three_sub_lt :
    |tvDist ((uniformOn (Set.univ : Set (Fin 3 → Fin 3))).map fun b ↦ #{c | ∀ a, b a ≠ c})
      (poissonMeasure (8 / 9)) - 0.6025| < 1e-4 := by
  rw [tvDist_emptyBoxes_fin_three_fin_three]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 Real.abs_exp_neg_eight_div_nine_sub_lt
  rw [abs_lt]
  constructor <;> linarith

/-- For three balls in three boxes the bound of `TauCeti.Probability.tvDist_emptyBoxes_le`, with
`λ = 8/9` and `λ² - n (n - 1) (1 - 2/n)^k = 46/81`, is `(23/18) (1 - e^(-8/9))`, which is `0.7525`
to within `10⁻⁴`. -/
example :
    |2 * ((1 - Real.exp (-(((Fintype.card (Fin 3) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 3) : ℝ≥0)) ^ Fintype.card (Fin 3) : ℝ≥0) : ℝ))) /
        (((Fintype.card (Fin 3) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 3) : ℝ≥0)) ^ Fintype.card (Fin 3) : ℝ≥0) : ℝ)) *
        ((((Fintype.card (Fin 3) : ℝ≥0) *
          (1 - 1 / (Fintype.card (Fin 3) : ℝ≥0)) ^ Fintype.card (Fin 3) : ℝ≥0) : ℝ) ^ 2 -
          (Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1) *
            (1 - 2 / (Fintype.card (Fin 3) : ℝ)) ^ Fintype.card (Fin 3)) - 0.7525| < 1e-4 := by
  have hlam : (((Fintype.card (Fin 3) : ℝ≥0) *
      (1 - 1 / (Fintype.card (Fin 3) : ℝ≥0)) ^ Fintype.card (Fin 3) : ℝ≥0) : ℝ) = 8 / 9 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    push_cast [NNReal.coe_sub (show (1 / 3 : ℝ≥0) ≤ 1 by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  obtain ⟨hlo, hhi⟩ := abs_lt.1 Real.abs_exp_neg_eight_div_nine_sub_lt
  rw [hlam, Fintype.card_fin, abs_lt]
  norm_num
  constructor <;> linarith

/-! ### No boxes -/

/-- **At least one box is needed.** Without boxes, the uniform law on the positions of a nonempty
set of balls is the zero measure, and its image is at distance `1` from `Po(0)`. -/
theorem tvDist_emptyBoxes_of_isEmpty_boxes {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [IsEmpty β] [DecidableEq β] [MeasurableSpace β] :
    tvDist ((uniformOn (Set.univ : Set (α → β))).map fun b ↦ #{c | ∀ a, b a ≠ c})
      (poissonMeasure ((Fintype.card β : ℝ≥0) *
        (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α)) = 1 := by
  rw [Set.univ_eq_empty_iff.2 inferInstance, uniformOn_empty_meas, Measure.map_zero,
    tvDist_zero_left, probReal_univ]

/-- Without boxes, the right side of `TauCeti.Probability.tvDist_emptyBoxes_le` is `0`. -/
example {α β : Type*} [Fintype α] [Fintype β] [IsEmpty β] :
    2 * ((1 - Real.exp (-(((Fintype.card β : ℝ≥0) *
          (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α : ℝ≥0) : ℝ))) /
        (((Fintype.card β : ℝ≥0) *
          (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α : ℝ≥0) : ℝ)) *
        ((((Fintype.card β : ℝ≥0) *
          (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α : ℝ≥0) : ℝ) ^ 2 -
          (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1) *
            (1 - 2 / (Fintype.card β : ℝ)) ^ Fintype.card α) = 0 := by
  simp

end TauCeti.Examples.PoissonEmptyBoxes
