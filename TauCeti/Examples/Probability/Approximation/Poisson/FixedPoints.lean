/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.FixedPoints
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.Derangements.FixedPoints
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Checks for the Poisson approximation of the number of fixed points

The bound `2 ^ (n + 1) / (n + 1)!` of `TauCeti.Probability.tvDist_fixedPoints_le` on the distance
between the law of the number of fixed points of a uniform permutation of `n` letters and `Po(1)`
is compared with the distance itself for two and for four letters.

* The permutations of four letters with `0, 1, 2, 3, 4` fixed points number `9, 8, 6, 0, 1`, out of
  `24`. So the number of fixed points of a uniform permutation of four letters takes these values
  with probabilities `3/8, 1/3, 1/4, 0, 1/24`. It is more likely than under `Po(1)` to be `0`, `2`
  or `4`, and its distance from `Po(1)` is `4/3 - (37/12) e^(-1) = 0.1990`, while the bound is
  `2⁵ / 5! = 4/15 = 0.2667`.
* A permutation of two letters has no fixed point or two, with probability `1/2` each. The
  distance from `Po(1)` is `2 - 3 e^(-1) = 0.8964`, while the bound is `2³ / 3! = 4/3`.

## Main statements

* `TauCeti.Examples.PoissonFixedPoints.card_filter_card_fixedPoints_of_card_eq_four`: the number of
  permutations of four letters with a given number of fixed points.
* `TauCeti.Examples.PoissonFixedPoints.measureReal_map_card_fixedPoints_singleton_of_card_eq_four`:
  the law of the number of fixed points of a uniform permutation of four letters.
* `TauCeti.Examples.PoissonFixedPoints.tvDist_fixedPoints_of_card_eq_four` and
  `TauCeti.Examples.PoissonFixedPoints.abs_tvDist_fixedPoints_of_card_eq_four_sub_lt`: its distance
  from `Po(1)`, in closed form and in decimals.
* `TauCeti.Examples.PoissonFixedPoints.tvDist_fixedPoints_of_card_eq_two`: the distance for two
  letters.
-/

public section

open Equiv Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.PoissonFixedPoints

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The permutations of four letters with `0, 1, 2, 3, 4` fixed points number `9, 8, 6, 0, 1`. -/
theorem card_filter_card_fixedPoints_of_card_eq_four (hα : Fintype.card α = 4) (j : Fin 5) :
    #{σ : Perm α | #{x | σ x = x} = (j : ℕ)} = ![9, 8, 6, 0, 1] j := by
  rw [card_filter_card_fixedPoints_eq, hα]
  fin_cases j <;> decide

variable [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)]

/-- The number of fixed points of a uniform permutation of four letters takes the values `0`, `1`,
`2` and `4` with probabilities `3/8`, `1/3`, `1/4` and `1/24`. -/
theorem measureReal_map_card_fixedPoints_singleton_of_card_eq_four (hα : Fintype.card α = 4)
    (j : ℕ) :
    ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}).real {j} =
      (if j = 0 then 3 / 8 else 0) + (if j = 1 then 1 / 3 else 0) +
        (if j = 2 then 1 / 4 else 0) + (if j = 4 then 1 / 24 else 0) := by
  rw [measureReal_map_card_fixedPoints_singleton, hα]
  match j with
  | 0 | 1 | 2 | 3 | 4 => norm_num [Nat.choose, numDerangements, Nat.factorial]
  | j + 5 => simp [Nat.choose_eq_zero_of_lt (show 4 < j + 5 by omega)]

/-- The number of fixed points of a uniform permutation of four letters has a law at distance
`4/3 - (37/12) e^(-1)` from `Po(1)`. -/
theorem tvDist_fixedPoints_of_card_eq_four (hα : Fintype.card α = 4) :
    tvDist ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x})
      (poissonMeasure 1) = 4 / 3 - 37 / 12 * Real.exp (-1) := by
  have hP (k : ℕ) : (poissonMeasure 1).real {k} = Real.exp (-1) / k.factorial := by
    simp [poissonMeasure_real_singleton]
  have hU : IsProbabilityMeasure (uniformOn (Set.univ : Set (Perm α))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  have hM := measureReal_map_card_fixedPoints_singleton_of_card_eq_four (α := α) hα
  -- the count has the larger mass exactly at `0`, `2` and `4`
  have hset : ({0, 2, 4} : Set ℕ) = (({0, 2, 4} : Finset ℕ) : Set ℕ) := by simp
  rw [tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le (by simp) (s := {0, 2, 4}) ?_ ?_,
    hset, ← sum_measureReal_singleton, ← sum_measureReal_singleton]
  · simp only [hM, hP]
    norm_num [Nat.factorial]
    ring
  · rintro x (rfl | rfl | rfl) <;> rw [hM, hP] <;>
    norm_num [Nat.factorial] at hlo hhi ⊢ <;> linarith
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [hM, hP]
    rcases eq_or_ne x 1 with rfl | h1
    · norm_num at hlo ⊢
      linarith
    · simp only [hx.1, hx.2.1, hx.2.2, h1, ite_false, add_zero]
      positivity

/-- For four letters, the distance `4/3 - (37/12) e^(-1)` is `0.1990` to within `10⁻⁴`, while the
bound of `TauCeti.Probability.tvDist_fixedPoints_le` is `2⁵ / 5! = 4/15`. -/
theorem abs_tvDist_fixedPoints_of_card_eq_four_sub_lt (hα : Fintype.card α = 4) :
    |tvDist ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x})
      (poissonMeasure 1) - 0.1990| < 1e-4 := by
  rw [tvDist_fixedPoints_of_card_eq_four hα, abs_lt]
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  constructor <;> linarith

/-- A uniform permutation of two letters has no fixed point or two, with probability `1/2` each,
and the law of its number of fixed points is at distance `2 - 3 e^(-1)`, about `0.8964`, from
`Po(1)`, while the bound of `TauCeti.Probability.tvDist_fixedPoints_le` is `2³ / 3! = 4/3`. -/
theorem tvDist_fixedPoints_of_card_eq_two (hα : Fintype.card α = 2) :
    tvDist ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x})
      (poissonMeasure 1) = 2 - 3 * Real.exp (-1) := by
  have hP (k : ℕ) : (poissonMeasure 1).real {k} = Real.exp (-1) / k.factorial := by
    simp [poissonMeasure_real_singleton]
  have hU : IsProbabilityMeasure (uniformOn (Set.univ : Set (Perm α))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hhi := Real.exp_neg_one_lt_d9
  have hM (j : ℕ) : ((uniformOn (Set.univ : Set (Perm α))).map fun σ => #{x | σ x = x}).real {j} =
      (if j = 0 then 1 / 2 else 0) + (if j = 2 then 1 / 2 else 0) := by
    rw [measureReal_map_card_fixedPoints_singleton, hα]
    match j with
    | 0 | 1 | 2 => norm_num [Nat.choose, numDerangements, Nat.factorial]
    | j + 3 => simp [Nat.choose_eq_zero_of_lt (show 2 < j + 3 by omega)]
  -- the count has the larger mass exactly at `0` and `2`
  have hset : ({0, 2} : Set ℕ) = (({0, 2} : Finset ℕ) : Set ℕ) := by simp
  rw [tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le (by simp) (s := {0, 2}) ?_ ?_,
    hset, ← sum_measureReal_singleton, ← sum_measureReal_singleton]
  · simp only [hM, hP]
    norm_num [Nat.factorial]
    ring
  · rintro x (rfl | rfl) <;> rw [hM, hP] <;>
    norm_num [Nat.factorial] at hhi ⊢ <;> linarith
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [hM, hP]
    simp only [hx.1, hx.2, ite_false, add_zero]
    positivity

end TauCeti.Examples.PoissonFixedPoints
