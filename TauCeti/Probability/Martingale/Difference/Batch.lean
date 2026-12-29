/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Martingale.Difference.Series

/-!
# Squared batch sums of bounded martingale differences

Let `Y 0, Y 1, …` be martingale differences bounded by `C`. Cut the first `b a` of them into `a`
consecutive batches of length `b`. The sum of the squares of the `a` batch sums and the sum of the
squares of the `b a` differences have the same mean, by orthogonality. This file bounds the second
moment of their difference by `4 a b² C⁴`. After division by the number `b a` of terms the bound
is `4 C⁴ / a`, which tends to `0` as the number of batches grows, whatever the length of the
batches is. This is the step of the consistency of batch-means estimators that uses the
number of batches.

The difference is twice the sum of the terms `Y j * U j`, where `U j` is the sum of the differences
of the batch of `j` before `j`. As `U j` is known at time `j`, these terms are martingale
differences again, and the second moment of their sum is the sum of the
`E (Y j) ^ 2 (U j) ^ 2 ≤ C ^ 2 E (U j) ^ 2 ≤ C ^ 2 * b C ^ 2`.

## Main results

* `TauCeti.MeasureTheory.integral_sq_sum_sq_sum_sub_sum_sq_le`: the bound `4 a b² C⁴`.
-/

public section

open Finset MeasureTheory

namespace TauCeti.MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {Y : ℕ → Ω → ℝ} {C : ℝ}

/-- The sum of squared batch sums minus the sum of squares is twice the sum of the products of each
term with the earlier terms of its batch. -/
private theorem sum_range_sq_sub_sum_sq_eq (y : ℕ → ℝ) (a b : ℕ) :
    ∑ k ∈ range a, (∑ i ∈ range b, y (b * k + i)) ^ 2 - ∑ j ∈ range (b * a), y j ^ 2 =
      2 * ∑ j ∈ range (b * a), y j * ∑ l ∈ range (j % b), y (b * (j / b) + l) := by
  rw [sum_range_mul_eq_sum_sum, sum_range_mul_eq_sum_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← two_mul_sum_range_pair b fun i ↦ y (b * k + i)]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hib := mem_range.1 hi
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hib, Nat.mul_add_div (Nat.zero_lt_of_lt hib),
    Nat.div_eq_of_lt hib, add_zero, sum_mul, mul_comm (y (b * k + i))]

/-- **Squared batch sums of bounded martingale differences.** Let `Y s` be martingale differences
bounded by `C` on a probability space. The sum of the squares of the sums of `a` consecutive batches
of `b` differences differs from the sum of the squares of these `b * a` differences by a random
variable of second moment at most `4 a b² C⁴`. -/
theorem integral_sq_sum_sq_sum_sub_sum_sq_le [IsProbabilityMeasure μ]
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hC : ∀ s, ∀ᵐ ω ∂μ, |Y s ω| ≤ C)
    (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (a b : ℕ) :
    ∫ ω, (∑ k ∈ range a, (∑ i ∈ range b, Y (b * k + i) ω) ^ 2 -
        ∑ j ∈ range (b * a), Y j ω ^ 2) ^ 2 ∂μ ≤ 4 * a * b ^ 2 * C ^ 4 := by
  -- `U j` is the sum of the differences of the batch of `j` before `j`.
  set U : ℕ → Ω → ℝ := fun j ω ↦ ∑ l ∈ range (j % b), Y (b * (j / b) + l) ω
  have hsum (ω : Ω) : ∑ k ∈ range a, (∑ i ∈ range b, Y (b * k + i) ω) ^ 2 -
      ∑ j ∈ range (b * a), Y j ω ^ 2 = 2 * ∑ j ∈ range (b * a), Y j ω * U j ω :=
    sum_range_sq_sub_sum_sq_eq (fun j ↦ Y j ω) a b
  have hYL (s : ℕ) : MemLp (Y s) 2 μ :=
    .of_bound ((hY s).mono (ℱ.le _)).aestronglyMeasurable C (hC s)
  have hUm (j : ℕ) : StronglyMeasurable[ℱ j] (U j) :=
    Finset.stronglyMeasurable_fun_sum _ fun l hl ↦ (hY _).mono (ℱ.mono (by
      have := mem_range.1 hl
      have := Nat.div_add_mod j b
      omega))
  have hUL (j : ℕ) : MemLp (U j) 2 μ := memLp_finsetSum _ fun l _ ↦ hYL _
  have hYU (j : ℕ) : MemLp (fun ω ↦ Y j ω * U j ω) 2 μ :=
    (hUL j).of_le_mul (c := C) ((hYL j).aestronglyMeasurable.mul (hUL j).aestronglyMeasurable)
      ((hC j).mono fun ω hω ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  have horth := integral_sq_sum_range_of_condExp_eq_zero (μ := μ) (ℱ := ℱ)
    (Y := fun j ω ↦ Y j ω * U j ω) (fun j ↦ (hY j).mul ((hUm j).mono (ℱ.mono j.le_succ))) hYU
    (fun j ↦ (condExp_congr_ae (.of_forall fun ω ↦ mul_comm (Y j ω) (U j ω))).trans
      (condExp_smul_eq_zero_of_condExp_eq_zero (hUm j).aestronglyMeasurable
        ((hUL j).integrable_mul (hYL j)) ((hYL j).integrable one_le_two) (hc j))) (b * a)
  simp only [hsum, mul_pow, integral_const_mul]
  rw [horth]
  calc (2 : ℝ) ^ 2 * ∑ j ∈ range (b * a), ∫ ω, (Y j ω * U j ω) ^ 2 ∂μ
      ≤ 2 ^ 2 * ∑ j ∈ range (b * a), C ^ 2 * (b * C ^ 2) := by
        gcongr with j hj
        have hb : 0 < b := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (mem_range.1 hj))
        have hU : ∫ ω, U j ω ^ 2 ∂μ ≤ b * C ^ 2 :=
          (integral_sq_sum_range_add_le_of_condExp_eq_zero hY hC hc (b * (j / b)) (j % b)).trans
            (by gcongr; exact (Nat.mod_lt j hb).le)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hU (sq_nonneg C))
        rw [← integral_const_mul]
        refine integral_mono_ae (hYU j).integrable_sq ((hUL j).integrable_sq.const_mul _) ?_
        filter_upwards [hC j] with ω hω
        simp only [mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 hω).1 (abs_le.1 hω).2) (sq_nonneg _)
    _ = 4 * a * b ^ 2 * C ^ 4 := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
        ring

end TauCeti.MeasureTheory
