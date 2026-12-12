/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The second moment of Gaussian attention weights

Fix finitely many points `y j` of a real normed space and one of them, `y i`. The weights
`P j = exp (-‖y j - y i‖ ^ 2) / ∑ k, exp (-‖y k - y i‖ ^ 2)` are the softmax of the negated
squared distances to `y i`; they are the attention weights of L2 self-attention. This file bounds
their second moment about `y i`:

  `∑ j, P j * ‖y j - y i‖ ^ 2 ≤ c` whenever `card ι - 1 ≤ c * exp (c + 1)`,

and shows that the bound is sharp: when `c * exp (c + 1) = card ι - 1` and the space is
nontrivial, `c` is the largest value of the left side over all choices of the points. So the best
bound is `φ⁻¹ (card ι - 1)` with `φ c = c * exp (c + 1)`, and it is at most `log (card ι)`.
It is the estimate behind the sup-norm Lipschitz bound for L2 self-attention with tied query and
key weights, whose constant grows like `log (card ι)`.

The inequality is a statement about real vectors: for `z : ι → ℝ` with `z i = 0`, the average of
`z` under the weights `exp (-z j) / ∑ k, exp (-z k)` is at most `c`. It follows from the bound
`(t - c) * exp (-t) ≤ exp (-(c + 1))`, a shifted form of `Real.mul_exp_neg_le_exp_neg_one`.

## Main results

* `TauCeti.sum_mul_exp_neg_le_mul_sum_exp_neg`: the unnormalized inequality
  `∑ j, z j * exp (-z j) ≤ c * ∑ j, exp (-z j)` for `z i = 0`.
* `TauCeti.sum_exp_neg_div_mul_le`: the average of `z` under the weights `exp (-z j) / ∑ k, …`.
* `TauCeti.sum_exp_neg_norm_sub_sq_div_mul_le`: the second-moment bound for points.
* `TauCeti.isGreatest_range_sum_exp_neg_norm_sub_sq_div_mul`: its sharpness.
* `TauCeti.sum_exp_neg_norm_sub_sq_div_mul_le_log_card`: the bound `log (card ι)`.
* `TauCeti.nonneg_of_card_sub_one_le_mul_exp`: for nonempty `ι` the hypothesis
  `card ι - 1 ≤ c * exp (c + 1)` forces `0 ≤ c`.

## References

* H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*, ICML 2021,
  arXiv:2006.04710, Lemma F.2. The proof here is different: it bounds each term of the sum by
  the maximum of `t ↦ (t - c) * exp (-t)`.
-/

public section

open Real Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- For a nonempty index type, the hypothesis `card ι - 1 ≤ c * exp (c + 1)` of the second-moment
bounds forces `0 ≤ c`. -/
theorem nonneg_of_card_sub_one_le_mul_exp [Nonempty ι] {c : ℝ}
    (hc : (Fintype.card ι : ℝ) - 1 ≤ c * exp (c + 1)) : 0 ≤ c := by
  have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact (mul_nonneg_iff_of_pos_right (exp_pos _)).1 (by linarith)

/-- For a real vector `z` vanishing at some index `i`, the sum `∑ j, z j * exp (-z j)` is at most
`c` times the partition function `∑ j, exp (-z j)` whenever `card ι - 1 ≤ c * exp (c + 1)`. -/
theorem sum_mul_exp_neg_le_mul_sum_exp_neg {z : ι → ℝ} {i : ι} (hi : z i = 0) {c : ℝ}
    (hc : (Fintype.card ι : ℝ) - 1 ≤ c * exp (c + 1)) :
    ∑ j, z j * exp (-z j) ≤ c * ∑ j, exp (-z j) := by
  classical
  have : Nonempty ι := ⟨i⟩
  -- Each term `(z j - c) * exp (-z j)` is at most `exp (-(c + 1))`.
  have hterm (t : ℝ) : (t - c) * exp (-t) ≤ exp (-(c + 1)) := by
    calc (t - c) * exp (-t) = (t - c) * exp (-(t - c)) * exp (-c) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ exp (-1) * exp (-c) := by gcongr; exact mul_exp_neg_le_exp_neg_one _
      _ = exp (-(c + 1)) := by rw [← exp_add]; congr 1; ring
  -- The `card ι - 1` terms other than `i` therefore contribute at most `c`.
  have hrest : ∑ j ∈ univ.erase i, (z j - c) * exp (-z j) ≤ c := by
    calc ∑ j ∈ univ.erase i, (z j - c) * exp (-z j)
        ≤ ∑ _j ∈ univ.erase i, exp (-(c + 1)) := sum_le_sum fun j _ ↦ hterm (z j)
      _ = ((Fintype.card ι : ℝ) - 1) * exp (-(c + 1)) := by
        rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
          Nat.cast_pred Fintype.card_pos]
      _ ≤ c * exp (c + 1) * exp (-(c + 1)) := by gcongr
      _ = c := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hsplit := add_sum_erase univ (fun j ↦ (z j - c) * exp (-z j)) (mem_univ i)
  simp only [hi, zero_sub, neg_zero, exp_zero, mul_one] at hsplit
  have hdiff : ∑ j, z j * exp (-z j) - c * ∑ j, exp (-z j) = ∑ j, (z j - c) * exp (-z j) := by
    simp only [mul_sum, ← sum_sub_distrib, sub_mul]
  linarith

/-- For a real vector `z` vanishing at some index `i`, the average of `z` under the weights
`exp (-z j) / ∑ k, exp (-z k)` is at most `c` whenever `card ι - 1 ≤ c * exp (c + 1)`. -/
theorem sum_exp_neg_div_mul_le {z : ι → ℝ} {i : ι} (hi : z i = 0) {c : ℝ}
    (hc : (Fintype.card ι : ℝ) - 1 ≤ c * exp (c + 1)) :
    ∑ j, exp (-z j) / (∑ k, exp (-z k)) * z j ≤ c := by
  have hpos : 0 < ∑ k, exp (-z k) :=
    sum_pos (fun k _ ↦ exp_pos _) ⟨i, mem_univ i⟩
  simp_rw [div_mul_eq_mul_div, ← sum_div, div_le_iff₀ hpos, mul_comm (exp _)]
  exact sum_mul_exp_neg_le_mul_sum_exp_neg hi hc

variable {E : Type*}

/-- For points `y j` of a seminormed group and an index `i`, the second moment about `y i` of the
weights `exp (-‖y j - y i‖ ^ 2) / ∑ k, exp (-‖y k - y i‖ ^ 2)` is at most `c` whenever
`card ι - 1 ≤ c * exp (c + 1)`. -/
theorem sum_exp_neg_norm_sub_sq_div_mul_le [SeminormedAddGroup E] (y : ι → E) (i : ι) {c : ℝ}
    (hc : (Fintype.card ι : ℝ) - 1 ≤ c * exp (c + 1)) :
    ∑ j, exp (-‖y j - y i‖ ^ 2) / (∑ k, exp (-‖y k - y i‖ ^ 2)) * ‖y j - y i‖ ^ 2 ≤ c :=
  sum_exp_neg_div_mul_le (z := fun j ↦ ‖y j - y i‖ ^ 2) (i := i) (by simp) hc

/-- The second-moment bound `sum_exp_neg_norm_sub_sq_div_mul_le` is sharp: if
`c * exp (c + 1) = card ι - 1` and the real normed space `E` is nontrivial, then `c` is the largest
value of `∑ j, exp (-‖y j - y i‖ ^ 2) / ∑ k, exp (-‖y k - y i‖ ^ 2) * ‖y j - y i‖ ^ 2` over all
families of points `y`. It is attained by placing `y i` at `0` and every other point at distance
`√(c + 1)` from it. -/
theorem isGreatest_range_sum_exp_neg_norm_sub_sq_div_mul [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [NontrivialTopology E] (i : ι) {c : ℝ}
    (hc : c * exp (c + 1) = Fintype.card ι - 1) :
    IsGreatest (Set.range fun y : ι → E ↦
      ∑ j, exp (-‖y j - y i‖ ^ 2) / (∑ k, exp (-‖y k - y i‖ ^ 2)) * ‖y j - y i‖ ^ 2) c := by
  classical
  have : Nonempty ι := ⟨i⟩
  refine ⟨?_, ?_⟩
  swap
  · rintro _ ⟨y, rfl⟩
    exact sum_exp_neg_norm_sub_sq_div_mul_le y i hc.ge
  have hc0 : 0 ≤ c := nonneg_of_card_sub_one_le_mul_exp hc.ge
  -- `(card ι - 1) * exp (-(c + 1)) = c`, the identity that makes the extremal configuration work.
  have hw : ((Fintype.card ι : ℝ) - 1) * exp (-(c + 1)) = c := by
    rw [← hc, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  -- Put `y i` at `0` and every other point at distance `√(c + 1)` from it.
  obtain ⟨v, hv⟩ := exists_norm_eq E (sqrt_nonneg (c + 1))
  obtain ⟨y, hy⟩ : ∃ y : ι → E, ∀ j, ‖y j - y i‖ ^ 2 = if j = i then 0 else c + 1 := by
    refine ⟨fun j ↦ if j = i then 0 else v, fun j ↦ ?_⟩
    by_cases hj : j = i <;> simp [hj, hv, sq_sqrt (by linarith : (0 : ℝ) ≤ c + 1)]
  refine ⟨y, ?_⟩
  -- Split off the index `i`; the other `card ι - 1` terms are all equal.
  have hsum (a b : ℝ) : ∑ k, (if k = i then a else b) = a + (Fintype.card ι - 1) * b := by
    rw [← add_sum_erase _ _ (mem_univ i),
      sum_congr rfl fun k hk ↦ ite_eq_right (ne_of_mem_erase hk), sum_const, nsmul_eq_mul,
      card_erase_of_mem (mem_univ i), card_univ, Nat.cast_pred Fintype.card_pos, ite_eq_left rfl]
  have hS : ∑ k, exp (-‖y k - y i‖ ^ 2) = c + 1 := by
    simp_rw [hy, apply_ite (fun t : ℝ ↦ exp (-t)), hsum, neg_zero, exp_zero, hw, add_comm]
  simp_rw [hS, hy, apply_ite (fun t : ℝ ↦ exp (-t) / (c + 1) * t), hsum, mul_zero,
    zero_add, ← mul_assoc, mul_div_assoc', hw]
  field_simp

/-- The second moment about `y i` of the weights
`exp (-‖y j - y i‖ ^ 2) / ∑ k, exp (-‖y k - y i‖ ^ 2)` is at most `log (card ι)`. -/
theorem sum_exp_neg_norm_sub_sq_div_mul_le_log_card [SeminormedAddGroup E] (y : ι → E) (i : ι) :
    ∑ j, exp (-‖y j - y i‖ ^ 2) / (∑ k, exp (-‖y k - y i‖ ^ 2)) * ‖y j - y i‖ ^ 2 ≤
      log (Fintype.card ι) := by
  refine sum_exp_neg_norm_sub_sq_div_mul_le y i ?_
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  -- `card ι - 1 ≤ card ι * log (card ι) ≤ log (card ι) * (card ι * exp 1)`.
  rw [exp_add, exp_log hN]
  nlinarith [self_sub_one_le_mul_log hN.le, one_le_exp zero_le_one,
    mul_nonneg hN.le (log_natCast_nonneg (Fintype.card ι))]

end TauCeti
