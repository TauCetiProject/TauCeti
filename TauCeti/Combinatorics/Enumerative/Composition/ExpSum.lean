/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Analysis.Analytic.Composition

/-!
# Compositions and the exponential series

The sum over all compositions `c = (c₁, …, c_k)`, of all numbers, of the weights
`w c₁ ⋯ w c_k / k!` is `exp (∑ i, w i)`, where `k` is the number of parts. This file proves the
inequality for the compositions of the numbers `j ≤ J` into at least two parts, which form a finite
sum. Such sums occur in recursions that come from the composition of formal flows, for example in
the modified equation of a numerical method.

## Main results

* `TauCeti.sum_composition_two_le_length_le_exp`: for weights `w ≥ 0` on `{1, …, J}` of sum `S`, the
  compositions of the numbers `1 ≤ j ≤ J` with at least two parts contribute at most
  `exp S - 1 - S`.
-/

public section

open Finset FormalMultilinearSeries
open scoped Nat

namespace TauCeti

/-- **Compositions and the exponential series.** Let `w ≥ 0` be weights on `{1, …, J}`. The sum of
`w c₁ ⋯ w c_k / k!` over the compositions `c = (c₁, …, c_k)` of the numbers `1 ≤ j ≤ J` with `k ≥ 2`
parts is at most `exp S - 1 - S`, where `S = ∑ i, w i`. -/
theorem sum_composition_two_le_length_le_exp {w : ℕ → ℝ} {J : ℕ}
    (hw : ∀ i ∈ Icc 1 J, 0 ≤ w i) :
    ∑ j ∈ Icc 1 J, ∑ c : Composition j with 2 ≤ c.length,
        (c.length ! : ℝ)⁻¹ * (c.blocks.map w).prod ≤
      Real.exp (∑ i ∈ Icc 1 J, w i) - 1 - ∑ i ∈ Icc 1 J, w i := by
  set S := ∑ i ∈ Icc 1 J, w i
  have hS : 0 ≤ S := sum_nonneg hw
  have hexp := Real.sum_le_exp_of_nonneg hS (J + 1 + 1)
  rw [sum_sigma']
  calc
    _ ≤ ∑ p ∈ compPartialSumTarget 2 (J + 1) (J + 1),
          (p.2.length ! : ℝ)⁻¹ * (p.2.blocks.map w).prod := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · rintro ⟨j, c⟩ hc
          obtain ⟨hj, hc⟩ := mem_sigma.1 hc
          have hjJ := (mem_Icc.1 hj).2
          exact mem_compPartialSumTarget_iff.2 ⟨(mem_filter.1 hc).2,
            Nat.lt_succ_of_le (c.length_le.trans hjJ),
            fun i ↦ Nat.lt_succ_of_le ((c.blocksFun_le i).trans hjJ)⟩
        · rintro ⟨j, c⟩ hc -
          rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
          exact mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ hw _ (mem_Icc.2
            ⟨c.one_le_blocksFun i, Nat.le_of_lt_succ ((mem_compPartialSumTarget_iff.1 hc).2.2 i)⟩))
    _ = ∑ k ∈ Ico 2 (J + 1), S ^ k / k ! := by
        symm
        have hI : Icc 1 J = Ico 1 (J + 1) := by ext; simp
        simp_rw [S, hI, div_eq_inv_mul, sum_pow', mul_sum]
        rw [sum_sigma']
        refine compChangeOfVariables_sum 2 (J + 1) (J + 1) _ _ ?_
        rintro ⟨k, b⟩ hb
        rw [compChangeOfVariables_length]
        change _ = _ * ((List.ofFn b).map w).prod
        rw [List.map_ofFn, List.prod_ofFn]
        rfl
    _ ≤ ∑ k ∈ Ico 2 (J + 1 + 1), S ^ k / k ! :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by lia)) fun _ _ _ ↦ by positivity
    _ ≤ Real.exp S - 1 - S := by
        rw [sum_Ico_eq_sub _ (by lia)]
        simp only [sum_range_succ, sum_range_zero] at hexp ⊢
        norm_num at hexp ⊢
        linarith

end TauCeti
