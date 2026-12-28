/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import TauCeti.Analysis.Asymptotics.Sum.Harmonic

/-!
# Twelve decimals of the Euler–Mascheroni constant

This file proves `0.577215664901 < γ < 0.577215664902` for the Euler–Mascheroni constant `γ`. It
is the precision needed for ten-digit enclosures of the value `Ei(1)` of the exponential integral
and the value `li(2)` of the logarithmic integral, whose series formulas contain `γ`.

The Euler–Maclaurin formula `TauCeti.exists_mem_Icc_sum_Ico_inv_eq`, taken up to the term in
`n⁻⁶`, encloses `γ` between two values that differ by `1 / (252 n⁶)`. At `n = 64` this is less
than `10⁻¹³`. The coarser bounds `TauCeti.eulerMascheroniConstant_gt_d5` and
`TauCeti.eulerMascheroniConstant_lt_d5` have lighter imports.

## Main results

* `TauCeti.eulerMascheroniConstant_gt_d12`, `TauCeti.eulerMascheroniConstant_lt_d12`:
  `0.577215664901 < γ < 0.577215664902`.

## References

* NIST *Digital Library of Mathematical Functions*, §2.10(i), formula 2.10.8.
-/

public section

open Finset Real

namespace TauCeti

/-- The Euler–Maclaurin formula at `n = 64` up to the term in `n⁻⁶`, solved for `γ`. -/
private theorem exists_eulerMascheroniConstant_eq :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, eulerMascheroniConstant = ∑ j ∈ range 63, (1 + (j : ℝ))⁻¹ +
      1 / (2 * 64) + 1 / (12 * 64 ^ 2) - 1 / (120 * 64 ^ 4) + θ / (252 * 64 ^ 6) - log 64 := by
  obtain ⟨θ, hθ, h⟩ := exists_mem_Icc_sum_Ico_inv_eq (m := 3) (n := 64) (by norm_num) (by norm_num)
  refine ⟨θ, hθ, ?_⟩
  simp only [sum_Ico_eq_sum_range, Nat.add_one_sub_one, sum_range_succ (n := 1), sum_range_one,
    Nat.reduceMul, Nat.reduceAdd, bernoulli_two, bernoulli_four, bernoulli_six,
    Nat.cast_add, Nat.cast_one] at h
  norm_num at h ⊢
  linarith

/-- A decimal lower bound for the Euler–Mascheroni constant: `0.577215664901 < γ`. -/
theorem eulerMascheroniConstant_gt_d12 : 0.577215664901 < eulerMascheroniConstant := by
  obtain ⟨θ, hθ, h⟩ := exists_eulerMascheroniConstant_eq
  have hlog : log 64 < 4.1588830833598 := by dyadic_interval +kernel [prec := 60]
  norm_num [sum_range_succ] at h hlog ⊢
  linarith [hθ.1]

/-- A decimal upper bound for the Euler–Mascheroni constant: `γ < 0.577215664902`. -/
theorem eulerMascheroniConstant_lt_d12 : eulerMascheroniConstant < 0.577215664902 := by
  obtain ⟨θ, hθ, h⟩ := exists_eulerMascheroniConstant_eq
  have hlog : 4.1588830833596 < log 64 := by dyadic_interval +kernel [prec := 60]
  norm_num [sum_range_succ] at h hlog ⊢
  linarith [hθ.2]

end TauCeti
