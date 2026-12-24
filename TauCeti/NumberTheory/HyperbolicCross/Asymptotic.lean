/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HyperbolicCross.Basic

import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LSeries.HigherPole.DivisorSum

/-!
# The asymptotic size of the hyperbolic cross

For `d ≥ 1` the hyperbolic cross `Γ_d(N) = {k ∈ ℤᵈ : ∏ⱼ max(1, |kⱼ|) ≤ N}` satisfies
`#Γ_d(N) ∼ 2ᵈ / (d - 1)! · N (log N) ^ (d - 1)`. The count is a sum over the number `j ≤ d` of
nonzero coordinates; the vectors without zero coordinates give the leading term, and those with a
zero coordinate are fewer by a factor of order `log N` or more.

## Main results

* `TauCeti.tendsto_card_hyperbolicCross`: the limit of `#Γ_d(N) / (N (log N) ^ (d - 1))`.

## References

* D. Dung, V. Temlyakov and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics, CRM Barcelona, Birkhäuser, 2018, (2.3.2), p. 22, which gives the order of growth.
-/

public section

open Filter Finset
open scoped ArithmeticFunction.zeta Topology

namespace TauCeti

/-- **The asymptotic size of the hyperbolic cross**: for `d ≥ 1`,
`#Γ_d(N) / (N (log N) ^ (d - 1)) → 2ᵈ / (d - 1)!` as `N → ∞`. -/
theorem tendsto_card_hyperbolicCross {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ ↦ (#(hyperbolicCross d N) : ℝ) / (N * Real.log N ^ (d - 1))) atTop
      (𝓝 (2 ^ d / (d - 1).factorial)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel]
  -- The vectors without zero coordinates.
  have hmain : Tendsto (fun N : ℕ ↦
      (#{a ∈ Fintype.piFinset fun _ : Fin (m + 1) ↦ Icc 1 N | ∏ i, a i ≤ N} : ℝ) /
        (N * Real.log N ^ m)) atTop (𝓝 (m.factorial : ℝ)⁻¹) := by
    simpa only [Function.comp_def, Nat.floor_natCast, Nat.cast_sum,
      ArithmeticFunction.card_piFinset_Icc_filter_prod_le_eq_sum_zeta_pow] using
      (ArithmeticFunction.tendsto_sum_Ioc_zeta_pow_succ_div m).comp tendsto_natCast_atTop_atTop
  have hrest := tendsto_finsetSum (range (m + 1)) fun j hj ↦
    (ArithmeticFunction.tendsto_card_prod_le_div_of_le
      (Nat.lt_succ_iff.mp (mem_range.mp hj))).const_mul
      ((m + 1).choose j * 2 ^ j : ℝ)
  have h := hrest.add (hmain.const_mul ((2 : ℝ) ^ (m + 1)))
  simp only [mul_zero, sum_const_zero, zero_add, ← div_eq_mul_inv] at h
  refine h.congr fun N ↦ ?_
  rw [card_hyperbolicCross, sum_range_succ _ (m + 1), Nat.choose_self, one_mul]
  push_cast
  rw [add_div, sum_div]
  simp only [mul_div_assoc]

end TauCeti
