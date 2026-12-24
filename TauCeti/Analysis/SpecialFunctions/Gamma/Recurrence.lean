/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gamma recurrence in quotient form

In formulas for hypergeometric series, shifting a bottom parameter from `s` to `s + 1`
introduces the factor `Γ(s + 1) / s`. The reciprocal Gamma recurrence gives
`Complex.Gamma_add_one_div_self` without excluding any poles. The shifted value vanishes
exactly at negative integers (`Complex.Gamma_add_one_eq_zero_iff`).
-/

public section

namespace Complex

/-- The Gamma recurrence in quotient form, valid also at `s = 0` since both sides vanish. -/
@[simp]
theorem Gamma_add_one_div_self (s : ℂ) : Gamma (s + 1) / s = Gamma s := by
  apply inv_injective
  rw [inv_div, div_eq_mul_inv, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s]

/-- The shifted Gamma function vanishes exactly at the negative integers. -/
theorem Gamma_add_one_eq_zero_iff (s : ℂ) :
    Gamma (s + 1) = 0 ↔ ∃ k : ℤ, k < 0 ∧ s = k := by
  rw [Gamma_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨-(n + 1), by omega, by push_cast; linear_combination hn⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(-k - 1).toNat, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring

end Complex
