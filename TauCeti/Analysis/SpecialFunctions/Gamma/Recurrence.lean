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
`Complex.Gamma_add_one_div_self` without excluding any poles. The poles of `s ↦ Γ(s + 1)`
are the negative integers; `Complex.Gamma` takes the value `0` there by convention, and nowhere
else (`Complex.Gamma_add_one_eq_zero_iff`).

`Real.Gamma_neg_add_one_div_Gamma_add_one` gives the shift by one of the quotient
`Γ(-s) / Γ(s)` for every real `s`, including poles.
-/

public section

namespace Complex

/-- The Gamma recurrence in quotient form, valid also at `s = 0`, where both sides are `0` by
convention. -/
@[simp]
theorem Gamma_add_one_div_self (s : ℂ) : Gamma (s + 1) / s = Gamma s := by
  apply inv_injective
  rw [inv_div, div_eq_mul_inv, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s]

/-- `Gamma (s + 1) = 0` exactly when `s` is a negative integer: these are the poles of
`s ↦ Γ(s + 1)`, where `Complex.Gamma` takes the value `0` by convention. -/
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

/-- For `b ≠ 0, −1`, applying the Gamma recurrence twice converts `X − b Y = t Z` into
a relation between `Γ(b) X`, `Γ(b + 1) Y` and `Γ(b + 2) Z`. -/
theorem Gamma_mul_sub_of_sub_mul {b X Y t Z : ℂ} (hb₀ : b ≠ 0) (hb₁ : b ≠ -1)
    (h : X - b * Y = t * Z) :
    b * (b + 1) * (Gamma b * X - Gamma (b + 1) * Y) = t * (Gamma (b + 2) * Z) := by
  rw [show b + 2 = b + 1 + 1 by ring,
    Gamma_add_one (b + 1) (by simpa using sub_ne_zero.mpr hb₁),
    Gamma_add_one b hb₀, sub_eq_iff_eq_add.mp h]
  ring

end Complex

namespace Real

/-- Shifting the argument of `Γ(-s) / Γ(s)` by one divides it by `-s(s + 1)`.
At `s = 0` and `s = -1` both sides vanish. -/
theorem Gamma_neg_add_one_div_Gamma_add_one (s : ℝ) :
    Gamma (-(s + 1)) / Gamma (s + 1) = -(Gamma (-s) / Gamma s) / (s * (s + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have h : Gamma (-1) = 0 := by simpa using Gamma_neg_nat_eq_zero 1
    simp [h]
  rcases eq_or_ne (s + 1) 0 with h | h
  · simp [h]
  have hΓ : Gamma (-s) = -(s + 1) * Gamma (-(s + 1)) := by
    rw [← Gamma_add_one (neg_ne_zero.2 h), neg_add, neg_add_cancel_right]
  rw [hΓ, Gamma_add_one hs]
  field_simp

end Real
