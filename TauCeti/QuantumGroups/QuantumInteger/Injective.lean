/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Quantum integers at a generic parameter are distinct

For generic `q` the quantum integers `[n]_q`, `n : ℕ`, are pairwise distinct, in every
characteristic. For integers `r` this fails in characteristic two, where `[-r]_q = -[r]_q = [r]_q`.

## Main results

* `TauCeti.IsGenericQuantumParameter.quantumInteger_natCast_injective`: `n ↦ [n]_q` is injective on
  `ℕ` for generic `q`.
-/

public section

namespace TauCeti

/-- For generic `q`, the quantum integers `[n]_q` with `n : ℕ` are pairwise distinct. -/
theorem IsGenericQuantumParameter.quantumInteger_natCast_injective {K : Type*} [Field K] {q : K}
    (hq : IsGenericQuantumParameter q) :
    Function.Injective fun n : ℕ => quantumInteger q n := by
  intro a b h
  have hq0 := hq.ne_zero
  have h1 : q ^ a - q⁻¹ ^ a = q ^ b - q⁻¹ ^ b := by
    rw [← sub_inv_mul_quantumInteger_natCast, ← sub_inv_mul_quantumInteger_natCast]
    exact congrArg _ h
  -- `(q ^ a - q ^ b) (q ^ (a + b) + 1) = 0`
  have h2 : (q ^ a - q ^ b) * (q ^ (a + b) + 1) = 0 := by
    have ha : q ^ a * q⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    have hb : q ^ b * q⁻¹ ^ b = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    rw [pow_add]
    linear_combination q ^ a * q ^ b * h1 + q ^ b * ha - q ^ a * hb
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hq.pow_injective (sub_eq_zero.mp h3)
  · have h4 : q ^ ((a + b) * 2) = q ^ 0 := by
      rw [pow_mul, eq_neg_of_add_eq_zero_left h3, neg_one_sq, pow_zero]
    have := hq.pow_injective h4
    omega

end TauCeti
