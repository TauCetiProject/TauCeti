/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Fourth roots of unity in `ℂ`

The complex solutions of `c ^ 4 = 1` are `1`, `-1`, `I` and `-I`.
-/

public section

namespace Complex

/-- A complex number is a fourth root of unity if and only if it is `1`, `-1`, `I` or `-I`. -/
theorem pow_four_eq_one_iff {c : ℂ} :
    c ^ 4 = 1 ↔ c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ) := by
  have hc2 : c ^ 4 = 1 → c ^ 2 = 1 ∨ c ^ 2 = -1 := by
    intro hc
    have h : (c ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 by norm_num, hc]
    exact sq_eq_one_iff.mp h
  constructor
  · intro hc
    rcases hc2 hc with h2 | h2
    · rcases sq_eq_one_iff.mp h2 with h | h <;> simp [h]
    · have hsq : c ^ 2 = Complex.I ^ 2 := by rw [h2, Complex.I_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
  · intro hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num [Complex.I_sq]
    · have hI4 : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]
        norm_num
      rw [neg_pow, hI4]
      norm_num

end Complex
