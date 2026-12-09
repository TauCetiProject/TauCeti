/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.FieldSimp

/-!
# Integral rationals with product one

If two rationals that are integers have product `1`, they are both `1` or both `-1`. A rational
`x` with `x r` an integer for every rational `r` is `0`, and a rational `q` such that `q s` is an
integer exactly when `s` is, for every rational `s`, is `±1`.

## Main results

* `Rat.eq_one_or_neg_one_pair_of_mul_eq_one`
* `Rat.eq_zero_of_forall_mul_mem_range`
* `Rat.eq_one_or_eq_neg_one_of_forall_mul_mem_range_iff`
-/

public section

namespace Rat

/-- Two rationals that are integers with product one are both `1` or both `-1`. -/
theorem eq_one_or_neg_one_pair_of_mul_eq_one {a b : ℚ} (ha : ∃ n : ℤ, (n : ℚ) = a)
    (hb : ∃ m : ℤ, (m : ℚ) = b) (hab : a * b = 1) :
    (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  have hnm : n * m = 1 := by exact_mod_cast hab
  exact_mod_cast Int.eq_one_or_neg_one_of_mul_eq_one' hnm

/-- A rational number `x` such that `x r` is an integer for every rational `r` is `0`: otherwise
`r = (2x)⁻¹` gives `1 / 2`. -/
theorem eq_zero_of_forall_mul_mem_range {x : ℚ} (h : ∀ r : ℚ, x * r ∈ Set.range ((↑) : ℤ → ℚ)) :
    x = 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := h (2 * x)⁻¹
  have h2 : (2 * k : ℚ) = 1 := by rw [hk]; field_simp
  have h2' : 2 * k = 1 := by exact_mod_cast h2
  omega

/-- A rational number `q` such that `q s` is an integer exactly when `s` is, for every rational
`s`, is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_forall_mul_mem_range_iff {q : ℚ}
    (hs : ∀ s : ℚ, q * s ∈ Set.range ((↑) : ℤ → ℚ) ↔ s ∈ Set.range ((↑) : ℤ → ℚ)) :
    q = 1 ∨ q = -1 := by
  -- `q ≠ 0`, as otherwise every rational would be an integer
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact one_ne_zero (eq_zero_of_forall_mul_mem_range fun r ↦ by simpa using (hs r).1 ⟨0, by simp⟩)
  -- so `q = q · 1` and `q⁻¹` are integers with product `1`
  have hq := (hs 1).2 ⟨1, by simp⟩
  rw [mul_one] at hq
  exact (eq_one_or_neg_one_pair_of_mul_eq_one hq ((hs q⁻¹).1 ⟨1, by simp [hq0]⟩)
    (mul_inv_cancel₀ hq0)).imp And.left And.left

end Rat
