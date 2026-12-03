/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity

/-!
# Odd and even indices and their gaps

`TauCeti.oddGapEquiv` takes an odd gap and the smaller of two natural numbers and returns
the indices of the odd and even numbers. `TauCeti.oddGapEquiv_pow_add_pow` computes
the sum of two powers after this reindexing, using `pow_add`.
-/

public section

namespace TauCeti

/-- Recover the odd and even indices from the odd gap and the smaller exponent.
The output `(i, j)` represents the odd exponent `2 * i + 1` and the even exponent `2 * j`. -/
def oddGapEquiv : ({e : ℕ // Odd e} × ℕ) ≃ ℕ × ℕ where
  toFun x := if x.2 % 2 = 0 then ((x.1.val + x.2) / 2, x.2 / 2)
    else (x.2 / 2, (x.1.val + x.2) / 2)
  invFun x := if h : x.1 < x.2 then
      (⟨2 * x.2 - (2 * x.1 + 1), by rw [Nat.odd_iff]; lia⟩, 2 * x.1 + 1)
    else (⟨2 * x.1 + 1 - 2 * x.2, by rw [Nat.odd_iff]; lia⟩, 2 * x.2)
  left_inv x := (by grind)
  right_inv x := (by grind)

/-- Recover the indices of the odd and even numbers from their gap and the smaller number.
Use this formula explicitly so that `simp` can cancel symbolic round trips. -/
theorem oddGapEquiv_apply (x : {e : ℕ // Odd e} × ℕ) :
    oddGapEquiv x = if x.2 % 2 = 0 then ((x.1.val + x.2) / 2, x.2 / 2)
      else (x.2 / 2, (x.1.val + x.2) / 2) := (rfl)

/-- Recover the odd gap and the smaller number from the odd and even indices.
Use this formula explicitly so that `simp` can cancel symbolic round trips. -/
theorem oddGapEquiv_symm_apply (x : ℕ × ℕ) :
    oddGapEquiv.symm x = if h : x.1 < x.2 then
      (⟨2 * x.2 - (2 * x.1 + 1), Nat.odd_iff.mpr (by lia)⟩, 2 * x.1 + 1)
    else (⟨2 * x.1 + 1 - 2 * x.2, Nat.odd_iff.mpr (by lia)⟩, 2 * x.2) := (rfl)

/-- If the smaller number is even, the larger number supplies the odd index. -/
@[simp]
theorem oddGapEquiv_apply_of_even (x : {e : ℕ // Odd e} × ℕ) (h : Even x.2) :
    oddGapEquiv x = ((x.1.val + x.2) / 2, x.2 / 2) := by
  rw [oddGapEquiv_apply, ite_eq_left (Nat.even_iff.mp h)]

/-- If the smaller number is odd, it supplies the odd index. -/
@[simp]
theorem oddGapEquiv_apply_of_odd (x : {e : ℕ // Odd e} × ℕ) (h : Odd x.2) :
    oddGapEquiv x = (x.2 / 2, (x.1.val + x.2) / 2) := by
  rw [oddGapEquiv_apply, ite_eq_right (Nat.even_iff.not.mp (Nat.not_even_iff_odd.mpr h))]

/-- If the odd index is strictly smaller, the smaller number is odd. -/
@[simp]
theorem oddGapEquiv_symm_apply_of_lt (x : ℕ × ℕ) (h : x.1 < x.2) :
    oddGapEquiv.symm x = (⟨2 * x.2 - (2 * x.1 + 1), Nat.odd_iff.mpr (by lia)⟩, 2 * x.1 + 1) := by
  rw [oddGapEquiv_symm_apply, dite_eq_left h]

/-- If the even index is no larger, the smaller number is even. -/
@[simp]
theorem oddGapEquiv_symm_apply_of_le (x : ℕ × ℕ) (h : x.2 ≤ x.1) :
    oddGapEquiv.symm x = (⟨2 * x.1 + 1 - 2 * x.2, Nat.odd_iff.mpr (by lia)⟩, 2 * x.2) := by
  rw [oddGapEquiv_symm_apply, dite_eq_right (not_lt_of_ge h)]

/-- Reindexing by the smaller exponent and the odd gap does not change the monomial degree.
This generalizes `New.exists_pow_add_pow_eq` in `grh/src/Lib/General/Algebra/SeriesCongruences.lean`
of [lsernau/grh-lean][reference] (Apache 2.0, Copyright 2026 Anthropic, PBC).

[reference]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/
theorem oddGapEquiv_pow_add_pow (p : ℕ) (x : {e : ℕ // Odd e} × ℕ) :
    p ^ (2 * (oddGapEquiv x).1 + 1) + p ^ (2 * (oddGapEquiv x).2) =
      (p ^ x.1.val + 1) * p ^ x.2 := by
  obtain ⟨⟨e, he⟩, j⟩ := x
  rw [Nat.odd_iff] at he
  simp only [oddGapEquiv_apply, add_mul, ← pow_add, one_mul]
  grind

end TauCeti
