/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Equiv.Defs

/-!
# Odd and even indices and their gaps

`Nat.oddGapEquiv` indexes a pair consisting of an odd and an even natural number by
their odd gap and the smaller of the two numbers. `Nat.oddGapEquiv_pow_add` computes
the sum of two powers after this reindexing, using `pow_add`.
-/

public section

namespace Nat

/-- Index an odd and an even Frobenius exponent by their positive gap and smaller exponent.
The output `(i, j)` represents the odd exponent `2 * i + 1` and the even exponent `2 * j`. -/
def oddGapEquiv : ({e : ℕ // Odd e} × ℕ) ≃ ℕ × ℕ where
  toFun x := if x.2 % 2 = 0 then ((x.1.val + x.2) / 2, x.2 / 2)
    else (x.2 / 2, (x.1.val + x.2) / 2)
  invFun x := if h : x.1 < x.2 then
      (⟨2 * x.2 - (2 * x.1 + 1), by rw [Nat.odd_iff]; lia⟩, 2 * x.1 + 1)
    else (⟨2 * x.1 + 1 - 2 * x.2, by rw [Nat.odd_iff]; lia⟩, 2 * x.2)
  left_inv x := (by grind)
  right_inv x := (by grind)

/-- Recover the indices of the odd and even numbers from their gap and the smaller number. -/
@[simp]
theorem oddGapEquiv_apply (x : {e : ℕ // Odd e} × ℕ) :
    oddGapEquiv x = if x.2 % 2 = 0 then ((x.1.val + x.2) / 2, x.2 / 2)
      else (x.2 / 2, (x.1.val + x.2) / 2) := (rfl)

/-- Recover the odd gap and the smaller number from the odd and even indices. -/
@[simp]
theorem oddGapEquiv_symm_apply (x : ℕ × ℕ) :
    oddGapEquiv.symm x = if h : x.1 < x.2 then
      (⟨2 * x.2 - (2 * x.1 + 1), Nat.odd_iff.mpr (by lia)⟩, 2 * x.1 + 1)
    else (⟨2 * x.1 + 1 - 2 * x.2, Nat.odd_iff.mpr (by lia)⟩, 2 * x.2) := (rfl)

/-- Reindexing by the smaller exponent and the odd gap does not change the monomial degree. -/
theorem oddGapEquiv_pow_add (p : ℕ) (x : {e : ℕ // Odd e} × ℕ) :
    p ^ (2 * (oddGapEquiv x).1 + 1) + p ^ (2 * (oddGapEquiv x).2) =
      (p ^ x.1.val + 1) * p ^ x.2 := by
  obtain ⟨⟨e, he⟩, j⟩ := x
  rw [Nat.odd_iff] at he
  simp only [oddGapEquiv_apply, add_mul, ← pow_add, one_mul]
  grind

end Nat
