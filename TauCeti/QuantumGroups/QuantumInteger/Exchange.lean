/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev

/-!
# The exchange rule for quantum integers

Write `[n]` for the quantum integer at a loop parameter `δ`. This file proves
`[b + 1] [a + b] - [b] [a + b + 1] = [a]` (`TauCeti.qInt_add_qInt_mul_qInt`), the value at `δ` of
the identity `Polynomial.Chebyshev.S_mul_S_add_one_sub_S_add_one_mul_S`. It holds over every
commutative ring.
-/

public section

open Polynomial Polynomial.Chebyshev

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The **exchange rule** for quantum integers: `[b + 1] [a + b] - [b] [a + b + 1] = [a]`, stated
without subtraction. -/
theorem qInt_add_qInt_mul_qInt (δ : R) (a b : ℕ) :
    qInt R δ a + qInt R δ b * qInt R δ (a + b + 1) =
      qInt R δ (b + 1) * qInt R δ (a + b) := by
  have h := congrArg (eval δ) (S_mul_S_add_one_sub_S_add_one_mul_S R ((a : ℤ) + b - 1) (b - 1))
  rw [sub_add_cancel, sub_add_cancel, show (a : ℤ) + b - 1 - (b - 1) - 1 = a - 1 by ring,
    eval_sub, eval_mul, eval_mul] at h
  simp only [qInt_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  linear_combination -h

end TauCeti
