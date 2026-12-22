/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End

/-!
# Permutations of a quotient induced by permutations

An equivalence `g` of a type with itself that preserves a setoid induces a permutation
`Quotient.congr g h` of the quotient. Its powers are induced by the iterates of `g`.
-/

public section

/-- The `r`-th power of the permutation of a quotient induced by `g` is induced by `g^[r]`. -/
@[simp]
theorem Quotient.congr_pow_mk {α : Type*} {s : Setoid α} (g : α ≃ α)
    (h : ∀ x y, s x y ↔ s (g x) (g y)) (r : ℕ) (x : α) :
    ((Quotient.congr g h : Equiv.Perm (Quotient s)) ^ r) (Quotient.mk s x) =
      Quotient.mk s (g^[r] x) := by
  induction r with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, Function.iterate_zero_apply]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply', Quotient.congr_mk]
