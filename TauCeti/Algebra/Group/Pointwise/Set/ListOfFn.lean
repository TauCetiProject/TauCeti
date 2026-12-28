/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn

/-!
# Products of words in a monoid

A product of powers admits a bound in terms of the lengths of its factors.
-/

public section

open Set
open scoped Pointwise

variable {M : Type*} [Monoid M]

/-- The product of `k` words of length `p`, each raised to the power `n`,
is a word of length `k * p * n`. -/
theorem Set.prod_ofFn_pow_mem_pow (B : Set M) {k p : ℕ} {x : Fin k → M}
    (hx : ∀ i, x i ∈ B ^ p) (n : ℕ) :
    (List.ofFn fun i ↦ x i ^ n).prod ∈ B ^ (k * p * n) := by
  rw [Nat.mul_assoc, pow_mul' B k, pow_mul B p n]
  exact Set.mem_pow.mpr ⟨fun i ↦ ⟨x i ^ n, Set.pow_mem_pow (hx i)⟩, rfl⟩
