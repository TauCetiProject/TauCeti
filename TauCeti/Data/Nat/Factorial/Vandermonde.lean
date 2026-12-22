/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.RingTheory.Binomial

/-!
# Vandermonde's identity for descending factorials

Splitting an ordered selection from two groups according to how many entries come from the
first group gives the binary descending-factorial form of Vandermonde's identity. The identity
is stated in `ℕ`, so it can be cast into any semiring at its use sites.
-/

public section

open scoped BigOperators

namespace Nat

/-- The descending factorial of a sum, expanded by the number of entries from each summand. -/
theorem descFactorial_add (m n k : ℕ) :
    (m + n).descFactorial k = ∑ ℓ ∈ Finset.range (k + 1),
      k.choose ℓ * m.descFactorial ℓ * n.descFactorial (k - ℓ) := by
  have h := Ring.descPochhammer_smeval_add (R := ℤ) (r := (m : ℤ)) (s := (n : ℤ)) k
    (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [← Nat.cast_add, Polynomial.descPochhammer_smeval_eq_descFactorial] at h
  simp_rw [Polynomial.descPochhammer_smeval_eq_descFactorial] at h
  exact_mod_cast h.trans (Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _ |>.symm)

end Nat
