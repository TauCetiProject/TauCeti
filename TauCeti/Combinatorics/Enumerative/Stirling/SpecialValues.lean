/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp

/-!
# Stirling numbers with two cycles

The second column of the unsigned first-kind Stirling triangle counts permutations with
two cycles. Its entries are products of a factorial and a harmonic number.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Table 264.
-/

public section

namespace Nat

/-- The number of permutations of `n + 1` elements with two cycles, expressed using the
`n`-th harmonic number. -/
theorem stirlingFirst_succ_two (n : ℕ) :
    (stirlingFirst (n + 1) 2 : ℚ) = n.factorial * harmonic n := by
  induction n with
  | zero => simp [harmonic_zero, stirlingFirst_eq_zero_of_lt (by decide : 1 < 2)]
  | succ n ih =>
    rw [stirlingFirst_succ_succ _ 1, stirlingFirst_one_right, factorial_succ, harmonic_succ]
    push_cast
    rw [ih]
    have hn : (↑(n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn]

end Nat
