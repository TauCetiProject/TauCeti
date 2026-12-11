/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.Positivity

/-!
# Stirling numbers with two blocks or two cycles

The second column of each Stirling triangle has a closed form. For the second kind it
counts bipartitions, and for the unsigned first kind it counts permutations with two cycles.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Table 264.
-/

public section

namespace Nat

/-- The number of partitions of `n + 1` elements into two nonempty blocks. -/
theorem stirlingSecond_succ_two (n : ℕ) : stirlingSecond (n + 1) 2 = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stirlingSecond_succ_succ _ 1, stirlingSecond_one_right, ih, pow_succ]
    have := Nat.two_pow_pos n
    omega

/-- The number of permutations of `n + 1` elements with two cycles, expressed using the
`n`-th harmonic number. -/
theorem stirlingFirst_succ_two (n : ℕ) :
    (stirlingFirst (n + 1) 2 : ℚ) = n.factorial * harmonic n := by
  induction n with
  | zero => simp [harmonic_zero, stirlingFirst_eq_zero_of_lt (by decide : 1 < 2)]
  | succ n ih =>
    rw [stirlingFirst_succ_succ _ 1, stirlingFirst_one_right, factorial_succ, harmonic_succ]
    push_cast
    rw [ih, mul_add, mul_assoc, mul_right_comm _ _ (_ : ℚ)⁻¹,
      mul_inv_cancel₀ (by positivity), one_mul]

end Nat
