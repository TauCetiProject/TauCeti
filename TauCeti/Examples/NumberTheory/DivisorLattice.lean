/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DivisorLattice.Maximal

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

/-!
# Examples of maximal divisors and rank numbers

* The maximal divisors of `12` below `6` are `4` and `6`, and those below `3` are `2` and `3`: a
  maximal divisor need not be the largest one.
* There are no maximal divisors of `12` below `0`, and `1` is the only one of `1` below `1`.
* The rank numbers of `12 = 2 ^ 2 * 3` are `1, 2, 2, 1`, the coefficients of
  `(1 + X + X ^ 2) * (1 + X)`.
* The squarefree formula for the rank numbers needs its hypothesis: `8` has one divisor with one
  prime factor, not `(3).choose 1 = 3`.
* The comparison of `Nat.divisorRank_half_mul_two_pow_le` is special to the middle rank: it fails
  for the bottom rank of `4`.
-/

public section

open Finset
open scoped ArithmeticFunction.Omega

namespace TauCeti

/-! ### Maximal divisors -/

example : Nat.maximalDivisors 12 6 = {4, 6} := by
  ext d
  rw [Nat.mem_maximalDivisors, show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide]
  constructor
  · rintro ⟨hd, hdx, hmax⟩
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hd hmax
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hdx hmax <;> norm_num
  · intro hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> norm_num

example : Nat.maximalDivisors 12 3 = {2, 3} := by
  ext d
  rw [Nat.mem_maximalDivisors, show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide]
  constructor
  · rintro ⟨hd, hdx, hmax⟩
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hd hmax
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hdx hmax <;> norm_num
  · intro hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> norm_num

example : Nat.maximalDivisors 12 0 = ∅ := Nat.maximalDivisors_of_lt_one 12 one_pos

example : Nat.maximalDivisors 1 1 = {1} := Nat.maximalDivisors_of_le one_ne_zero (by simp)

/-! ### Rank numbers -/

-- The rank numbers of `12` are `1, 2, 2, 1`.
example : (List.range 4).map (Nat.divisorRank 12) = [1, 2, 2, 1] := by
  simp [Nat.divisorRank_def, show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide,
    ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat, filter_insert,
    filter_singleton, List.range_succ]

-- The number `8` has one divisor with one prime factor, although `(Ω 8).choose 1 = 3`.
example : Nat.divisorRank 8 1 = 1 ∧ (Ω 8).choose 1 = 3 := by
  simp [Nat.divisorRank_def, show Nat.divisors 8 = {1, 2, 4, 8} by decide,
    ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat, filter_insert,
    filter_singleton]

-- For `n = 4` the bottom rank has proportion `1 / 3`, more than `(2).choose 0 / 2 ^ 2 = 1 / 4`.
example : ¬Nat.divisorRank 4 0 * 2 ^ Ω 4 ≤ #(Nat.divisors 4) * (Ω 4).choose 0 := by
  simp [show Nat.divisors 4 = {1, 2, 4} by decide, ArithmeticFunction.cardFactors_apply,
    Nat.primeFactorsList_ofNat]

end TauCeti
