/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.CoordinateAxesIndex
import Mathlib.Tactic.NormNum.Prime

/-!
# Checks for the index functions of the coordinate axes

For `(p,r,m) = (2,1,3)` the functions differ: `t_od = 1` and `t_ev = 0`, since `3 = 2 r + 1`. For
`(p,r,m) = (3,1,1)` they differ as well, `t_od = 2` and `t_ev = 1`, since `3 = 1 * 3`. For
`(2,2,3)` both are `1`.

The multiplicities for three letters are `c_2(2) = 3` and `c_2(3) = 2`, and for two letters `c_1(m)`
is `1` for even `m` and `0` for odd `m`. So for two coordinate axes, `r = 2` and every odd prime
`p`, the length in degree `4` is `c_1(2) + c_1(4) = 2`.
-/

open TauCeti

example : axesOddIndex 2 1 3 = 1 := by
  rw [axesOddIndex_eq_add_one_iff two_ne_zero]; decide

example : axesEvenIndex 2 1 3 = 0 := by
  rw [axesEvenIndex_eq_zero_iff (by decide)]; decide

example : axesOddIndex 3 1 1 = 2 := axesOddIndex_of_mul_pow_eq (j := 1) (by decide) (by decide)

example : axesEvenIndex 3 1 1 = 1 := axesEvenIndex_of_mul_pow_eq (j := 1) (by decide) (by decide)

example : axesOddIndex 2 2 3 = 1 ∧ axesEvenIndex 2 2 3 = 1 := by
  rw [axesOddIndex_eq_add_one_iff two_ne_zero, axesEvenIndex_eq_add_one_iff two_ne_zero]; decide

example : axesMultiplicity 3 2 = 3 := by simp

example : axesMultiplicity 3 3 = 2 := by
  have h := mul_noCyclicRepetitionCyclicWordCount 3 3
  rw [Nat.prime_three.sum_divisors] at h
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_three] at h
  rw [axesMultiplicity_of_odd 3 (by decide), Nat.prime_three.sum_divisors]
  simp
  omega

example {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    ∑ m ∈ Finset.Ioc 0 (2 * 2) with ¬ p ∣ m ∧ Even m, ∑ s ∈ m.divisors with Even s,
        ∑ u ∈ Finset.range (axesEvenIndex p 2 m),
          (axesEvenIndex p 2 m - u) * noCyclicRepetitionCyclicWordCount 2 (s * p ^ u) = 2 := by
  rw [sum_axesEvenIndex_sub_mul hp hp₂,
    show (Finset.Ioc 0 (2 * 2)).filter Even = {2, 4} by decide, Finset.sum_pair (by decide),
    axesMultiplicity_two_left (by decide), axesMultiplicity_two_left (by decide)]
  decide
