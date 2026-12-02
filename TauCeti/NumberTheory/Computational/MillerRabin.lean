/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Data.Nat.Factorization.Basic

/-!
# Strong Miller–Rabin liars

For an odd `n > 1` write `n - 1 = 2 ^ h * t` with `t` odd: here `h = (n - 1).factorization 2`
and `t = ordCompl[2] (n - 1) = (n - 1) / 2 ^ h`, the odd part of `n - 1` (Mathlib's
`Nat.coprime_ordCompl` and `Nat.ordProj_mul_ordCompl_eq_self`). A base `a` with `0 < a < n` is a
*strong liar* for `n` when, in `ZMod n`, either `a ^ t = 1` or `a ^ (t * 2 ^ j) = -1` for some
`j < h`. The strong Miller–Rabin test declares `n` a probable prime when a chosen base is a strong
liar. The sample space is all of `1, …, n - 1`, not only the units; a strong liar is nevertheless
coprime to `n`.

Every base passes when `n` is an odd prime: by Fermat `a ^ (t * 2 ^ h) = 1`, and in the chain of
successive squares `a ^ t, a ^ (2 * t), …, a ^ (2 ^ h * t)` the term before the first `1`, if
there is one, is a square root of `1` other than `1`, hence `-1`. This step holds in every ring
without zero divisors (`TauCeti.pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one`).

## Main definitions

* `TauCeti.Computational.StrongLiar n a`: `a` is a strong Miller–Rabin liar for `n`.

## Main results

* `TauCeti.pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one`: in a ring without zero divisors, if
  `x ^ (t * 2 ^ h) = 1` then `x ^ t = 1` or `x ^ (t * 2 ^ j) = -1` for some `j < h`.
* `TauCeti.Computational.StrongLiar.coprime`: a strong liar is coprime to `n`.
* `TauCeti.Computational.strongLiar_one`: the base `1` passes for every odd `n > 1`.
* `TauCeti.Computational.strongLiar_of_prime`: if `n` is an odd prime, every base `0 < a < n`
  is a strong liar.

The file ends with the computed checks: `3` is a strong liar for `7`, nothing is a strong liar for
`1`, and the composite `2047 = 23 * 89` passes the strong test to base `2`.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., §10.2,
  pp. 308–310, and Theorem 10.3 (the prime case), p. 309.
-/

public section

namespace TauCeti

/-- **Square roots of one along a chain of squarings.** In a ring without zero divisors, if
`x ^ (t * 2 ^ h) = 1` then either `x ^ t = 1` or one of the earlier squares `x ^ (t * 2 ^ j)`,
`j < h`, equals `-1`: the term before the first `1` of the chain is a square root of `1` other
than `1`. -/
theorem pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one {R : Type*} [Ring R] [NoZeroDivisors R]
    {x : R} {t h : ℕ} (hx : x ^ (t * 2 ^ h) = 1) :
    x ^ t = 1 ∨ ∃ j < h, x ^ (t * 2 ^ j) = -1 := by
  induction h with
  | zero => simpa using hx
  | succ h ih =>
    rw [pow_succ, ← mul_assoc, pow_mul] at hx
    rcases sq_eq_one_iff.1 hx with h1 | h1
    · exact (ih h1).imp_right fun ⟨j, hj, hneg⟩ ↦ ⟨j, by omega, hneg⟩
    · exact .inr ⟨h, by omega, h1⟩

namespace Computational

/-- **Strong Miller–Rabin liar** (TauCetiRoadmap ComputationalNumberTheory §1.7): `n > 1` is odd,
`0 < a < n`, and with `n − 1 = 2 ^ h * t`, `t` odd, either `a ^ t = 1` or `a ^ (t * 2 ^ j) = −1`
in `ZMod n` for some `j < h`. Here `t = (n - 1) / 2 ^ (n - 1).factorization 2` is
`ordCompl[2] (n - 1)`. -/
def StrongLiar (n a : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ 0 < a ∧ a < n ∧
    ((a : ZMod n) ^ ((n - 1) / 2 ^ (n - 1).factorization 2) = 1 ∨
      ∃ j < (n - 1).factorization 2,
        (a : ZMod n) ^ ((n - 1) / 2 ^ (n - 1).factorization 2 * 2 ^ j) = -1)

/-- A strong liar for `n` is coprime to `n`, although the sample space `1, …, n - 1` contains
non-units: a power of `a` is `1` or `-1` in `ZMod n`, so `a` is a unit there. -/
theorem StrongLiar.coprime {n a : ℕ} (h : StrongLiar n a) : a.Coprime n := by
  obtain ⟨hn, -, -, -, h⟩ := h
  have ht := Nat.ordCompl_pos 2 (Nat.sub_ne_zero_of_lt hn)
  rw [← ZMod.isUnit_iff_coprime]
  rcases h with h | ⟨j, -, h⟩
  · exact IsUnit.of_pow_eq_one h ht.ne'
  · refine IsUnit.of_pow_eq_one (n := (n - 1) / 2 ^ (n - 1).factorization 2 * 2 ^ j * 2) ?_
      (by positivity)
    rw [pow_mul, h, neg_one_sq]

/-- The base `1` is a strong liar for every odd `n > 1`. -/
theorem strongLiar_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) : StrongLiar n 1 :=
  ⟨hn, hodd, one_pos, hn, .inl (by simp)⟩

/-- **Prime inputs pass every admissible base** (TauCetiRoadmap ComputationalNumberTheory §1.8):
if `n` is an odd prime and `0 < a < n`, then `a` is a strong liar for `n`. Fermat's little theorem
gives `a ^ (n - 1) = 1` in the field `ZMod n`, and the square roots of `1` there are `±1`. -/
theorem strongLiar_of_prime {n a : ℕ} (hp : n.Prime) (hodd : Odd n) (ha : 0 < a) (han : a < n) :
    StrongLiar n a := by
  have := Fact.mk hp
  have ha0 : (a : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha han
  have hpow := ZMod.pow_card_sub_one_eq_one ha0
  rw [← Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2, mul_comm] at hpow
  exact ⟨hp.one_lt, hodd, ha, han, pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one hpow⟩

/-! ### Checks (TauCetiRoadmap ComputationalNumberTheory §1.7) -/

/-- `3` is a strong liar for `7`: `6 = 2 * 3` and `3 ^ 3 = -1` in `ZMod 7`. -/
example : StrongLiar 7 3 := by
  have h : (7 - 1).factorization 2 = 1 := by
    rw [show 7 - 1 = 2 ^ 1 * 3 by norm_num,
      Nat.prime_two.factorization_pow_mul_apply 1 (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
    simp
  refine ⟨by norm_num, by decide, by norm_num, by norm_num, .inr ⟨0, ?_, ?_⟩⟩ <;> rw [h]
  · norm_num
  · decide

/-- Nothing is a strong liar for `1`. -/
example (a : ℕ) : ¬ StrongLiar 1 a := fun h ↦ (lt_irrefl 1 h.1).elim

/-- The composite `2047 = 23 * 89` passes the strong test to base `2`: `2046 = 2 * 1023` and
`2 ^ 1023 = (2 ^ 11) ^ 93 = 1` in `ZMod 2047`. -/
example : ¬ Nat.Prime 2047 ∧ StrongLiar 2047 2 := by
  have h : (2047 - 1).factorization 2 = 1 := by
    rw [show 2047 - 1 = 2 ^ 1 * 1023 by norm_num,
      Nat.prime_two.factorization_pow_mul_apply 1 (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
    simp
  refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, .inl ?_⟩
  rw [h]
  decide

end Computational

end TauCeti
