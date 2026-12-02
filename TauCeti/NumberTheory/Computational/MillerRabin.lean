/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import TauCeti.Algebra.Ring.SqEqOne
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
there is one, is a square root of `1` other than `1`, hence `-1`
(`TauCeti.pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one`).

## Main definitions

* `TauCeti.Computational.StrongLiar n a`: `a` is a strong Miller–Rabin liar for `n`.

## Main results

* `TauCeti.Computational.strongLiar_iff`: the definition, with the odd part written
  `ordCompl[2] (n - 1)`; `strongLiar_of_pow_eq_one` and `strongLiar_of_pow_eq_neg_one` introduce
  it, and `StrongLiar.one_lt`, `StrongLiar.odd`, `StrongLiar.pos`, `StrongLiar.lt` read off its
  side conditions.
* `TauCeti.Computational.StrongLiar.coprime`: a strong liar is coprime to `n`.
* `TauCeti.Computational.strongLiar_one`: the base `1` passes for every odd `n > 1`.
* `TauCeti.Computational.strongLiar_of_prime`: if `n` is an odd prime, every base `0 < a < n`
  is a strong liar.

The file ends with computed checks: `3` is a strong liar for `7`, nothing is a strong liar for
`1`, and the composite `2047 = 23 * 89` passes the strong test to base `2`.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., §10.2,
  pp. 308–310, and Theorem 10.3 (the prime case), p. 309.
-/

public section

open scoped Nat

namespace TauCeti.Computational

/-- **Strong Miller–Rabin liar** (Shoup, §10.2): `n > 1` is odd, `0 < a < n`, and with
`n − 1 = 2 ^ h * t`, `t` odd, either `a ^ t = 1` or `a ^ (t * 2 ^ j) = −1` in `ZMod n` for some
`j < h`. -/
def StrongLiar (n a : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ 0 < a ∧ a < n ∧
    ((a : ZMod n) ^ ((n - 1) / 2 ^ (n - 1).factorization 2) = 1 ∨
      ∃ j < (n - 1).factorization 2,
        (a : ZMod n) ^ ((n - 1) / 2 ^ (n - 1).factorization 2 * 2 ^ j) = -1)

/-- `StrongLiar n a`, with the odd part of `n - 1` written `ordCompl[2] (n - 1)`. -/
theorem strongLiar_iff {n a : ℕ} :
    StrongLiar n a ↔ 1 < n ∧ Odd n ∧ 0 < a ∧ a < n ∧
      ((a : ZMod n) ^ ordCompl[2] (n - 1) = 1 ∨
        ∃ j < (n - 1).factorization 2, (a : ZMod n) ^ (ordCompl[2] (n - 1) * 2 ^ j) = -1) :=
  Iff.rfl

/-- A base whose power by the odd part of `n - 1` is `1` is a strong liar. -/
theorem strongLiar_of_pow_eq_one {n a : ℕ} (hn : 1 < n) (hodd : Odd n) (ha : 0 < a)
    (han : a < n) (h : (a : ZMod n) ^ ordCompl[2] (n - 1) = 1) : StrongLiar n a :=
  strongLiar_iff.2 ⟨hn, hodd, ha, han, .inl h⟩

/-- A base with `a ^ (ordCompl[2] (n - 1) * 2 ^ j) = -1` for some `j < (n - 1).factorization 2`
is a strong liar. -/
theorem strongLiar_of_pow_eq_neg_one {n a j : ℕ} (hn : 1 < n) (hodd : Odd n) (ha : 0 < a)
    (han : a < n) (hj : j < (n - 1).factorization 2)
    (h : (a : ZMod n) ^ (ordCompl[2] (n - 1) * 2 ^ j) = -1) : StrongLiar n a :=
  strongLiar_iff.2 ⟨hn, hodd, ha, han, .inr ⟨j, hj, h⟩⟩

/-- A number with a strong liar is greater than `1`. -/
theorem StrongLiar.one_lt {n a : ℕ} (h : StrongLiar n a) : 1 < n := h.1

/-- A number with a strong liar is odd. -/
theorem StrongLiar.odd {n a : ℕ} (h : StrongLiar n a) : Odd n := h.2.1

/-- A strong liar is positive. -/
theorem StrongLiar.pos {n a : ℕ} (h : StrongLiar n a) : 0 < a := h.2.2.1

/-- A strong liar for `n` is less than `n`. -/
theorem StrongLiar.lt {n a : ℕ} (h : StrongLiar n a) : a < n := h.2.2.2.1

/-- A strong liar for `n` is coprime to `n`. -/
theorem StrongLiar.coprime {n a : ℕ} (h : StrongLiar n a) : a.Coprime n := by
  obtain ⟨hn, -, -, -, h⟩ := strongLiar_iff.1 h
  have ht := Nat.ordCompl_pos 2 (Nat.sub_ne_zero_of_lt hn)
  rw [← ZMod.isUnit_iff_coprime]
  -- Some power of `a` is `1` or `-1` in `ZMod n`, so `a` is a unit there.
  rcases h with h | ⟨j, -, h⟩
  · exact IsUnit.of_pow_eq_one h ht.ne'
  · refine IsUnit.of_pow_eq_one (n := ordCompl[2] (n - 1) * 2 ^ j * 2) ?_ (by positivity)
    rw [pow_mul, h, neg_one_sq]

/-- The base `1` is a strong liar for every odd `n > 1`. -/
theorem strongLiar_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) : StrongLiar n 1 :=
  strongLiar_of_pow_eq_one hn hodd one_pos hn (by simp)

/-- If `n` is an odd prime and `0 < a < n`, then `a` is a strong liar for `n` (Shoup,
Theorem 10.3, prime case). -/
theorem strongLiar_of_prime {n a : ℕ} (hp : n.Prime) (hodd : Odd n) (ha : 0 < a) (han : a < n) :
    StrongLiar n a := by
  have := Fact.mk hp
  have ha0 : (a : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha han
  -- Fermat: `a ^ (n - 1) = 1` in the field `ZMod n`, where the square roots of `1` are `±1`.
  have hpow := ZMod.pow_card_sub_one_eq_one ha0
  rw [← Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2, mul_comm] at hpow
  exact ⟨hp.one_lt, hodd, ha, han, pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one hpow⟩

/-! ### Checks -/

/-- The exponent of `2` in `2 * m` is `1` for odd `m`; it evaluates `(n - 1).factorization 2`
in the checks below. -/
private theorem factorization_two_two_mul {m : ℕ} (hm : Odd m) : (2 * m).factorization 2 = 1 := by
  rw [show 2 * m = 2 ^ 1 * m by ring, Nat.prime_two.factorization_pow_mul_apply 1 hm.pos.ne',
    Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 hm))]
  simp

/-- `3` is a strong liar for `7`: `6 = 2 * 3` and `3 ^ 3 = -1` in `ZMod 7`. -/
example : StrongLiar 7 3 := by
  have h : (7 - 1).factorization 2 = 1 := by
    rw [show 7 - 1 = 2 * 3 by norm_num]
    exact factorization_two_two_mul (by decide)
  refine strongLiar_of_pow_eq_neg_one (j := 0) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by rw [h]; norm_num) ?_
  rw [h]
  reduce_mod_char

/-- Nothing is a strong liar for `1`. -/
example (a : ℕ) : ¬ StrongLiar 1 a := fun h ↦ (lt_irrefl 1 h.one_lt).elim

/-- The composite `2047 = 23 * 89` passes the strong test to base `2`: `2046 = 2 * 1023` and
`2 ^ 1023 = 1` in `ZMod 2047`. -/
example : ¬ Nat.Prime 2047 ∧ StrongLiar 2047 2 := by
  have h : (2047 - 1).factorization 2 = 1 := by
    rw [show 2047 - 1 = 2 * 1023 by norm_num]
    exact factorization_two_two_mul (by decide)
  refine ⟨by norm_num, strongLiar_of_pow_eq_one (by norm_num) (by decide) (by norm_num)
    (by norm_num) ?_⟩
  rw [h]
  reduce_mod_char

end TauCeti.Computational
