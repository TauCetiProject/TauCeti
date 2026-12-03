/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import TauCeti.Algebra.Ring.SqEqOne
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.Data.ZMod.ExactDivisor
import TauCeti.Data.ZMod.Units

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

Conversely, a number `n` that is not prime has at most `(n - 1) / 4` strong liars, and so a
tuple of `k` bases drawn independently and uniformly from `1, …, n - 1` passes all `k` strong
tests with probability at most `4 ^ (-k)`. Following Shoup, a strong liar of an odd composite
`n` is a unit, and we bound the units that pass:

* If `n = p ^ e` with `e ≥ 2`, every strong liar satisfies `a ^ (n - 1) = 1`. These units form a
  subgroup whose order divides `φ(n) = p ^ (e - 1) * (p - 1)` and is prime to `p`, as `p ∤ n - 1`;
  so there are at most `p - 1 ≤ (n - 1) / 4` of them.
* Otherwise let `j₀` be largest such that some unit has `a ^ (t * 2 ^ j₀) = -1`. Every strong
  liar lies in the subgroup `L` of units with `a ^ (t * 2 ^ j₀) = ±1`, and `L` has index at least
  `4` in `(ZMod n)ˣ`, because a subgroup lies strictly between them. Using the Chinese remainder
  theorem at an exact divisor of `n` (`TauCeti.Nat.IsExactDivisor.unitsEquivProd`): if some unit
  has `c ^ (n - 1) ≠ 1`, the units with `a ^ (n - 1) = 1` serve; otherwise `n` has at least
  three prime factors, as the Carmichael function `λ` satisfies `λ(p ^ 2) = p * (p - 1)` and
  `λ(q) = q - 1`, and the units whose power is `±1` modulo the product of all but one of them
  serve.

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
* `TauCeti.Computational.strongLiar_card_le`: if `n` is not prime, it has at most `(n - 1) / 4`
  strong liars.
* `TauCeti.Computational.strongLiar_pi_card_le`: if `n` is not prime, at most
  `(n - 1) ^ k / 4 ^ k` tuples of `k` bases pass all `k` strong tests.

The file ends with computed checks: `3` is a strong liar for `7`, nothing is a strong liar for
`1`, and the composite `2047 = 23 * 89` passes the strong test to base `2`.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., §10.2,
  pp. 308–310, and Theorem 10.3, pp. 309–312.
-/

public section

open scoped Nat TauCeti.ExactDivisor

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

/-! ### The Miller–Rabin bound -/

/-- The units `u` of a commutative ring with `u ^ m = 1` or `u ^ m = -1`. -/
private def powPmOne (R : Type*) [CommRing R] (m : ℕ) : Subgroup Rˣ where
  carrier := {u | u ^ m = 1 ∨ u ^ m = -1}
  mul_mem' := by
    rintro u v (hu | hu) (hv | hv) <;> simp [mul_pow, hu, hv]
  one_mem' := by simp
  inv_mem' := by
    rintro u (hu | hu) <;> simp [inv_pow, hu]

/-- The number of strong liars for `n` is at most the order of any subgroup of `(ZMod n)ˣ` that
contains every unit passing the strong test. -/
private lemma card_strongLiar_le_card {n : ℕ} (H : Subgroup (ZMod n)ˣ)
    (hH : ∀ u : (ZMod n)ˣ, (u ^ ordCompl[2] (n - 1) = 1 ∨
      ∃ j < (n - 1).factorization 2, u ^ (ordCompl[2] (n - 1) * 2 ^ j) = -1) → u ∈ H) :
    Nat.card {a // StrongLiar n a} ≤ Nat.card H := by
  refine Nat.card_le_card_of_injective
    (fun a ↦ ⟨ZMod.unitOfCoprime a a.property.coprime, hH _ ?_⟩) fun a b hab ↦ ?_
  · obtain ⟨-, -, -, -, h⟩ := strongLiar_iff.1 a.property
    rcases h with h | ⟨j, hj, h⟩
    · exact .inl (Units.ext (by simpa using h))
    · exact .inr ⟨j, hj, Units.ext (by simpa using h)⟩
  · have := congrArg Units.val (congrArg Subtype.val hab)
    simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff'] at this
    rw [Nat.mod_eq_of_lt a.property.lt, Nat.mod_eq_of_lt b.property.lt] at this
    exact Subtype.ext this

/-- For a prime `p` and `e ≥ 1`, at most `p - 1` units `u` of `ZMod (p ^ e)` satisfy
`u ^ (p ^ e - 1) = 1`: they form a subgroup of order dividing `φ(p ^ e) = p ^ (e - 1) * (p - 1)`,
and prime to `p` since no element of order `p` has `p ∣ p ^ e - 1`. -/
private lemma card_ker_powMonoidHom_le {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Nat.card (powMonoidHom (p ^ e - 1) : (ZMod (p ^ e))ˣ →* _).ker ≤ p - 1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := Fact.mk hp
  set F := (powMonoidHom (p ^ e - 1) : (ZMod (p ^ e))ˣ →* _).ker
  have hpF : ¬ p ∣ Nat.card F := by
    intro hdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have h1 : orderOf (x : (ZMod (p ^ e))ˣ) ∣ p ^ e - 1 :=
      orderOf_dvd_of_pow_eq_one (MonoidHom.mem_ker.1 x.property)
    rw [Subgroup.orderOf_coe, hx] at h1
    have h2 := Nat.dvd_sub (dvd_pow_self p (by omega : e ≠ 0)) h1
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  have hcard : Nat.card F ∣ p ^ (e - 1) * (p - 1) := by
    rw [← Nat.totient_prime_pow hp he, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card F
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
    ((((Nat.Prime.coprime_iff_not_dvd hp).2 hpF).pow_left _).symm.dvd_of_dvd_mul_left hcard)

/-- The Miller–Rabin bound for an odd prime power `p ^ e` with `e ≥ 2`: every strong liar
satisfies `a ^ (p ^ e - 1) = 1`, there are at most `p - 1` of those, and
`4 * (p - 1) ≤ p ^ e - 1`. -/
private lemma four_mul_card_strongLiar_le_of_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 2 ≤ e) : 4 * Nat.card {a // StrongLiar (p ^ e) a} ≤ p ^ e - 1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard := card_strongLiar_le_card (powMonoidHom (p ^ e - 1) : (ZMod (p ^ e))ˣ →* _).ker
    fun u hu ↦ by
      rw [MonoidHom.mem_ker, powMonoidHom_apply, ← Nat.ordProj_mul_ordCompl_eq_self (p ^ e - 1) 2,
        mul_comm]
      exact pow_mul_two_pow_eq_one hu
  refine (Nat.mul_le_mul_left 4 (hcard.trans (card_ker_powMonoidHom_le hp (by omega)))).trans ?_
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 : p * p ≤ p ^ e := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) he
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  suffices 4 * (k + 2) + 1 ≤ (k + 3) ^ e by omega
  nlinarith

/-- An `n > 1` that is not a prime power has an exact divisor `Q` with `1 < Q` and `1 < n / Q`,
namely the largest power of its least prime factor. -/
private lemma exists_isExactDivisor {n : ℕ} (hn : 1 < n) (hpp : ¬ IsPrimePow n) :
    ∃ Q, Q ∥ n ∧ 1 < Q ∧ 1 < n / Q := by
  have hp := Nat.minFac_prime hn.ne'
  have hv := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
  have hAB := Nat.ordProj_mul_ordCompl_eq_self n n.minFac
  refine ⟨_, Nat.isExactDivisor_primePow, Nat.one_lt_pow hv.ne' hp.one_lt,
    Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [h, mul_zero] at hAB; omega
  · exact hpp (isPrimePow_of_minFac_pow_factorization_eq (by rwa [h, mul_one] at hAB) hn.ne')

open ArithmeticFunction in
/-- If the Carmichael function `λ` has `λ(n) ∣ n - 1`, an odd `n > 1` is squarefree:
`p ^ 2 ∣ n` would give `p ∣ λ(p ^ 2) ∣ n - 1`. -/
private lemma not_sq_dvd_of_carmichael_dvd {n p : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hcar : carmichael n ∣ n - 1) (hp : p.Prime) : ¬ p ^ 2 ∣ n := fun hp2 ↦ by
  have hpn : p ∣ n := (dvd_pow_self p two_ne_zero).trans hp2
  have hp2' : p ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpn)
  have h := (carmichael_dvd hp2).trans hcar
  rw [carmichael_pow_of_prime_ne_two 2 hp hp2', Nat.totient_prime_pow hp two_pos] at h
  have h2 := Nat.dvd_sub hpn ((dvd_mul_right p (p - 1)).trans (by simpa using h))
  rw [Nat.sub_sub_self hn.le] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

open ArithmeticFunction in
/-- If every unit of `ZMod n` satisfies `u ^ (n - 1) = 1`, then an odd `n > 1` that is not a
prime power has an exact divisor `Q > 1` such that `n / Q` has an exact divisor `R > 1` with
`n / Q / R > 1`. Indeed `n` is squarefree, and it is not the product `p * q` of two primes
`p < q`, since `q - 1 = λ(q) ∣ n - 1 = p * (q - 1) + (p - 1)` would give `q - 1 ∣ p - 1`. -/
private lemma exists_isExactDivisor_isExactDivisor {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hpp : ¬ IsPrimePow n) (hall : ∀ u : (ZMod n)ˣ, u ^ (n - 1) = 1) :
    ∃ Q, Q ∥ n ∧ 1 < Q ∧ ∃ R, R ∥ n / Q ∧ 1 < R ∧ 1 < n / Q / R := by
  have hn0 : n ≠ 0 := by omega
  have hcar : carmichael n ∣ n - 1 := by
    rw [carmichael_eq_exponent hn0]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one hall
  have hsq := fun p ↦ not_sq_dvd_of_carmichael_dvd (p := p) hn hodd hcar
  obtain ⟨p, hp, hpmin, B, rfl⟩ : ∃ p, p.Prime ∧ (∀ q, q.Prime → q ∣ n → p ≤ q) ∧ ∃ B, n = p * B :=
    ⟨n.minFac, Nat.minFac_prime hn.ne', fun q hq hqn ↦ Nat.minFac_le_of_dvd hq.two_le hqn,
      Nat.minFac_dvd n⟩
  have hpB : ¬ p ∣ B := fun h ↦ hsq p hp (by rw [pow_two]; exact mul_dvd_mul_left p h)
  have hB1 : B ≠ 1 := fun h ↦ hpp (by rw [h, mul_one]; exact hp.isPrimePow)
  obtain ⟨q, hq, C, rfl⟩ : ∃ q, q.Prime ∧ ∃ C, B = q * C :=
    ⟨B.minFac, Nat.minFac_prime hB1, Nat.minFac_dvd B⟩
  have hqC : ¬ q ∣ C := fun h ↦ hsq q hq
    (by rw [pow_two]; exact Dvd.dvd.mul_left (mul_dvd_mul_left q h) p)
  have hqn : q ∣ p * (q * C) := Dvd.intro (p * C) (by ring)
  have hC1 : C ≠ 1 := by
    rintro rfl
    have hpq : p < q := lt_of_le_of_ne (hpmin q hq hqn) fun h ↦ hpB (by simp [h])
    have h := (carmichael_dvd hqn).trans hcar
    rw [carmichael_of_prime hq, mul_one,
      show p * q - 1 = p * (q - 1) + (p - 1) by
        have := hp.one_lt; have := hq.one_lt; rw [Nat.mul_sub, mul_one]
        have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
        omega] at h
    have := Nat.le_of_dvd (by have := hp.one_lt; omega)
      ((Nat.dvd_add_right (dvd_mul_left _ _)).1 h)
    omega
  have hC0 : C ≠ 0 := by rintro rfl; simp at hn0
  have hpq : p * (q * C) / p = q * C := Nat.mul_div_cancel_left _ hp.pos
  have hqC' : q * C / q = C := Nat.mul_div_cancel_left _ hq.pos
  refine ⟨p, ⟨dvd_mul_right _ _, by rw [hpq]; exact hp.coprime_iff_not_dvd.2 hpB⟩, hp.one_lt, q,
    ?_, hq.one_lt, by rw [hpq, hqC']; omega⟩
  rw [hpq]
  exact ⟨dvd_mul_right _ _, by rw [hqC']; exact hq.coprime_iff_not_dvd.2 hqC⟩

/-- For odd `n`, a unit of `ZMod n` whose `m`-th power reduces to `-1` modulo a divisor `d₁ > 1`
and to `1` modulo a divisor `d₂ > 1` does not have `m`-th power `±1`. -/
private lemma not_mem_powPmOne {n d₁ d₂ m : ℕ} (hodd : Odd n) (h₁ : d₁ ∣ n) (h₂ : d₂ ∣ n)
    (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) {x : (ZMod n)ˣ} (hx₁ : ZMod.unitsMap h₁ x ^ m = -1)
    (hx₂ : ZMod.unitsMap h₂ x ^ m = 1) : x ∉ powPmOne (ZMod n) m := by
  -- In `ZMod d` for an odd `d > 1`, `-1 ≠ 1`.
  have key : ∀ {d : ℕ}, d ∣ n → 1 < d → (-1 : (ZMod d)ˣ) ≠ 1 := fun {d} hd hd1 h ↦ by
    have := Nat.odd_iff.1 (hodd.of_dvd_nat hd)
    have : Fact (2 < d) := ⟨by omega⟩
    exact ZMod.neg_one_ne_one (by simpa using congrArg Units.val h)
  rintro (h | h)
  · have := congrArg (ZMod.unitsMap h₁) h
    rw [map_pow, hx₁, map_one] at this
    exact key h₁ hd₁ this
  · have := congrArg (ZMod.unitsMap h₂) h
    rw [map_pow, hx₂, ZMod.unitsMap_neg, map_one] at this
    exact key h₂ hd₂ this.symm

/-- The subgroup strictly between `(ZMod n)ˣ` and the units with `m`-th power `±1` when every
unit of `ZMod n` satisfies `u ^ (n - 1) = 1`: split `n` as `Q * (R * S)`, and take the units
whose `m`-th power is `±1` modulo `R * S`. -/
private lemma exists_subgroup_between_of_forall {n m : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hpp : ¬ IsPrimePow n) (hall : ∀ u : (ZMod n)ˣ, u ^ (n - 1) = 1) {a : (ZMod n)ˣ}
    (ha : a ^ m = -1) :
    ∃ K : Subgroup (ZMod n)ˣ, powPmOne (ZMod n) m ≤ K ∧ ¬ K ≤ powPmOne (ZMod n) m ∧ K ≠ ⊤ := by
  have hneg : ∀ {d : ℕ} (hd : d ∣ n), ZMod.unitsMap hd a ^ m = -1 := fun hd ↦ by
    rw [← map_pow, ha, ZMod.unitsMap_neg, map_one]
  obtain ⟨Q, hQ, hQ1, R, hR, hR1, hS1⟩ := exists_isExactDivisor_isExactDivisor hn hodd hpp hall
  have hM : n / Q ∣ n := Nat.div_dvd_of_dvd hQ.dvd
  set z := hR.unitsEquivProd.symm (ZMod.unitsMap hR.dvd (ZMod.unitsMap hM a), 1)
  set x := hQ.unitsEquivProd.symm (ZMod.unitsMap hQ.dvd a, 1)
  set y := hQ.unitsEquivProd.symm (1, z)
  refine ⟨(powPmOne (ZMod (n / Q)) m).comap (ZMod.unitsMap hM), ?_, fun hK ↦ ?_, fun hK ↦ ?_⟩
  · rintro u (hu | hu)
    · exact .inl (by rw [← map_pow, hu, map_one])
    · exact .inr (by rw [← map_pow, hu, ZMod.unitsMap_neg, map_one])
  · -- `x` is `a` modulo `Q` and `1` modulo `n / Q`.
    have hx : ZMod.unitsMap hM x = 1 := by
      rw [← hQ.unitsEquivProd_apply_snd, MulEquiv.apply_symm_apply]
    refine not_mem_powPmOne hodd hQ.dvd hM hQ1 (hS1.trans_le (Nat.div_le_self _ _)) (x := x) ?_
      (by rw [hx, one_pow]) (hK (.inl (by rw [hx, one_pow])))
    rw [← hQ.unitsEquivProd_apply_fst, MulEquiv.apply_symm_apply, hneg]
  · -- `y` is `1` modulo `Q`, `a` modulo `R` and `1` modulo `n / Q / R`.
    have hy : y ∈ (powPmOne (ZMod (n / Q)) m).comap (ZMod.unitsMap hM) := hK ▸ Subgroup.mem_top y
    rw [Subgroup.mem_comap, ← hQ.unitsEquivProd_apply_snd, MulEquiv.apply_symm_apply] at hy
    refine not_mem_powPmOne (hodd.of_dvd_nat hM) hR.dvd (Nat.div_dvd_of_dvd hR.dvd) hR1 hS1
      (x := z) ?_ ?_ hy
    · rw [← hR.unitsEquivProd_apply_fst, MulEquiv.apply_symm_apply, ← map_pow, hneg,
        ZMod.unitsMap_neg, map_one]
    · rw [← hR.unitsEquivProd_apply_snd, MulEquiv.apply_symm_apply, one_pow]

/-- The subgroup strictly between `(ZMod n)ˣ` and the units with `m`-th power `±1` when some unit
`c` has `c ^ (n - 1) ≠ 1`: the units `u` with `u ^ (n - 1) = 1`. -/
private lemma exists_subgroup_between_of_exists {n m : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hpp : ¬ IsPrimePow n) (hm : 2 * m ∣ n - 1) {c : (ZMod n)ˣ} (hc : c ^ (n - 1) ≠ 1)
    {a : (ZMod n)ˣ} (ha : a ^ m = -1) :
    ∃ K : Subgroup (ZMod n)ˣ, powPmOne (ZMod n) m ≤ K ∧ ¬ K ≤ powPmOne (ZMod n) m ∧ K ≠ ⊤ := by
  have hneg : ∀ {d : ℕ} (hd : d ∣ n), ZMod.unitsMap hd a ^ m = -1 := fun hd ↦ by
    rw [← map_pow, ha, ZMod.unitsMap_neg, map_one]
  obtain ⟨Q, hQ, hQ1, hM1⟩ := exists_isExactDivisor hn hpp
  have hH : ∀ u : (ZMod n)ˣ, u ∈ powPmOne (ZMod n) m → u ^ (n - 1) = 1 := by
    obtain ⟨k, hk⟩ := hm
    rintro u (hu | hu) <;> simp [hk, mul_comm 2 m, pow_mul, hu]
  set x := hQ.unitsEquivProd.symm (ZMod.unitsMap hQ.dvd a, 1)
  refine ⟨(powMonoidHom (n - 1)).ker, fun u hu ↦ MonoidHom.mem_ker.2 (hH u hu),
    fun hK ↦ ?_, fun hK ↦ hc (MonoidHom.mem_ker.1 (by rw [hK]; exact Subgroup.mem_top c))⟩
  have hxQ : ZMod.unitsMap hQ.dvd x = ZMod.unitsMap hQ.dvd a := by
    rw [← hQ.unitsEquivProd_apply_fst, MulEquiv.apply_symm_apply]
  have hxM : ZMod.unitsMap (Nat.div_dvd_of_dvd hQ.dvd) x = 1 := by
    rw [← hQ.unitsEquivProd_apply_snd, MulEquiv.apply_symm_apply]
  refine not_mem_powPmOne hodd hQ.dvd (Nat.div_dvd_of_dvd hQ.dvd) hQ1 hM1 (x := x)
    (by rw [hxQ, hneg]) (by rw [hxM, one_pow]) (hK (MonoidHom.mem_ker.2 ?_))
  -- `x ^ (n - 1) = 1`, by the Chinese remainder theorem.
  refine hQ.unitsEquivProd.injective (Prod.ext ?_ ?_)
  · rw [powMonoidHom_apply, hQ.unitsEquivProd_apply_fst, hQ.unitsEquivProd_apply_fst, map_pow,
      hxQ, ← map_pow, hH a (.inr ha), map_one]
  · rw [powMonoidHom_apply, hQ.unitsEquivProd_apply_snd, hQ.unitsEquivProd_apply_snd, map_pow,
      hxM, one_pow, map_one]

/-- For an odd `n > 1` write `n - 1 = t * 2 ^ h` with `t` odd, and let `j₀ < h` be largest such
that some unit has `u ^ (t * 2 ^ j₀) = -1` (`j = 0` qualifies, with `u = -1`). Then
`m = t * 2 ^ j₀` has `2 * m ∣ n - 1`, some unit has `m`-th power `-1`, and every unit passing the
strong test has `m`-th power `±1`. -/
private lemma exists_powPmOne {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ∃ m, 2 * m ∣ n - 1 ∧ (∃ a : (ZMod n)ˣ, a ^ m = -1) ∧
      ∀ u : (ZMod n)ˣ, (u ^ ordCompl[2] (n - 1) = 1 ∨
        ∃ j < (n - 1).factorization 2, u ^ (ordCompl[2] (n - 1) * 2 ^ j) = -1) →
          u ∈ powPmOne (ZMod n) m := by
  classical
  set h := (n - 1).factorization 2
  set t := ordCompl[2] (n - 1)
  have hn1 : n - 1 ≠ 0 := by omega
  have ht : Odd t := Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two hn1)
  have hh : 0 < h :=
    Nat.prime_two.factorization_pos_of_dvd hn1 (even_iff_two_dvd.1 (Nat.Odd.sub_odd hodd odd_one))
  have hP0 : ∃ u : (ZMod n)ˣ, u ^ (t * 2 ^ 0) = -1 := ⟨-1, by simp [ht.neg_one_pow]⟩
  set j₀ := Nat.findGreatest (fun j ↦ ∃ u : (ZMod n)ˣ, u ^ (t * 2 ^ j) = -1) (h - 1)
  have hj₀ : j₀ < h := (Nat.findGreatest_le _).trans_lt (by omega)
  refine ⟨t * 2 ^ j₀, ?_, Nat.findGreatest_spec
    (P := fun j ↦ ∃ u : (ZMod n)ˣ, u ^ (t * 2 ^ j) = -1) (Nat.zero_le (h - 1)) hP0, ?_⟩
  · rw [← Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2, mul_comm (2 ^ _), mul_left_comm,
      ← pow_succ']
    exact mul_dvd_mul_left t (pow_dvd_pow 2 hj₀)
  rintro u (hu | ⟨j, hj, hu⟩)
  · exact .inl (by rw [pow_mul, hu, one_pow])
  · have hj : j ≤ j₀ := Nat.le_findGreatest (by omega) ⟨u, hu⟩
    have : u ^ (t * 2 ^ j₀) = (-1) ^ 2 ^ (j₀ - j) := by
      rw [← hu, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
    rcases neg_one_pow_eq_or (ZMod n)ˣ (2 ^ (j₀ - j)) with h' | h'
    exacts [.inl (this.trans h'), .inr (this.trans h')]

/-- The Miller–Rabin bound for an odd `n > 1` that is not a prime power: every strong liar lies
in the subgroup `H` of units with `m`-th power `±1` of `exists_powPmOne`, and a subgroup strictly
between `H` and `(ZMod n)ˣ` makes the index of `H` at least `2 * 2`. -/
private lemma four_mul_card_strongLiar_le_of_not_isPrimePow {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hpp : ¬ IsPrimePow n) : 4 * Nat.card {a // StrongLiar n a} ≤ n - 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, ⟨a, ha⟩, hH⟩ := exists_powPmOne hn hodd
  set H := powPmOne (ZMod n) m
  obtain ⟨K, hHK, hKH, hK⟩ : ∃ K, H ≤ K ∧ ¬ K ≤ H ∧ K ≠ ⊤ := by
    by_cases hall : ∀ u : (ZMod n)ˣ, u ^ (n - 1) = 1
    · exact exists_subgroup_between_of_forall hn hodd hpp hall ha
    · obtain ⟨c, hc⟩ := not_forall.1 hall
      exact exists_subgroup_between_of_exists hn hodd hpp hm hc ha
  have hidx : 4 ≤ H.index := by
    have h1 := Subgroup.relIndex_mul_index hHK
    have h2 : H.relIndex K ≠ 1 := mt Subgroup.relIndex_eq_one.1 hKH
    have h3 := Subgroup.one_lt_index_of_ne_top hK
    have h4 : H.relIndex K ≠ 0 := left_ne_zero_of_mul (h1 ▸ Subgroup.index_ne_zero_of_finite)
    rw [← h1]
    exact Nat.mul_le_mul (by omega : 2 ≤ _) (by omega : 2 ≤ _)
  have hG : Nat.card (ZMod n)ˣ ≤ n - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact Nat.le_sub_one_of_lt (Nat.totient_lt n hn)
  calc 4 * Nat.card {a // StrongLiar n a}
      ≤ 4 * Nat.card H := Nat.mul_le_mul_left 4 (card_strongLiar_le_card H hH)
    _ ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hidx
    _ = Nat.card (ZMod n)ˣ := by rw [mul_comm, Subgroup.card_mul_index]
    _ ≤ n - 1 := hG

/-- **The Miller–Rabin bound** (Shoup, Theorem 10.3): a number `n` that is not prime has at most
`(n - 1) / 4` strong liars, that is, `4` times their number is at most `n - 1`. An odd
composite `n` passes the strong test for at most a quarter of the bases `0 < a < n`; other
non-primes have no strong liars at all. -/
theorem strongLiar_card_le {n : ℕ} (hn : ¬ n.Prime) :
    4 * Nat.card {a : ℕ // StrongLiar n a} ≤ n - 1 := by
  by_cases hno : 1 < n ∧ Odd n
  swap
  · have : IsEmpty {a // StrongLiar n a} := ⟨fun a ↦ hno ⟨a.property.one_lt, a.property.odd⟩⟩
    simp
  obtain ⟨hn1, hodd⟩ := hno
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.2 hodd (by simp [Nat.even_pow, he.ne'])
    have he2 : 2 ≤ e := by
      by_contra
      obtain rfl : e = 1 := by omega
      exact hn (by simpa using hp)
    exact four_mul_card_strongLiar_le_of_prime_pow hp hp2 he2
  · exact four_mul_card_strongLiar_le_of_not_isPrimePow hn1 hodd hpp

/-- **The error bound for `k` independent Miller–Rabin rounds**: if `n` is not prime, at most
`(n - 1) ^ k / 4 ^ k` of the `(n - 1) ^ k` tuples of bases `0 < a < n` pass all `k` strong tests,
that is, `4 ^ k` times their number is at most `(n - 1) ^ k`. -/
theorem strongLiar_pi_card_le {n : ℕ} (k : ℕ) (hn : ¬ n.Prime) :
    4 ^ k * Nat.card {f : Fin k → ℕ // ∀ i, StrongLiar n (f i)} ≤ (n - 1) ^ k := by
  rw [Nat.card_congr Equiv.subtypePiEquivPi, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k),
    Fintype.card_fin, ← mul_pow]
  exact Nat.pow_le_pow_left (strongLiar_card_le hn) k

/-! ### Checks -/

/-- `3` is a strong liar for `7`: `6 = 2 * 3` and `3 ^ 3 = -1` in `ZMod 7`. -/
example : StrongLiar 7 3 := by
  have h : (7 - 1).factorization 2 = 1 := by
    rw [show 7 - 1 = 2 ^ 1 * 3 by norm_num]
    exact Nat.prime_two.factorization_pow_mul_of_not_dvd 1 (by decide)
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
    rw [show 2047 - 1 = 2 ^ 1 * 1023 by norm_num]
    exact Nat.prime_two.factorization_pow_mul_of_not_dvd 1 (by decide)
  refine ⟨by norm_num, strongLiar_of_pow_eq_one (by norm_num) (by decide) (by norm_num)
    (by norm_num) ?_⟩
  rw [h]
  reduce_mod_char

end TauCeti.Computational
