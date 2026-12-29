/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Factorization

/-!
# Natural casts and `p`-power maps in exponential characteristic `p`

In an additive monoid with one of exponential characteristic `p`, the natural-number cast of
`p ^ n` vanishes whenever `1 < p ^ n`, and `1 < p` as soon as `p ≠ 1`. In an additive monoid with
one in which `1 ≠ 0` some prime, `2` or `3`, has a nonzero cast; this is how one picks a prime `ℓ`
different from the characteristic of a field. In a nontrivial ring only the characteristic can
vanish among the primes, so there are arbitrarily large primes with nonzero cast. A natural number
prime to the characteristic of a nontrivial ring is nonzero, and so is `4` when the ring has no
zero divisors and characteristic other than `2`; conversely, when the characteristic
is prime, a natural number with nonzero cast is prime to it; and when the characteristic is `0` or
exceeds `m`, every `n` with `0 < n ≤ m` has nonzero cast. In a nontrivial ring without zero
divisors the characteristic `p` is prime or zero, so `p ^ k ∣ n` exactly when
`k ≤ n.factorization p` for `n ≠ 0`. A ring map from a ring of prime
characteristic `p` to a nontrivial ring shows that the target has characteristic `p` as well, so the
iterated Frobenius `x ↦ x ^ p ^ k` of a commutative semiring receiving a ring map from a semiring of
exponential characteristic `p` is additive, although the target itself may be the zero ring. In
characteristic a prime `p`, the binomial coefficient `(p - 1).choose k` is `(-1) ^ k` for
`k ≤ p - 1`. In exponential characteristic `q`, for `n ≠ 0` some binomial coefficient
`n.choose (q ^ e)` with `q ^ e ≤ n` is nonzero. In characteristic `p`, the natural-number
representative of the inverse of `m` modulo `p` inverts the cast of `m` when `m` is prime to `p`, so
in a semiring of characteristic `p` every natural number prime to `p` (and `m!` for `m < p` when `p`
is prime) is a unit; Mathlib's `CharP.isUnit_natCast_iff` states this for rings.

In a ring of exponential characteristic `p`, raising to the power `q = p ^ n` commutes with
negation. Mathlib records the special case `(-1) ^ q = -1` (`neg_one_pow_expChar_pow`) and the
additive laws `add_pow_expChar_pow` and `sub_pow_expChar_pow`; this file adds the general negation
law.

Without any characteristic assumption, the `p`-th power map for a prime `p` is still additive
along `p`-torsion: if `p w = 0`, then `(y + w) ^ p = y ^ p + w ^ p` and
`(y - w) ^ p = y ^ p - w ^ p`. It is also additive modulo `p`: `p` divides
`(∑ i, f i) ^ p - ∑ i, f i ^ p` for every finite family. Consequently a natural number prime to
`p` can be divided out of a `p`-th power modulo any divisor of `p`.

## Main results

* `TauCeti.nontrivial_of_expChar`: an additive monoid with one which has an exponential
  characteristic is nontrivial.
* `TauCeti.one_lt_expChar_of_ne_one`: an exponential characteristic other than one exceeds one.
* `TauCeti.natCast_pow_expChar_eq_zero`: the natural-number cast of `p ^ n` vanishes when
  `1 < p ^ n`.
* `TauCeti.exists_prime_natCast_ne_zero`: if `1 ≠ 0`, some prime has nonzero cast.
* `TauCeti.exists_prime_lt_natCast_ne_zero`: in a nontrivial ring, arbitrarily large primes have
  nonzero cast.
* `TauCeti.ne_zero_of_coprime_ringChar`: a natural number prime to the characteristic of a
  nontrivial ring is nonzero.
* `TauCeti.four_ne_zero_of_ringChar_ne_two`: `4 ≠ 0` in a nontrivial ring without zero divisors
  whose characteristic is not `2`.
* `TauCeti.coprime_ringChar_of_natCast_ne_zero`: when the characteristic is prime, a natural
  number with nonzero cast is prime to it.
* `TauCeti.natCast_ne_zero_of_le_of_ringChar`: if `ringChar R = 0` or `m < ringChar R`, then
  `(n : R) ≠ 0` for `0 < n ≤ m`.
* `TauCeti.ringChar_pow_dvd_iff_le_factorization`: in a nontrivial ring without zero divisors,
  `ringChar R ^ k ∣ n ↔ k ≤ n.factorization (ringChar R)` for `n ≠ 0`.
* `TauCeti.subsingleton_or_charP_of_natCast_eq_zero`: a ring in which a prime `p` vanishes is the
  zero ring or has characteristic `p`.
* `TauCeti.charP_of_ringHom_of_prime`: a nontrivial ring receiving a ring map from a ring of prime
  characteristic `p` has characteristic `p`.
* `TauCeti.sum_pow_expChar_pow_of_ringHom`: `(∑ i ∈ s, f i) ^ p ^ k = ∑ i ∈ s, f i ^ p ^ k` in a
  commutative semiring receiving a ring map from a semiring of exponential characteristic `p`.
* `TauCeti.natCast_choose_sub_one_eq_neg_one_pow`: `(p - 1).choose k = (-1) ^ k` in
  characteristic `p`.
* `TauCeti.exists_natCast_choose_pow_ne_zero`: for `n ≠ 0`, some `n.choose (q ^ e)` with `q ^ e ≤ n`
  is nonzero in exponential characteristic `q`.
* `TauCeti.natCast_mul_natCast_val_inv_eq_one`: `m * (m⁻¹ : ZMod p).val = 1` in characteristic
  `p` when `m` is prime to `p`.
* `TauCeti.isUnit_natCast_of_coprime`: `(m : R)` is a unit in characteristic `p` when `m` is
  prime to `p`.
* `TauCeti.isUnit_natCast_of_not_dvd`: in a semiring of characteristic a prime `p`, a natural
  number prime to `p` is a unit.
* `TauCeti.isUnit_natCast_factorial_of_lt`: `(m ! : R)` is a unit in prime characteristic `p`
  for `m < p`.
* `TauCeti.neg_pow_expChar_pow`: `(-x) ^ p ^ n = -x ^ p ^ n`.
* `TauCeti.add_pow_eq_pow_add_pow_of_natCast_mul_eq_zero`,
  `TauCeti.sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero`: `(y ± w) ^ p = y ^ p ± w ^ p` for a
  prime `p` with `p w = 0`.
* `TauCeti.natCast_dvd_sum_pow_sub_sum_pow`: `p ∣ (∑ i, f i) ^ p - ∑ i, f i ^ p` for a prime `p`.
* `TauCeti.exists_dvd_sub_pow_of_dvd_natCast_mul_sub_pow`: for `π ∣ p` and `m` prime to `p`, if
  `m x` is a `p`-th power modulo `π`, then so is `x`.
* `TauCeti.natCast_pow_sub_one_eq_ite`: Fermat's little theorem in a semiring of prime
  characteristic `p`, `(n : A) ^ (p - 1) = if p ∣ n then 0 else 1`.
* `TauCeti.natCast_eq_zero_of_algebra`: if `p = 0` in `R`, then `p = 0` in every `R`-algebra.
-/

public section

namespace TauCeti

/-- An additive monoid with one which has an exponential characteristic is nontrivial. This is not
an instance, since `p` cannot be inferred. -/
theorem nontrivial_of_expChar (R : Type*) [AddMonoidWithOne R] (p : ℕ) [h : ExpChar R p] :
    Nontrivial R := by
  cases h with
  | zero => infer_instance
  | prime hp =>
    refine ⟨1, 0, fun h1 ↦ hp.one_lt.ne' (Nat.dvd_one.mp ?_)⟩
    rwa [← CharP.cast_eq_zero_iff R p, Nat.cast_one]

/-- An exponential characteristic other than one is greater than one, since it is then prime. -/
theorem one_lt_expChar_of_ne_one (R : Type*) [AddMonoidWithOne R] {p : ℕ} [ExpChar R p]
    (hp : p ≠ 1) : 1 < p :=
  ((expChar_is_prime_or_one R p).resolve_right hp).one_lt

/-- In an additive monoid with one of exponential characteristic `p`, the natural-number cast
of `p ^ n` vanishes whenever `1 < p ^ n`. -/
theorem natCast_pow_expChar_eq_zero {R : Type*} [AddMonoidWithOne R] {p n : ℕ} [ExpChar R p]
    (hq : 1 < p ^ n) : ((p ^ n : ℕ) : R) = 0 := by
  have hn : n ≠ 0 := by rintro rfl; simp at hq
  rcases ‹ExpChar R p› with _ | hp
  · simp at hq
  · exact (CharP.cast_eq_zero_iff R p (p ^ n)).2 (dvd_pow_self p hn)

/-- **Some prime has nonzero cast** in an additive monoid with one in which `1 ≠ 0`, such as a
field: if `2` vanishes, then `3 = 2 + 1` does not. -/
theorem exists_prime_natCast_ne_zero (R : Type*) [AddMonoidWithOne R] [NeZero (1 : R)] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : R) ≠ 0 := by
  by_cases h2 : ((2 : ℕ) : R) = 0
  · refine ⟨3, Nat.prime_three, fun h3 ↦ one_ne_zero (α := R) ?_⟩
    simpa only [h2, zero_add] using (Nat.cast_succ (R := R) 2).symm.trans h3
  · exact ⟨2, Nat.prime_two, h2⟩

/-- A natural number prime to the characteristic of a nontrivial ring is nonzero. -/
theorem ne_zero_of_coprime_ringChar {R : Type*} [NonAssocSemiring R] [Nontrivial R] {m : ℕ}
    (hm : m.Coprime (ringChar R)) : m ≠ 0 := by
  rintro rfl
  exact CharP.ringChar_ne_one (Nat.coprime_zero_left _ |>.1 hm)

/-- In a nontrivial ring without zero divisors whose characteristic is not `2`, `4` is nonzero. -/
theorem four_ne_zero_of_ringChar_ne_two {R : Type*} [NonAssocSemiring R] [Nontrivial R]
    [NoZeroDivisors R] (hR : ringChar R ≠ 2) : (4 : R) ≠ 0 := by
  rw [← two_add_two_eq_four, ← mul_two]
  exact mul_ne_zero (Ring.two_ne_zero hR) (Ring.two_ne_zero hR)

/-- When the characteristic of a semiring is prime, a natural number with nonzero cast is prime to
it. -/
theorem coprime_ringChar_of_natCast_ne_zero {R : Type*} [NonAssocSemiring R]
    (hp : (ringChar R).Prime) {m : ℕ} (hm : (m : R) ≠ 0) : m.Coprime (ringChar R) :=
  (hp.coprime_iff_not_dvd.2 fun h ↦ hm ((ringChar.spec R m).2 h)).symm

/-- If the characteristic of a semiring is `0` or exceeds `m`, then every `n` with `0 < n ≤ m` has
nonzero cast. -/
theorem natCast_ne_zero_of_le_of_ringChar {R : Type*} [NonAssocSemiring R] {m n : ℕ}
    (hchar : ringChar R = 0 ∨ m < ringChar R) (hn0 : n ≠ 0) (hn : n ≤ m) : (n : R) ≠ 0 := by
  rw [Ne, ringChar.spec]
  intro hdvd
  rcases hchar with h | h
  · rw [h, zero_dvd_iff] at hdvd
    exact hn0 hdvd
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    omega

/-- In a nontrivial ring without zero divisors, whose characteristic `p` is prime or zero,
`p ^ k ∣ n` exactly when `k ≤ n.factorization p`, for `n ≠ 0`. -/
theorem ringChar_pow_dvd_iff_le_factorization (R : Type*) [NonAssocSemiring R] [NoZeroDivisors R]
    [Nontrivial R] {k n : ℕ} (hn : n ≠ 0) :
    ringChar R ^ k ∣ n ↔ k ≤ n.factorization (ringChar R) := by
  rcases CharP.char_is_prime_or_zero R (ringChar R) with hp | hp
  · exact hp.pow_dvd_iff_le_factorization hn
  · rw [hp, Nat.factorization_zero_right, Nat.le_zero]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [zero_pow hk, hn, hk]

/-- A ring in which a prime `p` vanishes is either the zero ring or has characteristic `p`. -/
theorem subsingleton_or_charP_of_natCast_eq_zero {R : Type*} [NonAssocSemiring R] {p : ℕ}
    (hp : p.Prime) (h : (p : R) = 0) : Subsingleton R ∨ CharP R p :=
  (subsingleton_or_nontrivial R).imp_right fun (_ : Nontrivial R) ↦
    (CharP.charP_iff_prime_eq_zero hp).mpr h

/-- A nontrivial ring receiving a ring map from a ring of prime characteristic `p` has
characteristic `p`: the image of `p` vanishes, and only the characteristic can vanish among the
primes. -/
theorem charP_of_ringHom_of_prime {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [Nontrivial S] (f : R →+* S) (p : ℕ) [Fact p.Prime] [CharP R p] : CharP S p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
    rw [← map_natCast f, CharP.cast_eq_zero, map_zero]

/-- **The iterated Frobenius is additive along a ring map from exponential characteristic `p`.**
If a commutative semiring `A` receives a ring map from a semiring of exponential characteristic
`p`, then `(∑ i ∈ s, f i) ^ p ^ k = ∑ i ∈ s, f i ^ p ^ k` in `A`. For a prime `p` and nontrivial
`A`, the target has characteristic `p` (`TauCeti.charP_of_ringHom_of_prime`); for `p = 1` there is
nothing to prove; and the zero ring has only one element. This applies, for instance, to tensor
products of algebras over a ring of exponential characteristic `p`. -/
theorem sum_pow_expChar_pow_of_ringHom {R A ι : Type*} [NonAssocSemiring R] [CommSemiring A]
    (φ : R →+* A) {p : ℕ} [ExpChar R p] (k : ℕ) (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ p ^ k = ∑ i ∈ s, f i ^ p ^ k := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  obtain _ | ⟨hp⟩ := ‹ExpChar R p›
  · simp
  · have : Fact p.Prime := ⟨hp⟩
    have : CharP A p := charP_of_ringHom_of_prime φ p
    exact sum_pow_char_pow p k s f

/-- **Arbitrarily large primes have nonzero cast** in a nontrivial ring: a prime with zero cast is
divisible by the characteristic, so it is the characteristic. -/
theorem exists_prime_lt_natCast_ne_zero (R : Type*) [NonAssocSemiring R] [Nontrivial R] (m : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ m < ℓ ∧ (ℓ : R) ≠ 0 := by
  obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (m + ringChar R + 1)
  refine ⟨ℓ, hℓ, by omega, fun h ↦ ?_⟩
  rcases hℓ.eq_one_or_self_of_dvd _ ((ringChar.spec R ℓ).mp h) with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · omega

/-- In characteristic a prime `p`, the binomial coefficient `(p - 1).choose k` is `(-1) ^ k` for
every `k ≤ p - 1`: consecutive coefficients add up to `p.choose (k + 1)`, which vanishes. -/
theorem natCast_choose_sub_one_eq_neg_one_pow {R : Type*} [Ring R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] {k : ℕ} (hk : k ≤ p - 1) : (((p - 1).choose k : ℕ) : R) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : (((p - 1).choose (k + 1) : ℕ) : R) + ((p - 1).choose k : ℕ) = 0 := by
      have h := Nat.choose_succ_succ' (p - 1) k
      rw [Nat.sub_add_cancel hp.out.one_le] at h
      rw [← Nat.cast_add, add_comm, ← h, CharP.cast_eq_zero_iff R p]
      exact hp.out.dvd_choose_self (by omega) (by omega)
    rw [eq_neg_of_add_eq_zero_left hsum, ih (by omega), pow_succ, mul_neg_one]

/-- Let `R` have exponential characteristic `q`. For every `n ≠ 0` there is a power `q ^ e ≤ n` with
`n.choose (q ^ e) ≠ 0` in `R`; one may take the largest power of `q` dividing `n`. -/
theorem exists_natCast_choose_pow_ne_zero (R : Type*) [AddMonoidWithOne R] (q : ℕ)
    [hR : ExpChar R q] {n : ℕ} (hn : n ≠ 0) : ∃ e : ℕ, q ^ e ≤ n ∧ (n.choose (q ^ e) : R) ≠ 0 := by
  cases hR with
  | zero => exact ⟨0, by simpa using Nat.one_le_iff_ne_zero.2 hn, by simpa using hn⟩
  | prime hq =>
    exact ⟨n.factorization q, Nat.ordProj_le q hn,
      (CharP.cast_eq_zero_iff R q _).not.2 (Nat.not_dvd_choose_pow_factorization hq hn)⟩

/-- In characteristic `p`, the natural-number representative `(m⁻¹ : ZMod p).val` of the inverse
of `m` modulo `p` is a right inverse of `m` whenever `m` is prime to `p`. -/
theorem natCast_mul_natCast_val_inv_eq_one {R : Type*} [NonAssocSemiring R] (p : ℕ) [CharP R p]
    {m : ℕ} (hm : m.Coprime p) : (m : R) * ((m⁻¹ : ZMod p).val : R) = 1 := by
  rw [← Nat.cast_mul, ← Nat.cast_one]
  exact CharP.natCast_eq_natCast' R p
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact ZMod.mul_val_inv hm))

/-- In characteristic `p`, any natural number coprime to `p` casts to a unit in a semiring. -/
theorem isUnit_natCast_of_coprime {R : Type*} [Semiring R] (p : ℕ) [CharP R p] {m : ℕ}
    (hm : m.Coprime p) : IsUnit (m : R) :=
  ((Nat.cast_commute (α := R) m ((m⁻¹ : ZMod p).val)).isUnit_mul_iff.mp
    (by rw [natCast_mul_natCast_val_inv_eq_one p hm]; exact isUnit_one)).1

/-- In a semiring of characteristic a prime `p`, a natural number prime to `p` is a unit. This is
the semiring version of one direction of Mathlib's `CharP.isUnit_natCast_iff`, which needs a
ring. -/
theorem isUnit_natCast_of_not_dvd {R : Type*} [Semiring R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {n : ℕ} (hn : ¬p ∣ n) : IsUnit (n : R) :=
  isUnit_natCast_of_coprime p (hp.coprime_iff_not_dvd.2 hn).symm

open scoped Nat in
/-- In prime characteristic `p`, `(m ! : R)` is a unit in any semiring `R` for every `m < p`. -/
theorem isUnit_natCast_factorial_of_lt {R : Type*} [Semiring R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] {m : ℕ} (hmp : m < p) : IsUnit (m ! : R) :=
  isUnit_natCast_of_coprime p <| by
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd, hp.out.dvd_factorial]
    omega

variable {R : Type*} [Ring R] (p n : ℕ) [ExpChar R p]

/-- Raising to the power `q = p ^ n` commutes with negation in exponential characteristic `p`. -/
theorem neg_pow_expChar_pow (x : R) : (-x) ^ p ^ n = -x ^ p ^ n := by
  rw [neg_pow, neg_one_pow_expChar_pow, neg_one_mul]

/-- The `p`-th power map is additive along `p`-torsion: if `p w = 0` for a prime `p`, then
`(y + w) ^ p = y ^ p + w ^ p`. -/
theorem add_pow_eq_pow_add_pow_of_natCast_mul_eq_zero {R : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) {y w : R} (hw : (p : R) * w = 0) : (y + w) ^ p = y ^ p + w ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp y w
  rw [hr, mul_right_comm (p : R) y w, hw, zero_mul, zero_mul, add_zero]

/-- The `p`-th power map is additive along `p`-torsion: if `p w = 0` for a prime `p`, then
`(y - w) ^ p = y ^ p - w ^ p`. -/
theorem sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) {y w : R} (hw : (p : R) * w = 0) : (y - w) ^ p = y ^ p - w ^ p := by
  rw [eq_sub_iff_add_eq, ← add_pow_eq_pow_add_pow_of_natCast_mul_eq_zero hp hw, sub_add_cancel]

/-- For a prime `p`, the `p`-th power map is additive modulo `p` in every commutative ring:
`p` divides `(∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p`. In characteristic `p` the difference vanishes
(Mathlib's `sum_pow_char`). -/
theorem natCast_dvd_sum_pow_sub_sum_pow {R ι : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → R) : (p : R) ∣ (∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (f a) (∑ i ∈ s, f i)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr]
    exact ⟨f a * (∑ i ∈ s, f i) * r + c, by linear_combination hc⟩

/-- **Dividing out a unit modulo `p` from a `p`-th power.** Let `p` be a prime, `m` a natural
number prime to `p`, and `π` a divisor of `p` in a commutative ring. If `m x` is a `p`-th power
modulo `π`, then so is `x`: if `c` inverts `m` modulo `p`, then `x ≡ c ^ p t ^ p` modulo `π`,
because `c ^ p ≡ c` modulo `p`. -/
theorem exists_dvd_sub_pow_of_dvd_natCast_mul_sub_pow {R : Type*} [CommRing R] {p m : ℕ}
    (hp : p.Prime) (hm : ¬p ∣ m) {π x t : R} (hπ : π ∣ p) (h : π ∣ m * x - t ^ p) :
    ∃ y, π ∣ x - y ^ p := by
  set c : ℕ := ((m : ZMod p)⁻¹).val
  have h1 : (p : R) ∣ m * c - 1 := by
    have hmc := ((ZMod.natCast_eq_natCast_iff (m * c) 1 p).mp (by
      push_cast
      exact ZMod.mul_val_inv ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm)).symm.dvd
    simpa using map_dvd (Int.castRingHom R) hmc
  -- `c ^ p - c` is `(1 + ⋯ + 1) ^ p - (1 ^ p + ⋯ + 1 ^ p)` with `c` summands.
  have h2 : (p : R) ∣ (c : R) ^ p - c := by
    simpa using natCast_dvd_sum_pow_sub_sum_pow hp (Finset.range c) fun _ ↦ (1 : R)
  refine ⟨c * t, ?_⟩
  have hx : x - (c * t) ^ p =
      c * (m * x - t ^ p) - ((m * c - 1) * x + ((c : R) ^ p - c) * t ^ p) := by
    ring
  rw [hx]
  exact dvd_sub (h.mul_left _) (dvd_add ((hπ.trans h1).mul_right _) ((hπ.trans h2).mul_right _))

/-- **Fermat's little theorem** for natural numbers in a semiring of prime characteristic `p`. -/
theorem natCast_pow_sub_one_eq_ite {A : Type*} [Semiring A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
    (n : ℕ) : (n : A) ^ (p - 1) = if p ∣ n then 0 else 1 := by
  split_ifs with h
  · rw [(CharP.cast_eq_zero_iff A p n).2 h, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
  · simpa using CharP.natCast_eq_natCast' A p
      (Nat.ModEq.pow_card_sub_one_eq_one hp.out ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm)

/-- If `p = 0` in `R`, then `p = 0` in every `R`-algebra `A`. -/
theorem natCast_eq_zero_of_algebra {R : Type*} [CommSemiring R] {p : ℕ} (hp : (p : R) = 0)
    (A : Type*) [Semiring A] [Algebra R A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap R A), hp, map_zero]

end TauCeti
