/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic.Module
import TauCeti.Algebra.Ring.TruncatedBinomial
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# The prime `p` divides `(x - 1) ^ p ^ k` when `x ^ p ^ k = 1`

For commuting elements `x` and `y` of a ring and a prime `p`, the binomial theorem gives
`x ^ p ^ k = ((x - y) + y) ^ p ^ k = (x - y) ^ p ^ k + y ^ p ^ k + p * c` for some `c`, because
every binomial coefficient `(p ^ k).choose m` with `0 < m < p ^ k` is divisible by `p`. Hence
`(p : A) ∣ (x - y) ^ p ^ k` if and only if `(p : A) ∣ x ^ p ^ k - y ^ p ^ k`. Taking `y = 1`, an
element `x` with `x ^ p ^ k = 1` satisfies `(p : A) ∣ (x - 1) ^ p ^ k`; no commutativity of the
ring is needed.

This is the integral shadow of the freshman's dream `(x - y) ^ p ^ k = x ^ p ^ k - y ^ p ^ k` in
characteristic `p`. It is what makes the group-like elements `g - 1`, for `g` of `p`-power order
in a group algebra over the `p`-adic integers, topologically nilpotent.

For every prime `p`, the same divisibility gives the second-order expansion
`(1 + x) ^ p = 1 + p x + x ^ p + p x ^ 2 w`, which separates the linear and top-degree terms from
a remainder divisible by `p x ^ 2`. This is the computation of `p`-th powers of principal units in
a local field.

For a prime `p > 3` the binomial coefficients `C(p, 2)` and `C(p, 3)` are both divisible by `p`, so
the third-order expansion of `(1 + x) ^ p` gives `(1 + x) ^ p ≡ 1 + p x` modulo `c p²` whenever
`x ^ 2` is a multiple of `c p`. This is how `p`-th powers climb the congruence filtration of
`SL₂(ℤ_p)` in Serre's lifting lemma. On the filtration itself, where `x = p ^ (k + 1) y`, the
expansion `(1 + x) ^ p ≡ 1 + p x` modulo `p ^ (k + 3)` holds for `p = 3` as well, since the cubic
term `x³` is divisible by `p ^ (3k + 3)`, and for `p = 2` once `k ≥ 1`.

Conversely, once `p` is nilpotent, every unipotent element `1 + N` has `p`-power order. Applied on
the range of an idempotent power `x ^ A`, where `x ^ (q - 1)` is unipotent when `x ^ q - x` is
nilpotent, this shows that the powers `x ^ (p ^ n * (q - 1))` eventually equal `x ^ A`.

## Main results

* `Nat.Prime.dvd_sub_pow_iff_dvd_pow_sub_pow`: for commuting `x` and `y`,
  `(p : A) ∣ (x - y) ^ p ^ k ↔ (p : A) ∣ x ^ p ^ k - y ^ p ^ k`.
* `Nat.Prime.dvd_sub_one_pow_of_pow_eq_one`: `(p : A) ∣ (x - 1) ^ p ^ k` when `x ^ p ^ k = 1`.
* `Nat.Prime.isUnit_natCast_of_pow_eq_one`: if moreover `x - 1` is a unit, then so is `p`.
* `TauCeti.exists_one_add_pow_prime_eq`: for a prime `p`,
  `(1 + x) ^ p = 1 + p x + x ^ p + p x ^ 2 w` for some `w`.
* `TauCeti.exists_one_add_pow_prime_eq_of_sq_eq_nsmul`: for a prime `p > 3`, if
  `x ^ 2 = (c p) • y` then `(1 + x) ^ p = 1 + p • x + (c p²) • w` for some `w`.
* `TauCeti.exists_one_add_prime_pow_succ_nsmul_pow_eq`: for a prime `p`, unless `p = 2` and
  `k = 0`, `(1 + p ^ (k + 1) x) ^ p = 1 + p ^ (k + 2) (x + p w)` for some `w`.
* `TauCeti.exists_one_add_pow_pow_eq`: in a commutative ring with `(p : R) = 0`,
  `(1 + a) ^ p ^ j = 1 + a ^ 2 ^ j * y` for some `y`.
* `TauCeti.exists_one_add_pow_eq_one_of_natCast_eq_zero`: conversely, if `(p : A) = 0` for some `p`,
  not necessarily prime, then `(1 + N) ^ p ^ n = 1` for some `n` when `N` is nilpotent.
* `IsIdempotentElem.eventually_pow_pow_mul_sub_one_eq`: in any ring, if `x ^ A` is idempotent
  with `A ≠ 0`, and `p` and `x ^ q - x` are nilpotent with `p ≠ 0` and `q > 1`, then
  `x ^ (p ^ n * (q - 1)) = x ^ A` for all large `n`, since `x ^ (q - 1)` is a unipotent unit
  on the range of `x ^ A`.
-/

public section

variable {A : Type*} [Ring A] {p : ℕ}

/-- For commuting elements `x` and `y` of a ring and a prime `p`, `p` divides `(x - y) ^ p ^ k`
if and only if it divides `x ^ p ^ k - y ^ p ^ k`. -/
theorem Nat.Prime.dvd_sub_pow_iff_dvd_pow_sub_pow (hp : p.Prime) {x y : A} (h : Commute x y)
    (k : ℕ) : (p : A) ∣ (x - y) ^ p ^ k ↔ (p : A) ∣ x ^ p ^ k - y ^ p ^ k := by
  obtain ⟨r, hr⟩ := (h.sub_left (Commute.refl y)).exists_add_pow_prime_pow_eq hp k
  rw [sub_add_cancel] at hr
  rw [hr, add_right_comm, add_sub_cancel_right, mul_assoc, mul_assoc,
    dvd_add_left (dvd_mul_right _ _)]

/-- If `x ^ p ^ k = 1` in a ring, for a prime `p`, then `p` divides `(x - 1) ^ p ^ k`. -/
theorem Nat.Prime.dvd_sub_one_pow_of_pow_eq_one (hp : p.Prime) {x : A} {k : ℕ}
    (hx : x ^ p ^ k = 1) : (p : A) ∣ (x - 1) ^ p ^ k :=
  (hp.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.one_right x) k).2 (by simp [hx])

/-- If `x ^ p ^ k = 1` in a ring, for a prime `p`, and `x - 1` is a unit, then `p` is a unit. -/
theorem Nat.Prime.isUnit_natCast_of_pow_eq_one (hp : p.Prime) {x : A} {k : ℕ}
    (hx : x ^ p ^ k = 1) (h : IsUnit (x - 1)) : IsUnit (p : A) := by
  obtain ⟨c, hc⟩ := hp.dvd_sub_one_pow_of_pow_eq_one hx
  exact ((Nat.cast_commute p c).isUnit_mul_iff.1 (hc ▸ h.pow _)).1

namespace TauCeti

/-- **The second-order expansion of `(1 + x) ^ p`.** For a prime `p`,
`(1 + x) ^ p = 1 + p x + x ^ p + p x ^ 2 w` for some `w`: every binomial coefficient `C(p, k)` with
`0 < k < p` is divisible by `p`, and the terms with `2 ≤ k < p` carry `x ^ 2`. -/
theorem exists_one_add_pow_prime_eq {A : Type*} [Semiring A] (hp : p.Prime) (x : A) :
    ∃ w, (1 + x) ^ p = 1 + p * x + x ^ p + p * x ^ 2 * w := by
  have hsum : ∑ k ∈ (Finset.Ioo 0 p).erase 1, x ^ (k - 1) * ((p.choose k / p : ℕ) : A) =
      x * ∑ k ∈ (Finset.Ioo 0 p).erase 1, x ^ (k - 2) * ((p.choose k / p : ℕ) : A) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_Ioo] at hk
    rw [show k - 1 = k - 2 + 1 by omega, pow_succ', mul_assoc]
  refine ⟨∑ k ∈ (Finset.Ioo 0 p).erase 1, x ^ (k - 2) * ((p.choose k / p : ℕ) : A), ?_⟩
  rw [add_comm 1 x, (Commute.one_right x).add_pow_prime_eq hp,
    ← Finset.add_sum_erase _ _ (by simp [hp.one_lt] : 1 ∈ Finset.Ioo 0 p)]
  simp only [one_pow, mul_one, Nat.choose_one_right, Nat.div_self hp.pos, Nat.sub_self, pow_zero,
    Nat.cast_one]
  rw [hsum, mul_add, mul_one, sq, ← mul_assoc, ← mul_assoc]
  abel

/-- **The `p`-th power of a perturbation of `1`.** If `x ^ 2 = (c p) • y` in a ring and `p > 3`
is prime, then `(1 + x) ^ p = 1 + p • x + (c p²) • w` for some `w`: in the third-order binomial
expansion the coefficients `C(p, 2)` and `C(p, 3)` are divisible by `p`, and `x ^ 4` is divisible
by `(c p) ^ 2`. -/
theorem exists_one_add_pow_prime_eq_of_sq_eq_nsmul (hp : p.Prime) (hp3 : 3 < p) {c : ℕ}
    {x y : A} (hxy : x ^ 2 = (c * p) • y) :
    ∃ w, (1 + x) ^ p = 1 + p • x + (c * p ^ 2) • w := by
  have hv := (Commute.one_right x).add_pow_eq_sum_add_pow_mul 4 p
  rw [add_comm x, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hv
  simp only [one_pow, mul_one, ← Nat.cast_comm, Nat.choose_zero_right, Nat.choose_one_right,
    pow_zero, pow_one, Nat.cast_one] at hv
  obtain ⟨m₂, hm₂⟩ := hp.dvd_choose_self (k := 2) two_ne_zero (by omega)
  obtain ⟨m₃, hm₃⟩ := hp.dvd_choose_self (k := 3) three_ne_zero hp3
  refine ⟨m₂ • y + m₃ • (x * y) +
    c • (y * y * ∑ i ∈ Finset.Ico 4 (p + 1), (p.choose i : A) * x ^ (i - 4)), ?_⟩
  have h3 : x ^ 3 = (c * p) • (x * y) := by rw [pow_succ', hxy, mul_smul_comm]
  have h4 : x ^ 4 = ((c * p) * (c * p)) • (y * y) := by
    rw [show 4 = 2 + 2 from rfl, pow_add, hxy, smul_mul_smul_comm]
  rw [hv, hm₂, hm₃, h3, h4, hxy]
  simp only [← nsmul_eq_mul, smul_mul_assoc, smul_add, smul_smul]
  module

/-- **The `p`-th power climbs the `p`-adic filtration.** For a prime `p`, the `p`-th power of
`1 + p ^ (k + 1) x` is `1 + p ^ (k + 2) x` modulo `p ^ (k + 3)`, unless `p = 2` and `k = 0`.
For `p = 3` the cubic term `p ^ (3k + 3) x³` is still divisible by `p ^ (k + 3)`. For `p = 2` and
`k = 0` the statement fails, since `(1 + 2) ^ 2 = 9` is not of the form `1 + 4 (1 + 2 w)` in `ℤ`. -/
theorem exists_one_add_prime_pow_succ_nsmul_pow_eq (hp : p.Prime) {k : ℕ} (hpk : p ≠ 2 ∨ k ≠ 0)
    (x : A) : ∃ w, (1 + p ^ (k + 1) • x) ^ p = 1 + p ^ (k + 1 + 1) • (x + p • w) := by
  obtain rfl | rfl | hp5 : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hpk.resolve_left (absurd rfl))
    refine ⟨2 ^ j • x ^ 2, ?_⟩
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_add]
    module
  · refine ⟨3 ^ k • x ^ 2 + 3 ^ (2 * k) • x ^ 3, ?_⟩
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_add]
    module
  · have hx : (p ^ (k + 1) • x) ^ 2 = (p ^ (k + 1) * p) • (p ^ k • x ^ 2) := by
      rw [smul_pow, smul_smul]
      ring_nf
    obtain ⟨w, hw⟩ := exists_one_add_pow_prime_eq_of_sq_eq_nsmul hp (by omega) hx
    refine ⟨w, ?_⟩
    rw [hw]
    module

section Nilpotent

/-- In a commutative ring in which `p = 0`, `(1 + a) ^ p ^ j` is `1` modulo `a ^ 2 ^ j`. The
second-order expansion `(1 + b) ^ p = 1 + p * b + b ^ 2 * v` leaves only terms divisible by the
square of the increment. -/
theorem exists_one_add_pow_pow_eq {R : Type*} [CommRing R] {p : ℕ} (hp : (p : R) = 0) (a : R)
    (j : ℕ) : ∃ y : R, (1 + a) ^ p ^ j = 1 + a ^ 2 ^ j * y := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y ^ 2 * ∑ i ∈ Finset.Ico 2 (p + 1), (p.choose i : R) * (a ^ 2 ^ j * y) ^ (i - 2), ?_⟩
    rw [pow_succ, pow_mul, hy, one_add_pow_eq_one_add_mul_add_sq_mul, hp, zero_mul, add_zero]
    ring

/-- If `(p : A) = 0` in a ring `A`, where `p` need not be prime (and may be `0`), then
`(1 + N) ^ p ^ n = 1` for some `n` whenever `N` is nilpotent. For `p = 0` the conclusion is
witnessed by `n = 1`, since `(1 + N) ^ 0 = 1`. -/
theorem exists_one_add_pow_eq_one_of_natCast_eq_zero {A : Type*} [Ring A] {p : ℕ}
    (hp : (p : A) = 0) {N : A} (hN : IsNilpotent N) : ∃ n : ℕ, (1 + N) ^ p ^ n = 1 := by
  obtain ⟨m, hm⟩ := hN
  -- The identity holds in `ℤ[X] ⧸ (p)`, which maps to `A` by sending `X` to `N`.
  let I : Ideal (Polynomial ℤ) := Ideal.span {(p : Polynomial ℤ)}
  have hpI : (p : Polynomial ℤ ⧸ I) = 0 := Ideal.Quotient.natCast_singleton_self p
  obtain ⟨y, hy⟩ := exists_one_add_pow_pow_eq hpI (Ideal.Quotient.mk I Polynomial.X) m
  let Φ : (Polynomial ℤ ⧸ I) →ₐ[ℤ] A := Ideal.Quotient.liftₐ I (Polynomial.aeval N) (by
    intro f hf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    simp [hp])
  have hΦX : Φ (Ideal.Quotient.mk I Polynomial.X) = N := Polynomial.aeval_X N
  refine ⟨m, ?_⟩
  have h := congrArg Φ hy
  rw [map_pow, map_add, map_one, hΦX, map_add, map_one, map_mul, map_pow, hΦX,
    pow_eq_zero_of_le (Nat.lt_two_pow_self).le hm, zero_mul, add_zero] at h
  exact h

end Nilpotent

end TauCeti

open Filter

namespace IsIdempotentElem

variable {Q : Type*} [Ring Q]

/-- **Exponents `p ^ n * (q - 1)` reach an idempotent power.** Let `x` be an element of a ring
such that `x ^ A` is idempotent for some `A ≠ 0`, and `x ^ q - x` is nilpotent for some `q > 1`.
If `p ≠ 0` is a natural number whose image in the ring is nilpotent, then
`x ^ (p ^ n * (q - 1)) = x ^ A` for all large `n`.

In a finite ring, `x ^ A` is idempotent for `A = |Q|!`
(`TauCeti.isIdempotentElem_pow_factorial_of_card_le`). -/
theorem eventually_pow_pow_mul_sub_one_eq {x : Q} {A : ℕ} (hxA : IsIdempotentElem (x ^ A))
    (hA : A ≠ 0) {p q : ℕ} (hp : p ≠ 0) (hq : 1 < q) (hpQ : IsNilpotent (p : Q))
    (hx : IsNilpotent (x ^ q - x)) : ∀ᶠ n in atTop, x ^ (p ^ n * (q - 1)) = x ^ A := by
  obtain rfl | hp1 := eq_or_ne p 1
  · -- The image of `1` is nilpotent only in the zero ring.
    obtain ⟨j, hj⟩ := hpQ
    have : Subsingleton Q := subsingleton_of_zero_eq_one (by simpa using hj.symm)
    exact .of_forall fun _ ↦ Subsingleton.elim _ _
  -- On the range of the idempotent `x ^ A`, the element `x ^ (q - 1)` is `1 + w` with `w`
  -- nilpotent, namely `w = x ^ A * (x ^ (q - 1) - 1) = x ^ (A - 1) * (x ^ q - x)`.
  obtain ⟨w, hw_def⟩ : ∃ w, w = x ^ A * (x ^ (q - 1) - 1) := ⟨_, rfl⟩
  have hw : IsNilpotent w := by
    have hwx : w = x ^ (A - 1) * (x ^ q - x) := by
      rw [hw_def, mul_sub, mul_sub, mul_one, ← pow_add, ← pow_add, ← pow_succ,
        show A - 1 + q = A + (q - 1) by omega, Nat.sub_add_cancel (Nat.pos_of_ne_zero hA)]
    rw [hwx]
    exact Commute.isNilpotent_mul_left
      (((Commute.refl x).pow_pow _ _).sub_right ((Commute.refl x).pow_left _)) hx
  have hxw : Commute (x ^ A) (1 + w) := by
    rw [hw_def]
    exact (Commute.one_right _).add_right ((Commute.refl _).mul_right
      (((Commute.refl x).pow_pow _ _).sub_right (Commute.one_right _)))
  have hcomm : Commute (x ^ (q - 1)) (x ^ A) := (Commute.refl x).pow_pow _ _
  have hEw : x ^ (q - 1) * x ^ A = x ^ A * (1 + w) := by
    rw [hw_def, mul_add, mul_one, ← mul_assoc, hxA.eq, mul_sub, mul_one, hcomm.eq]
    abel
  -- Since `p` is nilpotent, `(1 + w) ^ p ^ n = 1` for all large `n`.
  obtain ⟨a, ha⟩ := hpQ
  obtain ⟨n₀, hn₀⟩ := TauCeti.exists_one_add_pow_eq_one_of_natCast_eq_zero (p := p ^ a)
    (by rw [Nat.cast_pow, ha]) hw
  filter_upwards [eventually_ge_atTop (a * n₀ + A)] with n hn
  have hle : A ≤ p ^ n * (q - 1) := by
    have := (Nat.lt_pow_self (n := n) (show 1 < p by omega)).le
    have := Nat.le_mul_of_pos_right (p ^ n) (show 0 < q - 1 by omega)
    omega
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp
  have h1w : (1 + w) ^ p ^ n = 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, n = a * n₀ + r := ⟨n - a * n₀, by omega⟩
    rw [pow_add, pow_mul (1 + w), pow_mul p a n₀, hn₀, one_pow]
  -- On the range of `x ^ A` the power is `(x ^ A * (1 + w)) ^ p ^ n = x ^ A`; off it, it is `0`.
  have hon : x ^ (p ^ n * (q - 1)) * x ^ A = x ^ A := by
    calc x ^ (p ^ n * (q - 1)) * x ^ A = (x ^ (q - 1)) ^ p ^ n * (x ^ A) ^ p ^ n := by
          rw [mul_comm (p ^ n), pow_mul, hxA.pow_eq hpn]
      _ = x ^ A := by
          rw [← hcomm.mul_pow, hEw, hxw.mul_pow, hxA.pow_eq hpn, h1w, mul_one]
  have hoff : x ^ (p ^ n * (q - 1)) * (1 - x ^ A) = 0 := by
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, mul_sub, mul_one, hxA.eq, sub_self,
      mul_zero]
  calc x ^ (p ^ n * (q - 1))
      = x ^ (p ^ n * (q - 1)) * x ^ A + x ^ (p ^ n * (q - 1)) * (1 - x ^ A) := by
        rw [mul_sub, mul_one, add_sub_cancel]
    _ = x ^ A := by rw [hon, hoff, add_zero]

end IsIdempotentElem
