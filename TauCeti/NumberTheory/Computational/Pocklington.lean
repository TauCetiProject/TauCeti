/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import TauCeti.NumberTheory.Computational.PrattTree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pocklington's primality criterion and Pocklington certificates

Let `F ∣ n - 1`, and suppose that for every prime `q ∣ F` there is a witness `a` with
`a ^ (n - 1) ≡ 1 [MOD n]` and `a ^ ((n - 1) / q) - 1` coprime to `n`. Then every prime divisor
`p` of `n` satisfies `F ∣ p - 1`; so if moreover `1 < n` and `n < F ^ 2`, then `n` is prime. Only
a factor `F` of `n - 1` above `√n` has to be factored, the witness may depend on `q`, and `F` need
not be coprime to `(n - 1) / F`.

For the congruence, let `q ^ (j + 1) ∣ F` and `n - 1 = q ^ (j + 1) * c`. In `ZMod p` the
element `a ^ c` satisfies `(a ^ c) ^ q ^ (j + 1) = 1`, while `(a ^ c) ^ q ^ j = a ^ ((n - 1) / q)`
is not `1` by the coprimality condition. So its order is `q ^ (j + 1)`, which divides `p - 1`.
For primality, the least prime factor `p` of a composite `n` has `p ^ 2 ≤ n < F ^ 2`, which is
impossible when `F ∣ p - 1`.

A `PocklingtonCertificate` is finite data from which the criterion can be checked: a claimed
prime `n` and a list of pairs `(c, a)` of a Pratt tree `c`, presenting a prime factor of `n - 1`,
and a witness `a` for it. Repeated trees encode multiplicity, and the product `F` of their values
is the factored part of `n - 1`; the cofactor `(n - 1) / F` may remain unfactored. The certificate
is valid when `1 < n`, `F ∣ n - 1`, `n < F ^ 2`, every tree is a valid Pratt tree and every pair
satisfies Pocklington's two conditions. By soundness of Pratt trees every prime divisor of `F`
is the value of one of the trees, so Pocklington's criterion applies.

## Main results

* `TauCeti.Computational.dvd_sub_one_of_pocklington`: every prime divisor `p` of `n` satisfies
  `F ∣ p - 1`.
* `TauCeti.Computational.pocklington_prime`: if moreover `1 < n` and `n < F ^ 2`, then `n` is
  prime.
* `TauCeti.Computational.PocklingtonCertificate.Valid.prime_value`: the value of a valid
  Pocklington certificate is prime (soundness).

The file ends with computed checks: `F = 8` and the witness `3` prove that `17` is prime, and a
certificate for `1009` leaves the factor `7` of `1008` unfactored.

## References

* L. Théry, *Primality Tests and Prime Certificate*, arXiv:2203.16341, Theorem 6.1 and the
  corrected Theorem 6.2, p. 9.
* H. C. Pocklington, *The determination of the prime or composite nature of large numbers by
  Fermat's theorem*, Proc. Cambridge Philos. Soc. 18 (1914), 29–30.
-/

public section

namespace TauCeti.Computational

/-- **Pocklington's congruence.** Let `F ∣ n - 1`, and suppose that every prime `q ∣ F` has a
witness `a` with `a ^ (n - 1) ≡ 1 [MOD n]` and `a ^ ((n - 1) / q) - 1` coprime to `n`. Then every
prime divisor `p` of `n` satisfies `F ∣ p - 1`. -/
theorem dvd_sub_one_of_pocklington {n F : ℕ} (hF : F ∣ n - 1)
    (h : ∀ q, q.Prime → q ∣ F →
      ∃ a : ℕ, a ^ (n - 1) ≡ 1 [MOD n] ∧ Nat.Coprime (a ^ ((n - 1) / q) - 1) n)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) : F ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine (Nat.dvd_iff_prime_pow_dvd_dvd (p - 1) F).2 fun q k hq hqk ↦ ?_
  obtain _ | j := k
  · simp
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha, hcop⟩ := h q hq ((dvd_pow_self q j.succ_ne_zero).trans hqk)
  obtain ⟨c, hc⟩ := hqk.trans hF
  have hdiv : (n - 1) / q = q ^ j * c := by
    rw [hc, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
  have hy : ((a : ZMod p) ^ c) ^ q ^ (j + 1) = 1 := by
    rw [← pow_mul, mul_comm, ← hc]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ p).2 (ha.of_dvd hpn)
  have hy' : ¬ ((a : ZMod p) ^ c) ^ q ^ j = 1 := by
    rw [← pow_mul, mul_comm, ← hdiv]
    intro h1
    have hmod : a ^ ((n - 1) / q) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).1 (by exact_mod_cast h1)
    exact hp.coprime_iff_not_dvd.1 (Nat.Coprime.coprime_dvd_right hpn hcop).symm hmod.symm.dvd'
  rw [← orderOf_eq_prime_pow hy' hy]
  refine ZMod.orderOf_dvd_card_sub_one fun h0 ↦ ?_
  rw [h0, zero_pow (pow_ne_zero _ hq.ne_zero)] at hy
  exact zero_ne_one hy

/-- **Pocklington's criterion.** Let `1 < n`, `F ∣ n - 1` and `n < F ^ 2`, and suppose that
every prime `q ∣ F` has a witness `a` with `a ^ (n - 1) ≡ 1 [MOD n]` and `a ^ ((n - 1) / q) - 1`
coprime to `n`. Then `n` is prime. -/
theorem pocklington_prime (n F : ℕ) (hn : 1 < n) (hF : F ∣ n - 1) (hF2 : n < F ^ 2)
    (h : ∀ q, q.Prime → q ∣ F →
      ∃ a : ℕ, a ^ (n - 1) ≡ 1 [MOD n] ∧ Nat.Coprime (a ^ ((n - 1) / q) - 1) n) :
    n.Prime := by
  by_contra hnp
  have hp := Nat.minFac_prime hn.ne'
  have hle := Nat.minFac_sq_le_self (by omega) hnp
  have hFp := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
    (dvd_sub_one_of_pocklington hF h hp (Nat.minFac_dvd n))
  have hlt : F < n.minFac := by have := hp.one_lt; omega
  have := Nat.pow_lt_pow_left hlt two_ne_zero
  omega

example : Nat.Prime 17 := by
  refine pocklington_prime 17 8 (by norm_num) (by norm_num) (by norm_num) fun q hq hq8 ↦ ?_
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num] at hq8
  obtain rfl : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hq8)
  exact ⟨3, by decide, by norm_num⟩

/-- A Pocklington certificate: a claimed prime `value` and a list `factors` of pairs `(c, a)` of
a Pratt tree `c`, presenting a prime factor of `value - 1`, and a Pocklington witness `a` for it.
Repeated trees encode multiplicity. Primality is not part of the data; it is a consequence of
`PocklingtonCertificate.Valid`. -/
structure PocklingtonCertificate where
  /-- The claimed prime. -/
  value : ℕ
  /-- The Pratt trees of the factored prime factors of `value - 1`, each with its witness. -/
  factors : List (PrattTree × ℕ)

namespace PocklingtonCertificate

/-- The factored part of `c.value - 1`: the product of the values of the Pratt trees of `c`. -/
def factoredPart (c : PocklingtonCertificate) : ℕ :=
  (c.factors.map fun e => e.1.value).prod

theorem factoredPart_def (c : PocklingtonCertificate) :
    c.factoredPart = (c.factors.map fun e => e.1.value).prod := (rfl)

@[simp] theorem factoredPart_mk (n : ℕ) (l : List (PrattTree × ℕ)) :
    (mk n l).factoredPart = (l.map fun e => e.1.value).prod := (rfl)

/-- Validity of a Pocklington certificate `c` with value `n` and factored part `F`: `1 < n`,
`F ∣ n - 1`, `n < F ^ 2`, every Pratt tree of `c` is valid, and every pair `(q, a)` of a tree
value and its witness satisfies `a ^ (n - 1) ≡ 1 [MOD n]` and `a ^ ((n - 1) / q) - 1` is coprime
to `n`. -/
structure Valid (c : PocklingtonCertificate) : Prop where
  /-- The claimed prime is greater than `1`. -/
  one_lt : 1 < c.value
  /-- The factored part divides `c.value - 1`. -/
  factoredPart_dvd : c.factoredPart ∣ c.value - 1
  /-- The factored part exceeds the square root of `c.value`. -/
  lt_factoredPart_sq : c.value < c.factoredPart ^ 2
  /-- Every Pratt tree of the certificate is valid. -/
  valid : ∀ e ∈ c.factors, e.1.Valid
  /-- Fermat's congruence for every witness. -/
  pow_modEq : ∀ e ∈ c.factors, e.2 ^ (c.value - 1) ≡ 1 [MOD c.value]
  /-- The coprimality condition for every witness and the value of its tree. -/
  coprime : ∀ e ∈ c.factors, Nat.Coprime (e.2 ^ ((c.value - 1) / e.1.value) - 1) c.value

/-- The factored part of a valid Pocklington certificate is greater than `1`. In particular a
certificate with no factors is never valid. -/
theorem Valid.one_lt_factoredPart {c : PocklingtonCertificate} (hc : c.Valid) :
    1 < c.factoredPart :=
  lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by simpa using hc.one_lt.trans hc.lt_factoredPart_sq)

/-- **Soundness of Pocklington certificates**: the value of a valid Pocklington certificate is
prime. -/
theorem Valid.prime_value {c : PocklingtonCertificate} (hc : c.Valid) : c.value.Prime := by
  refine pocklington_prime _ _ hc.one_lt hc.factoredPart_dvd hc.lt_factoredPart_sq
    fun q hq hqF => ?_
  rw [factoredPart_def] at hqF
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp <| mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (by simpa using fun e he => Nat.prime_iff.mp (hc.valid e he).prime_value) hqF
  exact ⟨e.2, hc.pow_modEq e he, hc.coprime e he⟩

/-! ### Examples -/

/-- Three copies of the leaf `two`, each with witness `3`, form a valid Pocklington certificate
for `17`: here `F = 8` and `8 ^ 2 > 17`. -/
example : (mk 17 [(.two, 3), (.two, 3), (.two, 3)]).Valid where
  one_lt := by norm_num
  factoredPart_dvd := by norm_num
  lt_factoredPart_sq := by norm_num
  valid := by simp
  pow_modEq := by simp only [List.forall_mem_cons]; decide
  coprime := by
    simp only [List.forall_mem_cons, PrattTree.value_two]
    decide

/-- A single copy of the leaf `two` does not give a valid certificate for `17`, since
`2 ^ 2 ≤ 17`. -/
example (a : ℕ) : ¬(mk 17 [(.two, a)]).Valid := fun h => by
  simpa using h.lt_factoredPart_sq

/-- A certificate with no factors is never valid. -/
example (n : ℕ) : ¬(mk n []).Valid := fun h => by
  simpa using h.one_lt_factoredPart

/-- A valid Pocklington certificate for `1009` with `F = 2 ^ 4 * 3 ^ 2 = 144`, leaving the factor
`7` of `1008` unfactored; the witness `11` serves for both primes. -/
example : (mk 1009 [(.two, 11), (.two, 11), (.two, 11), (.two, 11),
    (.node 3 2 [.two], 11), (.node 3 2 [.two], 11)]).Valid where
  one_lt := by norm_num
  factoredPart_dvd := by norm_num
  lt_factoredPart_sq := by norm_num
  valid := by
    have h3 : (PrattTree.node 3 2 [.two]).Valid :=
      .node ⟨le_rfl, two_pos, by norm_num, by simp, by decide,
        by simp only [List.mem_singleton, forall_eq, PrattTree.value_two]; decide⟩ (by simp)
    simp [h3]
  pow_modEq := by simp only [List.forall_mem_cons]; decide +kernel
  coprime := by
    simp only [List.forall_mem_cons, PrattTree.value_two, PrattTree.value_node]
    decide +kernel

end PocklingtonCertificate

end TauCeti.Computational
