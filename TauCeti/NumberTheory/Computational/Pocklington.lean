/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pocklington's primality criterion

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

## Main results

* `TauCeti.Computational.dvd_sub_one_of_pocklington`: every prime divisor `p` of `n` satisfies
  `F ∣ p - 1`.
* `TauCeti.Computational.pocklington_prime`: if moreover `1 < n` and `n < F ^ 2`, then `n` is
  prime.

The file ends with a computed check: `F = 8` and the witness `3` prove that `17` is prime.

## References

* L. Théry, *Primality Tests and Prime Certificate*, arXiv:2203.16341, Theorem 6.1 and the
  corrected Theorem 6.2, p. 9.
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

end TauCeti.Computational
