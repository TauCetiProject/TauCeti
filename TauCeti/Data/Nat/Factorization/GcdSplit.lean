/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Splitting a gcd at a base or prime

Write two natural numbers as `p ^ a * m'` and `p ^ b * n'` with `p` coprime to both `m'` and
`n'`. Their gcd then splits into the gcd of the `p`-free parts times `p` to the smaller of the
two exponents:

`gcd (p^a·m') (p^b·n') = gcd m' n' · p ^ min a b`.

`Nat.gcd_pow_mul_pow_mul` is that statement for an arbitrary base `p` and splitting, and
`Nat.gcd_eq_gcd_ordCompl_mul_pow_min` is its canonical instance, where the splitting is the one
`Nat.ordProj` and `Nat.ordCompl` perform. The canonical form is stated for every `p`: when `p` is
not prime, both factorization exponents are zero and both complements are the numbers themselves,
so it holds trivially. Passing to `p`-free parts commutes with the gcd (`Nat.ordCompl_gcd`).
Together with `TauCeti.ordCompl_lt_self_iff`, this shows that passing to the `p`-free parts
strictly shrinks the gcd exactly when `p ∈ (Nat.gcd m n).primeFactors`, which lets an induction
on the gcd terminate. Prime divisibility alone does not suffice: every prime divides
`Nat.gcd 0 0 = 0`, but `ordCompl[p] 0 = 0`, so the gcd does not shrink when `m = n = 0`.

## Main results

* `Nat.gcd_pow_mul_pow_mul`: the gcd splits at a base `p` coprime to the complementary factors.
* `Nat.gcd_eq_gcd_ordCompl_mul_pow_min`: the same for the `ordProj`/`ordCompl` splitting,
  for any `p` (trivially when `p` is not prime).
* `Nat.ordCompl_gcd`: removing the `p`-part commutes with the gcd.
* `Nat.coprime_iff_coprime_ordCompl`: coprimality to `n` splits into a condition at `p`
  and coprimality to the `p`-free part of `n`, for any `p`.
* `Nat.gcd_mul_eq_of_factorization_le`: multiplying `c` by `d` does not change `gcd n c` when
  every prime dividing `d` already divides `c` at least as often as it divides `n`.
* `Nat.gcd_mul_prime_eq_of_factorization_le`: the specialization to multiplying `c` by a prime `p`.
-/

public section

namespace Nat

/-- **The gcd splits at a coprime base.** If `p` is coprime to both `m'` and `n'`, then
`gcd (p^a·m') (p^b·n') = gcd m' n' · p ^ min a b`.

No primality or positivity is assumed: for `p = 0`, coprimality forces `m' = n' = 1`, and for
`m' = 0` or `n' = 0`, it forces `p = 1`. -/
theorem gcd_pow_mul_pow_mul {p a b m' n' : ℕ} (hm' : p.Coprime m') (hn' : p.Coprime n') :
    Nat.gcd (p ^ a * m') (p ^ b * n') = Nat.gcd m' n' * p ^ min a b := by
  have hgcd_pp : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
    rcases le_total a b with h | h
    · rw [Nat.gcd_eq_left (pow_dvd_pow p h), min_eq_left h]
    · rw [Nat.gcd_eq_right (pow_dvd_pow p h), min_eq_right h]
  rw [(hm'.pow_left a).mul_gcd, (hn'.pow_left a).symm.gcd_mul_right_cancel_right,
    (hm'.pow_left b).gcd_mul_left_cancel_right, hgcd_pp, mul_comm]

/-- **The gcd splits at a prime, canonically**: for nonzero `m` and `n` and any `p`,

`gcd m n = gcd (ordCompl[p] m) (ordCompl[p] n) · p ^ min (m.factorization p) (n.factorization p)`.

For a prime `p` the exponents are the `p`-adic valuations and the complements the `p`-free parts,
so this is the gcd of the `p`-free parts times `p` to the smaller valuation. For `p` not prime
both exponents are zero and the complements are `m` and `n` themselves, so the identity is
trivial. -/
theorem gcd_eq_gcd_ordCompl_mul_pow_min {p m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Nat.gcd m n = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) *
      p ^ min (m.factorization p) (n.factorization p) := by
  by_cases hp : p.Prime
  · conv_lhs =>
      rw [← Nat.ordProj_mul_ordCompl_eq_self m p, ← Nat.ordProj_mul_ordCompl_eq_self n p]
    exact gcd_pow_mul_pow_mul (Nat.coprime_ordCompl hp hm) (Nat.coprime_ordCompl hp hn)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Removing the `p`-part commutes with the gcd**: for any `p`, `m` and `n`,

`ordCompl[p] (gcd m n) = gcd (ordCompl[p] m) (ordCompl[p] n)`.

For `p` not prime every `ordCompl[p]` is the identity, and if `m` or `n` is `0` both sides are the
`p`-free part of the other argument (`ordCompl[p] 0 = 0`). -/
theorem ordCompl_gcd (m n p : ℕ) :
    ordCompl[p] (Nat.gcd m n) = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hp : p.Prime
  · rw [gcd_eq_gcd_ordCompl_mul_pow_min (p := p) hm hn, mul_comm,
      Nat.ordCompl_pow_mul_of_not_dvd _ hp]
    exact fun h ↦ Nat.not_dvd_ordCompl hp hm (h.trans (Nat.gcd_dvd_left _ _))
  · simp [Nat.ordCompl_of_not_prime _ _ hp]

/-- **Coprimality splits at a prime.** Writing `n = p ^ e * n'` with `p ∤ n'`, the number `m` is
coprime to `n` exactly when `p ∣ m` forces `e = 0` and `m` is coprime to `n'`. For `p` not prime
the exponent is `0` and `n' = n`, so the statement holds trivially. -/
theorem coprime_iff_coprime_ordCompl {p m n : ℕ} :
    m.Coprime n ↔ (p ∣ m → n.factorization p = 0) ∧ m.Coprime (ordCompl[p] n) := by
  by_cases hp : p.Prime
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    rw [Nat.coprime_mul_iff_right]
    refine and_congr_left' ?_
    rcases eq_or_ne (n.factorization p) 0 with he | he
    · simp [he]
    · rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero he), Nat.coprime_comm,
        hp.coprime_iff_not_dvd]
      simp [he]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Multiplying `c` by `d` does not change its gcd with a nonzero `n` when every prime dividing `d`
already divides `c` at least as often as it divides `n`. Holds for `c = 0` (`0 * d = 0`) and for
`d = 0` (every prime divides `0`, so `n ∣ c` and both gcds equal `n`). -/
theorem gcd_mul_eq_of_factorization_le {n c d : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p.Prime → p ∣ d → n.factorization p ≤ c.factorization p) :
    n.gcd (c * d) = n.gcd c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne d 0 with rfl | hd
  · rw [mul_zero, Nat.gcd_zero_right,
      Nat.gcd_eq_left ((Nat.factorization_prime_le_iff_dvd hn hc).1 fun p hp ↦ h p hp (dvd_zero p))]
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hn) (Nat.gcd_ne_zero_left hn)
  intro q
  rw [Nat.factorization_gcd hn (mul_ne_zero hc hd), Nat.factorization_gcd hn hc,
    Nat.factorization_mul hc hd]
  simp only [Finsupp.inf_apply, Finsupp.add_apply]
  by_cases hq : q.Prime ∧ q ∣ d
  · have := h q hq.1 hq.2
    omega
  · rw [(Nat.factorization_eq_zero_iff d q).2 (by tauto), add_zero]

/-- Multiplying `c` by a prime `p` does not change its gcd with a nonzero `n` when `p` divides `c`
at least as often as it divides `n`: the exponent of `p` in the gcd is already that of `n`. -/
theorem gcd_mul_prime_eq_of_factorization_le {n c p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : n.factorization p ≤ c.factorization p) : n.gcd (c * p) = n.gcd c :=
  gcd_mul_eq_of_factorization_le hn fun _ hq hqp ↦
    (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp ▸ h

end Nat

end
