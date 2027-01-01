/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Computational.AKS.Accepts
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.Computational.AKS.ImageBounds
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Correctness of the AKS primality test

The arithmetic predicate `TauCeti.Computational.AKSAccepts`, Shoup's form of the acceptance
condition of the test of Agrawal, Kayal and Saxena, holds exactly at the prime numbers
(`TauCeti.Computational.aksAccepts_iff_prime`).

That primes are accepted is `TauCeti.Computational.aksAccepts_of_prime`. Conversely, let `n > 1` be
accepted and let `r` be the AKS modulus of `n`. A prime divisor `p` of `n` shares a factor with `n`,
so `r ≤ p` by the minimality of `r`. If `r = n`, this gives `n = p`. Otherwise `n` is coprime to
`r`, the order of `n` modulo `r` exceeds `4 * len(n) ^ 2`, and the polynomial congruences hold. If
`n` were not a prime power, the image of the power-compatible elements of
`(ZMod p)[X] ⧸ (X ^ r - 1)` in the `r`-th cyclotomic extension of `ZMod p` would violate one of the
two bounds of `TauCeti.NumberTheory.Computational.AKS.ImageBounds`. So `n` is a prime power, and as
it is not a proper power it is prime.

## Main results

* `TauCeti.Computational.AKSAccepts.prime`: only primes are accepted.
* `TauCeti.Computational.aksAccepts_iff_prime`: `AKSAccepts n` holds if and only if `n` is prime.

The file ends with two checks: the prime `31` is accepted, and the Carmichael number `561` is not.

## References

* M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*, Ann. of Math. 160 (2004), 781–793.
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., §21.2,
  Theorem 21.5 and its proof, pp. 552–558.
-/

public section

open Polynomial

namespace TauCeti.Computational

/-- Let the order of `n` modulo `r` exceed `4 * len(n) ^ 2` and let the AKS polynomial congruences
modulo `(n, X ^ r - 1)` hold for `1 ≤ j ≤ ℓ`, where `ℓ > 2 * len(n) * ⌊√r⌋`. If `n` has a prime
divisor `p ≥ r`, then `n` is a prime power. -/
theorem AKSIdentities.isPrimePow {n p r ℓ : ℕ} (h : AKSIdentities n r ℓ)
    (ho : 4 * aksLen n ^ 2 < aksOrder n r) (hℓ : 2 * aksLen n * Nat.sqrt r < ℓ) (hp : p.Prime)
    (hpn : p ∣ n) (hrp : r ≤ p) : IsPrimePow n := by
  by_contra hnp
  -- The order of `n` modulo `r` is positive, so `n` is coprime to `r`.
  have hnr : n.Coprime r := (ZMod.isUnit_iff_coprime n r).1 <|
    (orderOf_pos_iff.1 (aksOrder_def n r ▸ Nat.zero_lt_of_lt ho)).isUnit
  have hr : r ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.coprime_zero_right n).1 hnr ▸ hpn))
  have hn : n ≠ 0 := by
    rintro rfl
    obtain rfl := (Nat.coprime_zero_left r).1 hnr
    simp [aksOrder_def, aksLen_def, orderOf_eq_one_iff.2 (Subsingleton.elim _ (1 : ZMod 1))] at ho
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero r := ⟨hr⟩
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, ← hp.coprime_iff_not_dvd]
    exact hnr.coprime_dvd_left hpn
  have : NeZero (r : ZMod p) := ⟨hr0⟩
  let F := CyclotomicField r (ZMod p)
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta r (ZMod p) F) r :=
    IsCyclotomicExtension.zeta_spec r (ZMod p) F
  let τ : AdjoinRoot (X ^ r - 1 : (ZMod p)[X]) →ₐ[ZMod p] F :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (IsCyclotomicExtension.zeta r (ZMod p) F) (by
      simp [hζ.pow_eq_one])
  have hτ : IsPrimitiveRoot (τ (AdjoinRoot.root _)) r := by
    rwa [AdjoinRoot.liftAlgHom_root]
  have hn0 : (n : AdjoinRoot (X ^ r - 1 : (ZMod p)[X])) = 0 := by
    rw [← map_natCast (AdjoinRoot.of (X ^ r - 1 : (ZMod p)[X])),
      (ZMod.natCast_eq_zero_iff n p).2 hpn, map_zero]
  exact ((card_map_aksPowerCompatible_le hn hpn hnp τ).trans_lt
    (pow_two_mul_sqrt_lt_two_pow_min_sub_one ho hℓ)).not_ge
      (two_pow_min_sub_one_le_card_map_aksPowerCompatible hrp hτ fun j _ hj ↦
        h.add_pow_eq_pow_add hn0 (AdjoinRoot.root_X_pow_sub_one_pow r) hj)

/-- Every number accepted by the AKS test is prime. -/
theorem AKSAccepts.prime {n : ℕ} (h : AKSAccepts n) : n.Prime := by
  obtain ⟨hn, hpow, hr⟩ := aksAccepts_iff.1 h
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
  -- A prime divisor of `n` is admissible, so the least admissible modulus is at most `p`.
  have hrp : aksParameter n ≤ p := aksParameter_le_of_aksAdmissible hp.two_le <|
    .of_one_lt_gcd (by rw [Nat.gcd_eq_right hpn]; exact hp.one_lt)
  rcases hr with hr | ⟨hcop, hid⟩
  · rwa [(Nat.le_of_dvd (by omega) hpn).antisymm (hr ▸ hrp)] at hp
  · obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff n).1 <|
      hid.isPrimePow ((aksAdmissible_iff_of_coprime hcop).1 (aksAdmissible_aksParameter hn))
        (Nat.lt_succ_self _) hp hpn hrp
    obtain rfl | hk1 : k = 1 ∨ 1 < k := by omega
    · rwa [← hqk, pow_one]
    · exact absurd ⟨q, k, hq.one_lt, hk1, hqk⟩ hpow

/-- **Correctness of the AKS primality test** (Agrawal–Kayal–Saxena, in Shoup's form): the test
accepts `n` if and only if `n` is prime. -/
theorem aksAccepts_iff_prime {n : ℕ} : AKSAccepts n ↔ n.Prime :=
  ⟨AKSAccepts.prime, aksAccepts_of_prime⟩

example : AKSAccepts 31 := aksAccepts_iff_prime.2 (by norm_num)

example : ¬ AKSAccepts 561 := fun h ↦ absurd h.prime (by norm_num)

end TauCeti.Computational
