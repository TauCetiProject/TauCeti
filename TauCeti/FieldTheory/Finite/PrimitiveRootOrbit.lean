/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Minimal periods and Frobenius orbits of prime-power roots of unity

For a commutative monoid `M`, `q > 1`, and a primitive `(q ^ n - 1)`-th root of unity `ξ : M`,
if `r ^ 2 ∣ q - 1` for every prime `r ∣ n`, then every prime-power `ξ ^ l ^ a` (`l` prime) has
full minimal period `n` under `x ↦ x ^ q`, so `(ξ ^ l ^ a) ^ q ^ i` (`0 ≤ i < n`) are distinct.
Over a finite field `k` of order `q`, `TauCeti.FiniteField.pow_card_pow_eq_self_iff` yields
`(minpoly k (ξ ^ l ^ a)).natDegree = n`.

## Main results

* `Nat.not_dvd_prime_pow_of_mul_eq_add_one_pow_sub_one`: for a prime `p` and `m > 0` with
  `p ^ 2 ∣ m`, the cofactor `b` with `m * b = (m + 1) ^ p - 1` divides no prime power `l ^ a`.
* `IsPrimitiveRoot.minimalPeriod_pow_prime_pow`: `Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) = n`.
* `IsPrimitiveRoot.injOn_Iio_pow_pow_prime_pow`: `(ξ ^ l ^ a) ^ q ^ i` are distinct for `i < n`.
* `TauCeti.FiniteField.natDegree_minpoly_pow_prime_pow`: `(minpoly k (ξ ^ l ^ a)).natDegree = n`.

## Attribution

Adapted from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/LocalGL/Green/LabelCharacters.lean`
(`New.injOn_Iio_pow_card_pow_of_isPrimitiveRoot`), generalized to an arbitrary commutative monoid
`M`, `q > 1`, and degree `n` with `r ^ 2 ∣ q - 1` for all primes `r ∣ n`.
-/

public section

namespace Nat

/-- For a prime `p` and `m > 0` with `p ^ 2 ∣ m`, the cofactor `b` satisfying
`m * b = (m + 1) ^ p - 1` has `p ∣ b`, `¬ p ^ 2 ∣ b`, and `p < b`, so `¬ b ∣ l ^ a`. -/
theorem not_dvd_prime_pow_of_mul_eq_add_one_pow_sub_one {p m b l : ℕ} (a : ℕ)
    (hp : p.Prime) (hm : 0 < m) (hp2 : p ^ 2 ∣ m) (hmb : m * b = (m + 1) ^ p - 1)
    (hl : l.Prime) : ¬ b ∣ l ^ a := by
  have hexpand : (m + 1) ^ p - 1 = m * ∑ k ∈ Finset.range p, m ^ k * p.choose (k + 1) := by
    have hpow := add_pow m 1 p
    rw [Finset.sum_range_succ'] at hpow
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_id, pow_succ', mul_assoc,
      ← Finset.mul_sum] at hpow
    exact Nat.sub_eq_of_eq_add hpow
  have hb_sum : b = ∑ k ∈ Finset.range p, m ^ k * p.choose (k + 1) :=
    Nat.eq_of_mul_eq_mul_left hm (hmb.trans hexpand)
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [Finset.sum_range_succ'] at hb_sum
  simp only [pow_zero, one_mul, Nat.zero_add, Nat.choose_one_right, pow_succ', mul_assoc,
    ← Finset.mul_sum] at hb_sum
  set t := ∑ k ∈ Finset.range p', m ^ k * (p' + 1).choose (k + 2)
  have ht_pos : 0 < t := (Nat.choose_pos hp.two_le).trans_le <| by
    simpa using Finset.single_le_sum (f := fun k ↦ m ^ k * (p' + 1).choose (k + 2))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by have := hp.two_le; omega) :
        0 ∈ Finset.range p')
  have hp_lt : p' + 1 < b := by rw [hb_sum]; nlinarith
  have hp_dvd : p' + 1 ∣ b :=
    hb_sum ▸ dvd_add (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide)).trans hp2) t) dvd_rfl
  have hp2_not_dvd : ¬ (p' + 1) ^ 2 ∣ b := by
    rw [hb_sum, Nat.dvd_add_right (dvd_mul_of_dvd_left hp2 t)]
    exact fun h ↦ by have := Nat.le_of_dvd hp.pos h; nlinarith [hp.two_le]
  intro h_dvd
  obtain rfl : p' + 1 = l := Nat.prime_eq_prime_of_dvd_pow hp hl (hp_dvd.trans h_dvd)
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp h_dvd
  match i with
  | 0 | 1 => simp at hp_lt
  | i + 2 => exact hp2_not_dvd ⟨(p' + 1) ^ i, by rw [← pow_add, add_comm 2 i]⟩

end Nat

namespace IsPrimitiveRoot

/-- If `1 < q` and `r ^ 2 ∣ q - 1` for every prime `r ∣ n`, then any prime-power `ξ ^ l ^ a` of a
primitive `(q ^ n - 1)`-th root of unity `ξ` has minimal period `n` under `x ↦ x ^ q`. -/
theorem minimalPeriod_pow_prime_pow {M : Type*} [CommMonoid M] {ξ : M} {q n l : ℕ} (a : ℕ)
    (hq : 1 < q) (hsq : ∀ r, r.Prime → r ∣ n → r ^ 2 ∣ q - 1) (hl : l.Prime)
    (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) :
    Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) = n := by
  have hn : n ≠ 0 := fun h0 ↦ by
    obtain ⟨r, hrq, hrp⟩ := Nat.exists_infinite_primes q
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq) (hsq r hrp (h0 ▸ dvd_zero r))
    have := Nat.le_self_pow (by decide : 2 ≠ 0) r; omega
  have hiter (k : ℕ) (x : M) : (fun y : M ↦ y ^ q)^[k] x = x ^ q ^ k := by
    induction k generalizing x with
    | zero => simp | succ k ih => rw [Function.iterate_succ_apply, ih, ← pow_mul, ← pow_succ']
  have hqn_pos : 0 < q ^ n - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq hn)
  obtain ⟨u, hu⟩ := (hξ.isUnit hqn_pos.ne').pow (l ^ a)
  have hper_iff (k : ℕ) :
      Function.IsPeriodicPt (· ^ q) k (ξ ^ l ^ a) ↔ (ξ ^ l ^ a) ^ (q ^ k - 1) = 1 := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_pow k q (by omega)), pow_succ]
    exact ⟨fun h ↦ by simpa [← hu, mul_assoc] using congrArg (· * ((u⁻¹ : Mˣ) : M)) h,
      fun h ↦ by rw [h, one_mul]⟩
  have hd_dvd : Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) ∣ n :=
    ((hper_iff n).mpr (by rw [pow_right_comm, hξ.pow_eq_one, one_pow])).minimalPeriod_dvd
  refine le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) (le_of_not_gt fun hd_lt ↦ ?_)
  set d := Function.minimalPeriod (· ^ q) (ξ ^ l ^ a)
  set r := (n / d).minFac
  have hr : r.Prime :=
    Nat.minFac_prime ((Nat.lt_div_iff_mul_lt' hd_dvd 1).mpr (by simpa using hd_lt)).ne'
  have hr_dvd_n : r ∣ n := (Nat.minFac_dvd (n / d)).trans (Nat.div_dvd_of_dvd hd_dvd)
  set k := n / r
  have hkr : k * r = n := Nat.div_mul_cancel hr_dvd_n
  have hper_k : (ξ ^ l ^ a) ^ (q ^ k - 1) = 1 := by
    obtain ⟨c, hc⟩ := Nat.minFac_dvd (n / d)
    have hd_eq : k = d * c := Nat.eq_of_mul_eq_mul_right hr.pos
      (by rw [hkr, mul_right_comm, mul_assoc, ← hc, Nat.mul_div_cancel' hd_dvd])
    exact (hper_iff k).mp (hd_eq ▸ (Function.isPeriodicPt_minimalPeriod (· ^ q) _).mul_const c)
  set m := q ^ k - 1
  have hm_add : m + 1 = q ^ k := Nat.sub_add_cancel (Nat.one_le_pow k q (by omega))
  obtain ⟨b, hmb⟩ : m ∣ (m + 1) ^ r - 1 := by
    simpa [m, hm_add] using Nat.sub_one_dvd_pow_sub_one (q ^ k) r
  exact Nat.not_dvd_prime_pow_of_mul_eq_add_one_pow_sub_one a hr
    (Nat.sub_pos_of_lt (one_lt_pow₀ hq (fun hk0 ↦ hn (by rw [← hkr, hk0, zero_mul]))))
    ((hsq r hr hr_dvd_n).trans (Nat.sub_one_dvd_pow_sub_one q k)) hmb.symm hl
    ((hξ.pow hqn_pos (by rw [← hkr, pow_mul, ← hm_add, hmb])).dvd_of_pow_eq_one (l ^ a)
      (by rw [pow_right_comm, hper_k]))

/-- If `1 < q` and `r ^ 2 ∣ q - 1` for every prime `r ∣ n`, then `(ξ ^ l ^ a) ^ q ^ i` (`0 ≤ i < n`)
are pairwise distinct for any primitive `(q ^ n - 1)`-th root of unity `ξ` and prime `l`. -/
theorem injOn_Iio_pow_pow_prime_pow {M : Type*} [CommMonoid M] {ξ : M} {q n l : ℕ} (a : ℕ)
    (hq : 1 < q) (hsq : ∀ r, r.Prime → r ∣ n → r ^ 2 ∣ q - 1) (hl : l.Prime)
    (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) :
    (Set.Iio n).InjOn fun i : ℕ ↦ (ξ ^ l ^ a) ^ q ^ i := by
  have hiter (k : ℕ) : (fun y : M ↦ y ^ q)^[k] (ξ ^ l ^ a) = (ξ ^ l ^ a) ^ q ^ k := by
    induction k with
    | zero => simp | succ k ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, ← pow_succ]
  simpa only [hξ.minimalPeriod_pow_prime_pow a hq hsq hl, hiter] using
    Function.iterate_injOn_Iio_minimalPeriod (f := fun y : M ↦ y ^ q) (x := ξ ^ l ^ a)

end IsPrimitiveRoot

namespace TauCeti.FiniteField

/-- Over a finite field `k` of order `q`, if `r ^ 2 ∣ q - 1` for every prime `r ∣ n`, `l` is prime,
and `ξ` is a primitive `(q ^ n - 1)`-th root of unity in an integral domain `k`-algebra `K`, then
the minimal polynomial of `ξ ^ l ^ a` over `k` has degree `n`. -/
theorem natDegree_minpoly_pow_prime_pow {k K : Type*} [Field k] [Fintype k] [CommRing K]
    [IsDomain K] [Algebra k K] {ξ : K} {n l : ℕ} (a : ℕ)
    (hsq : ∀ r, r.Prime → r ∣ n → r ^ 2 ∣ Fintype.card k - 1) (hl : l.Prime)
    (hξ : IsPrimitiveRoot ξ (Fintype.card k ^ n - 1)) :
    (minpoly k (ξ ^ l ^ a)).natDegree = n := by
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have hmin := hξ.minimalPeriod_pow_prime_pow a hq hsq hl
  have hiter (m : ℕ) : (fun y : K ↦ y ^ Fintype.card k)^[m] (ξ ^ l ^ a) =
      (ξ ^ l ^ a) ^ Fintype.card k ^ m := by
    induction m with
    | zero => simp | succ m ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, ← pow_succ]
  have hfix_n : (ξ ^ l ^ a) ^ Fintype.card k ^ n = ξ ^ l ^ a := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, hiter, hmin] using
      Function.isPeriodicPt_minimalPeriod (· ^ Fintype.card k) (ξ ^ l ^ a)
  have hqn_pos : 0 < Fintype.card k ^ n - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq fun h0 ↦ by
    obtain ⟨r, hrq, hrp⟩ := Nat.exists_infinite_primes (Fintype.card k)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq) (hsq r hrp (h0 ▸ dvd_zero r))
    have := Nat.le_self_pow (by decide : 2 ≠ 0) r; omega)
  have hint : IsIntegral k (ξ ^ l ^ a) :=
    .of_pow hqn_pos (by rw [pow_right_comm, hξ.pow_eq_one, one_pow]; exact isIntegral_one)
  have hiff (m : ℕ) :=
    pow_card_pow_eq_self_iff (n := m) (minpoly.irreducible hint) (minpoly.aeval k (ξ ^ l ^ a))
  have hper : Function.IsPeriodicPt (· ^ Fintype.card k) (minpoly k (ξ ^ l ^ a)).natDegree
      (ξ ^ l ^ a) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter]; exact (hiff _).mpr dvd_rfl
  exact Nat.dvd_antisymm ((hiff n).mp hfix_n) (hmin ▸ hper.minimalPeriod_dvd)

end TauCeti.FiniteField
