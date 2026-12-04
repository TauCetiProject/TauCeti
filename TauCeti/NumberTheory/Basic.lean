/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Basic

import Mathlib.Algebra.Ring.GeomSum

/-!
# Powers of congruent elements

In an arbitrary ring, if `a` commutes with `x` and divides `x - y`, then `a` divides `x ^ k - y ^ k`
for every `k` (`Commute.dvd_pow_sub_pow_of_dvd_sub`). In particular, if `n` divides `x - y`, then
`n` divides the geometric sum `∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)`
(`TauCeti.dvd_geom_sum₂_self`), generalising Mathlib's `dvd_geom_sum₂_self` beyond commutative
rings. If `a ≡ b` modulo `p` in a ring and `a` and `b` commute, then `a ^ p ^ k ≡ b ^ p ^ k` modulo
`p ^ (k + 1)` (`Commute.dvd_sub_pow_of_dvd_sub`), generalising Mathlib's `dvd_sub_pow_of_dvd_sub`
from commutative rings to commuting elements of an arbitrary ring. Over a commutative ring, raising
to any exponent `m` divisible by `p ^ k` improves the congruence to `a ^ m ≡ b ^ m` modulo
`p ^ (k + 1)` (`TauCeti.dvd_sub_pow_of_dvd_sub_of_pow_dvd`), since `a ^ c - b ^ c` is again
divisible by `p` for every `c`. This is the congruence behind Dwork's lemma on ghost components of
Witt vectors.
-/

public section

/-- If `a` commutes with `x` and divides `x - y` in a ring, then `a` divides `x ^ k - y ^ k` for
every `k`. -/
theorem Commute.dvd_pow_sub_pow_of_dvd_sub {R : Type*} [Ring R] {a x y : R}
    (ha : Commute a x) (hxy : a ∣ x - y) (k : ℕ) : a ∣ x ^ k - y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := hxy
    have hleft : a ∣ x ^ k * (x - y) :=
      ⟨x ^ k * c, by rw [hc, ← mul_assoc, (ha.pow_right k).symm.eq, mul_assoc]⟩
    rw [pow_succ, pow_succ, ← sub_add_sub_cancel _ (x ^ k * y), ← mul_sub, ← sub_mul]
    exact dvd_add hleft (ih.mul_right y)

/-- If `n` divides `x - y` in a ring, then `n` divides
`∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)`. -/
theorem TauCeti.dvd_geom_sum₂_self {R : Type*} [Ring R] {n : ℕ} {x y : R} (hxy : (n : R) ∣ x - y) :
    (n : R) ∣ ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
  have hdiff : (n : R) ∣ ∑ i ∈ Finset.range n, (x ^ i * y ^ (n - 1 - i) - y ^ (n - 1)) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hsub : x ^ i * y ^ (n - 1 - i) - y ^ (n - 1) = (x ^ i - y ^ i) * y ^ (n - 1 - i) := by
      rw [sub_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))]
    rw [hsub]
    exact ((Nat.cast_commute n x).dvd_pow_sub_pow_of_dvd_sub hxy i).mul_right _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hdiff
  exact (dvd_sub_left (dvd_mul_right _ _)).1 hdiff

/-- If `a` and `b` commute in a ring and `p` divides `a - b`, then `p ^ (k + 1)` divides
`a ^ p ^ k - b ^ p ^ k`. -/
theorem Commute.dvd_sub_pow_of_dvd_sub {R : Type*} [Ring R] {p : ℕ} {a b : R}
    (hab : Commute a b) (h : (p : R) ∣ a - b) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ a ^ p ^ k - b ^ p ^ k := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hcomm : Commute (a ^ p ^ k) (b ^ p ^ k) := hab.pow_pow _ _
    obtain ⟨u, hu⟩ :=
      TauCeti.dvd_geom_sum₂_self ((dvd_pow_self (p : R) k.succ_ne_zero).trans ih)
    obtain ⟨v, hv⟩ := ih
    refine ⟨u * v, ?_⟩
    rw [pow_succ p k, pow_mul, pow_mul, ← hcomm.geom_sum₂_mul, hu, hv, pow_succ' (p : R) (k + 1)]
    calc (p : R) * u * ((p : R) ^ (k + 1) * v)
        = (p : R) * (u * (p : R) ^ (k + 1)) * v := by simp only [mul_assoc]
      _ = (p : R) * ((p : R) ^ (k + 1) * u) * v := by
            rw [((Nat.cast_commute p u).pow_left (k + 1)).symm.eq]
      _ = (p : R) * (p : R) ^ (k + 1) * (u * v) := by simp only [mul_assoc]

namespace TauCeti

/-- If `p` divides `a - b` and `p ^ k` divides `m`, then `p ^ (k + 1)` divides `a ^ m - b ^ m`. -/
theorem dvd_sub_pow_of_dvd_sub_of_pow_dvd {R : Type*} [CommRing R] {p k m : ℕ} {a b : R}
    (h : (p : R) ∣ a - b) (hm : p ^ k ∣ m) : (p : R) ^ (k + 1) ∣ a ^ m - b ^ m := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, pow_mul, pow_mul]
  exact dvd_sub_pow_of_dvd_sub (h.trans (sub_dvd_pow_sub_pow a b c)) k

end TauCeti
