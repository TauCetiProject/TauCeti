/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.Ring.GeomSum

/-!
# Powers of congruent elements

If `a ≡ b` modulo `p` in a commutative ring, then raising to an exponent `m` divisible by `p ^ k`
improves the congruence to `a ^ m ≡ b ^ m` modulo `p ^ (k + 1)`. Mathlib's
`dvd_sub_pow_of_dvd_sub` is the case `m = p ^ k`; the general case follows since `a ^ c - b ^ c`
is again divisible by `p` for every `c`. This is the congruence behind Dwork's lemma on ghost
components of Witt vectors.
-/

public section

namespace TauCeti

/-- If `p` divides `a - b` and `p ^ k` divides `m`, then `p ^ (k + 1)` divides `a ^ m - b ^ m`. -/
theorem dvd_sub_pow_of_dvd_sub_of_pow_dvd {R : Type*} [CommRing R] {p k m : ℕ} {a b : R}
    (h : (p : R) ∣ a - b) (hm : p ^ k ∣ m) : (p : R) ^ (k + 1) ∣ a ^ m - b ^ m := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, pow_mul, pow_mul]
  exact dvd_sub_pow_of_dvd_sub (h.trans (sub_dvd_pow_sub_pow a b c)) k

/-- If `π` divides the natural number `q` and `a - b` in a commutative ring, then `π ^ (n + 1)`
divides `a ^ q ^ n - b ^ q ^ n`. Mathlib's `dvd_sub_pow_of_dvd_sub` is the case `π = q`. -/
theorem dvd_sub_pow_of_dvd_natCast_of_dvd_sub {R : Type*} [CommRing R] {π a b : R} {q : ℕ}
    (hq : π ∣ (q : R)) (h : π ∣ a - b) (n : ℕ) : π ^ (n + 1) ∣ a ^ q ^ n - b ^ q ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ q, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ' π]
    have hab : π ∣ a ^ q ^ n - b ^ q ^ n := (dvd_pow_self π n.succ_ne_zero).trans ih
    exact mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub hab).2 (hq.mul_right _)) ih

end TauCeti
