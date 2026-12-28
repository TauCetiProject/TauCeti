/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.LinearCombination

/-!
# Unit trinomials and their mirrors

We give a normal form for monic trinomials and classify the polynomials with the same
mirror product as a unit trinomial. The
trinomial `X^(2d) + c X^d + 1` is its own mirror
(`TauCeti.mirror_X_pow_two_mul_add_C_mul_X_pow_add_one`).

For a unit trinomial `p ∈ ℤ[X]` the only polynomials `q` with `q q* = p p*` are `±p` and `±p*`
(`Polynomial.IsUnitTrinomial.eq_or_eq_neg_or_eq_mirror_or_eq_neg_mirror_of_mul_mirror_eq`).
The proof is extracted from Thomas Browning's proof of
`Polynomial.IsUnitTrinomial.irreducible_of_coprime` in
`Mathlib/Algebra/Polynomial/UnitTrinomial.lean`. For the statement see also
`IsUnitTrinomial.eq_of_mul_mirror_eq` in B. Braams, `lean-POLY`,
`POLY/Irreducibility/Trinomial.lean` (<https://github.com/bjbraams/lean-POLY>).

The same classification holds for a cofactor `h` of a factor `q` of `p` with `q* = q`
(`IsUnitTrinomial.eq_or_eq_neg_or_eq_mirror_or_eq_neg_mirror_of_eq_mul_of_mul_mirror_eq`).
-/

public section

open Polynomial

namespace TauCeti

/-- A monic trinomial with constant term `b` in Mathlib's ascending exponent order. -/
theorem X_pow_add_C_mul_X_pow_add_C_eq_trinomial {R : Type*} [Semiring R] (n m : ℕ) (a b : R) :
    X ^ n + C a * X ^ m + C b = trinomial 0 m n b a 1 := by
  simp [trinomial_def, add_comm, add_left_comm]

/-- The polynomial `X^(2d) + c X^d + 1` is its own mirror. -/
theorem mirror_X_pow_two_mul_add_C_mul_X_pow_add_one {R : Type*} [Semiring R] (d : ℕ) (c : R) :
    (X ^ (2 * d) + C c * X ^ d + 1 : R[X]).mirror = X ^ (2 * d) + C c * X ^ d + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [mul_zero, pow_zero, mul_one, ← C_1, ← C_add, ← C_add, mirror_C]
  nontriviality R
  rw [← C_1, X_pow_add_C_mul_X_pow_add_C_eq_trinomial,
    trinomial_mirror hd (by omega) one_ne_zero one_ne_zero, two_mul, Nat.add_sub_cancel,
    add_zero]

end TauCeti

namespace Polynomial.IsUnitTrinomial

/-- For a unit trinomial `p`, the only `q ∈ ℤ[X]` with `q q* = p p*` are `±p` and `±p*`. -/
theorem eq_or_eq_neg_or_eq_mirror_or_eq_neg_mirror_of_mul_mirror_eq
    {p q : ℤ[X]} (hp : p.IsUnitTrinomial)
    (hpq : p * p.mirror = q * q.mirror) :
    q = p ∨ q = -p ∨ q = p.mirror ∨ q = -p.mirror := by
  have hq : IsUnitTrinomial q := (isUnitTrinomial_iff'' hpq).mp hp
  obtain ⟨k, m, n, hkm, hmn, u, v, w, hp⟩ := hp
  obtain ⟨k', m', n', hkm', hmn', x, y, z, hq⟩ := hq
  have hk : k = k' := by
    rw [← mul_right_inj' (show 2 ≠ 0 from two_ne_zero), ←
      trinomial_natTrailingDegree hkm hmn u.ne_zero, ← hp, ← natTrailingDegree_mul_mirror, hpq,
      natTrailingDegree_mul_mirror, hq, trinomial_natTrailingDegree hkm' hmn' x.ne_zero]
  have hn : n = n' := by
    rw [← mul_right_inj' (show 2 ≠ 0 from two_ne_zero), ← trinomial_natDegree hkm hmn w.ne_zero, ←
      hp, ← natDegree_mul_mirror, hpq, natDegree_mul_mirror, hq,
      trinomial_natDegree hkm' hmn' z.ne_zero]
  subst hk
  subst hn
  rcases eq_or_eq_neg_of_sq_eq_sq (y : ℤ) (v : ℤ)
      ((Int.isUnit_sq y.isUnit).trans (Int.isUnit_sq v.isUnit).symm) with h1 | h1
  · rw [h1] at hq
    rcases irreducible_aux3 hkm hmn hkm' hmn' u v w x z hp hq hpq with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h2))
  · rw [h1] at hq
    have hp' : -p = trinomial k m n ((-u : ℤˣ) : ℤ) ((-v : ℤˣ) : ℤ) ((-w : ℤˣ) : ℤ) := by
      rw [hp]
      simp only [trinomial_def, Units.val_neg, C_neg, neg_mul, neg_add]
    rw [← neg_mul_neg, ← mirror_neg] at hpq
    rcases irreducible_aux3 hkm hmn hkm' hmn' (-u) (-v) (-w) x z hp' hq hpq with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr p.mirror_neg))

/-- Let `p = q h` be a unit trinomial with `q* = q`. The only `k ∈ ℤ[X]` with `k k* = h h*` are
`±h` and `±h*`. -/
theorem eq_or_eq_neg_or_eq_mirror_or_eq_neg_mirror_of_eq_mul_of_mul_mirror_eq
    {p q h k : ℤ[X]} (hp : p.IsUnitTrinomial)
    (hpq : p = q * h) (hq : q.mirror = q) (hk : h * h.mirror = k * k.mirror) :
    k = h ∨ k = -h ∨ k = h.mirror ∨ k = -h.mirror := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hp.ne_zero (by rw [hpq, zero_mul])
  have key : p * p.mirror = (q * k) * (q * k).mirror := by
    rw [hpq, mirror_mul_of_domain, mirror_mul_of_domain, hq]
    linear_combination q * q * hk
  rcases hp.eq_or_eq_neg_or_eq_mirror_or_eq_neg_mirror_of_mul_mirror_eq key with
      h1 | h1 | h1 | h1 <;>
    rw [hpq] at h1
  · exact Or.inl (mul_left_cancel₀ hq0 h1)
  · exact Or.inr (Or.inl (mul_left_cancel₀ hq0 (by rw [h1, mul_neg])))
  · rw [mirror_mul_of_domain, hq] at h1
    exact Or.inr (Or.inr (Or.inl (mul_left_cancel₀ hq0 h1)))
  · rw [mirror_mul_of_domain, hq] at h1
    exact Or.inr (Or.inr (Or.inr (mul_left_cancel₀ hq0 (by rw [h1, mul_neg]))))

end Polynomial.IsUnitTrinomial
