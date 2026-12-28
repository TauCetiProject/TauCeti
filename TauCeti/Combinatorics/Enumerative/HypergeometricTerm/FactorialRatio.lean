/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Factorial ratios at integer shifts

For an element `ℓ` of a field and an integer `d`, the *factorial ratio* `(ℓ + d)! / ℓ!` is the
rising factorial `(ℓ + 1)(ℓ + 2) ⋯ (ℓ + d)` for `d ≥ 0` and the reciprocal
`1 / ((ℓ + d + 1) ⋯ (ℓ - 1) ℓ)` for `d < 0`. No factorial of `ℓ` itself is involved. In a *proper
hypergeometric term* `P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ` the factors of
the shift quotients are factorial ratios, with `ℓ = a n + b k + c` in the field of rational
functions of `n` and `k` (Petkovšek–Wilf–Zeilberger, *A = B*, (4.4.1), p. 64).

With Lean's convention `0⁻¹ = 0` the ratio is defined for every `ℓ`, and it is `0` exactly when one
of the factors `ℓ + m` is, for `m` in `(0, d]` or `(d, 0]`.

## Main definitions

* `TauCeti.factorialRatio ℓ d`: the ratio `(ℓ + d)! / ℓ!`.

## Main results

* `TauCeti.factorialRatio_neg`: `(ℓ - d)! / ℓ!` is the reciprocal of `ℓ! / (ℓ - d)!`.
* `TauCeti.factorialRatio_eq_zero_iff`: the ratio vanishes if and only if `ℓ + m = 0` for an
  integer `m` strictly above the smaller and at most the larger of `0` and `d`.
* `TauCeti.factorialRatio_add_of_ne_zero`, `TauCeti.factorialRatio_add`: the cocycle identity
  `(ℓ + d + e)! / ℓ! = ((ℓ + d)! / ℓ!) ((ℓ + d + e)! / (ℓ + d)!)`, if the first ratio on the right
  is not zero, and in particular if `ℓ` is not an integer.
* `TauCeti.factorialRatio_add_of_mul_nonneg`: the cocycle identity for every `ℓ`, if `d` and `e`
  have the same sign.
* `TauCeti.factorialRatio_ne_zero`: the ratio is not zero if `ℓ` is not an integer.
* `TauCeti.factorial_mul_factorialRatio`: for natural numbers `n` and `d`, `n!` times
  `factorialRatio n d` is `(n + d)!`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, (4.4.1), p. 64.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, p. 94.

Adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
`COMB/Hypergeometric/ProperHypergeometric.lean` and `COMB/Hypergeometric/ShiftRatio.lean`.
-/

public section

open Polynomial

namespace TauCeti

variable {L : Type*} [Field L]

/-- The factorial ratio `(ℓ + d)! / ℓ!` for an integer `d`: the rising factorial `(ℓ + 1)_d` for
`d ≥ 0`, and `1 / (ℓ + d + 1)_{-d}` for `d < 0`. -/
noncomputable def factorialRatio (ℓ : L) (d : ℤ) : L :=
  if 0 ≤ d then (ascPochhammer L d.toNat).eval (ℓ + 1)
  else ((ascPochhammer L (-d).toNat).eval (ℓ + d + 1))⁻¹

/-- Unfolding `factorialRatio`. -/
theorem factorialRatio_def (ℓ : L) (d : ℤ) :
    factorialRatio ℓ d = if 0 ≤ d then (ascPochhammer L d.toNat).eval (ℓ + 1)
      else ((ascPochhammer L (-d).toNat).eval (ℓ + d + 1))⁻¹ := by
  rw [factorialRatio]

/-- For `d ∈ ℕ`, `(ℓ + d)! / ℓ!` is the rising factorial `(ℓ + 1)_d`. -/
theorem factorialRatio_natCast (ℓ : L) (d : ℕ) :
    factorialRatio ℓ d = (ascPochhammer L d).eval (ℓ + 1) := by
  simp [factorialRatio]

/-- `(ℓ + 0)! / ℓ! = 1`. -/
@[simp]
theorem factorialRatio_zero (ℓ : L) : factorialRatio ℓ 0 = 1 := by
  simp [factorialRatio]

/-- `(ℓ + 1)! / ℓ! = ℓ + 1`. -/
@[simp]
theorem factorialRatio_one (ℓ : L) : factorialRatio ℓ 1 = ℓ + 1 := by
  simp [factorialRatio]

/-- `(ℓ - d)! / ℓ!` is the reciprocal of `ℓ! / (ℓ - d)!`, for every integer `d` and every `ℓ`. -/
theorem factorialRatio_neg (ℓ : L) (d : ℤ) :
    factorialRatio ℓ (-d) = (factorialRatio (ℓ - d) d)⁻¹ := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rw [factorialRatio, factorialRatio, ite_eq_left (by omega), ite_eq_right (by omega),
      inv_inv, sub_add_cancel]
  · simp
  · rw [factorialRatio, factorialRatio, ite_eq_right (by omega), ite_eq_left hd.le, neg_neg,
      Int.cast_neg, ← sub_eq_add_neg]

/-- `(ℓ - 1)! / ℓ! = 1 / ℓ`. -/
@[simp]
theorem factorialRatio_neg_one (ℓ : L) : factorialRatio ℓ (-1) = ℓ⁻¹ := by
  simp [factorialRatio_neg]

/-- Ring homomorphisms of fields commute with factorial ratios. -/
theorem map_factorialRatio {M : Type*} [Field M] (φ : L →+* M) (ℓ : L) (d : ℤ) :
    φ (factorialRatio ℓ d) = factorialRatio (φ ℓ) d := by
  have key (n : ℕ) (x : L) : φ ((ascPochhammer L n).eval x) = (ascPochhammer M n).eval (φ x) := by
    rw [← ascPochhammer_map φ, eval_map_apply]
  rw [factorialRatio, factorialRatio]
  split_ifs <;> simp [key]

/-- For natural numbers `n` and `d`, `n!` times the factorial ratio `factorialRatio n d` is
`(n + d)!`. -/
theorem factorial_mul_factorialRatio (n d : ℕ) :
    (n.factorial : L) * factorialRatio (n : L) d = ((n + d).factorial : L) := by
  rw [factorialRatio_natCast, ← Nat.cast_add_one, ← Nat.factorial_mul_ascFactorial, Nat.cast_mul,
    ← ascPochhammer_nat_eq_ascFactorial, ascPochhammer_eval_cast]

/-- The factorial ratio `(ℓ + d)! / ℓ!` is zero if and only if one of its factors `ℓ + m` is, where
`0 < m ≤ d` or `d < m ≤ 0`. -/
theorem factorialRatio_eq_zero_iff {ℓ : L} {d : ℤ} :
    factorialRatio ℓ d = 0 ↔ ∃ m ∈ Set.uIoc 0 d, ℓ + m = 0 := by
  rcases le_total 0 d with hd | hd
  · lift d to ℕ using hd
    rw [factorialRatio_natCast, ascPochhammer_eval_eq_zero_iff, Set.uIoc_of_le d.cast_nonneg]
    refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩, fun ⟨m, ⟨h0, hm⟩, h⟩ ↦
      ⟨(m - 1).toNat, by omega, ?_⟩⟩
    · push_cast
      linear_combination h
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      linear_combination h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = -n := ⟨(-d).toNat, by omega⟩
    rw [factorialRatio_neg, inv_eq_zero, Int.cast_natCast, factorialRatio_natCast,
      ascPochhammer_eval_eq_zero_iff, Set.uIoc_of_ge hd]
    refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨k - n + 1, ⟨by omega, by omega⟩, ?_⟩, fun ⟨m, ⟨h0, hm⟩, h⟩ ↦
      ⟨(m + n - 1).toNat, by omega, ?_⟩⟩
    · push_cast
      linear_combination h
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      linear_combination h

/-- A factorial ratio `(ℓ + d)! / ℓ!` is not zero if `ℓ` is not an integer. -/
theorem factorialRatio_ne_zero (ℓ : L) (hℓ : ∀ m : ℤ, ℓ + m ≠ 0) (d : ℤ) :
    factorialRatio ℓ d ≠ 0 := fun h ↦
  let ⟨m, _, hm⟩ := factorialRatio_eq_zero_iff.1 h
  hℓ m hm

/-- The cocycle identity for `d, e ∈ ℕ`, which holds for every `ℓ`. -/
theorem factorialRatio_natCast_add_natCast (ℓ : L) (d e : ℕ) :
    factorialRatio ℓ (d + e) = factorialRatio ℓ d * factorialRatio (ℓ + d) e := by
  rw [← Nat.cast_add, factorialRatio_natCast, factorialRatio_natCast, factorialRatio_natCast,
    ascPochhammer_add_eval, add_right_comm]

/-- The cocycle identity for integers `d` and `e` of the same sign, `0 ≤ d e`, which holds for
every `ℓ`. -/
theorem factorialRatio_add_of_mul_nonneg (ℓ : L) {d e : ℤ} (h : 0 ≤ d * e) :
    factorialRatio ℓ (d + e) = factorialRatio ℓ d * factorialRatio (ℓ + d) e := by
  obtain ⟨d, rfl | rfl⟩ := d.eq_nat_or_neg <;> obtain ⟨e, rfl | rfl⟩ := e.eq_nat_or_neg
  · exact_mod_cast factorialRatio_natCast_add_natCast ℓ d e
  · obtain rfl | rfl : d = 0 ∨ e = 0 := by
      rw [← Nat.cast_eq_zero (R := ℤ), ← Nat.cast_eq_zero (R := ℤ), ← mul_eq_zero]
      nlinarith
    all_goals simp
  · obtain rfl | rfl : d = 0 ∨ e = 0 := by
      rw [← Nat.cast_eq_zero (R := ℤ), ← Nat.cast_eq_zero (R := ℤ), ← mul_eq_zero]
      nlinarith
    all_goals simp
  · have key := factorialRatio_natCast_add_natCast (ℓ - d - e) e d
    have h1 : ℓ - ((d + e : ℤ) : L) = ℓ - d - e := by push_cast; ring
    rw [← neg_add, factorialRatio_neg, factorialRatio_neg, factorialRatio_neg, h1, Int.cast_neg,
      ← sub_eq_add_neg, Int.cast_natCast, Int.cast_natCast, add_comm (d : ℤ), key, sub_add_cancel,
      mul_inv_rev]

/-- The **cocycle identity** `(ℓ + d + e)! / ℓ! = ((ℓ + d)! / ℓ!) ((ℓ + d + e)! / (ℓ + d)!)` for
integers `d` and `e`, provided `(ℓ + d)! / ℓ!` is not zero. If it is zero, then the identity holds
only when the left side is zero too. -/
theorem factorialRatio_add_of_ne_zero {ℓ : L} {d : ℤ} (h : factorialRatio ℓ d ≠ 0) (e : ℤ) :
    factorialRatio ℓ (d + e) = factorialRatio ℓ d * factorialRatio (ℓ + d) e := by
  -- Every case is the identity for natural numbers, at the least of `ℓ`, `ℓ + d`, `ℓ + d + e`.
  obtain ⟨d, rfl | rfl⟩ := d.eq_nat_or_neg <;> obtain ⟨e, rfl | rfl⟩ := e.eq_nat_or_neg
  · exact_mod_cast factorialRatio_natCast_add_natCast ℓ d e
  · rw [factorialRatio_neg]
    rcases le_total e d with hed | hed
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hed
      have key := factorialRatio_natCast_add_natCast ℓ k e
      rw [Nat.cast_add, key] at h ⊢
      have h1 : ℓ + ((k + e : ℤ) : L) - (e : ℤ) = ℓ + k := by push_cast; ring
      rw [h1, mul_inv_cancel_right₀ (right_ne_zero_of_mul h), add_neg_cancel_right]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hed
      have key := factorialRatio_natCast_add_natCast (ℓ - k) k d
      have h1 : ℓ + ((d : ℤ) : L) - ((k + d : ℕ) : ℤ) = ℓ - k := by push_cast; ring
      have h2 : (d : ℤ) + -((k + d : ℕ) : ℤ) = -k := by push_cast; ring
      rw [h1, h2, Nat.cast_add, key, sub_add_cancel, factorialRatio_neg, Int.cast_natCast]
      field_simp
  · rw [factorialRatio_neg, ne_eq, inv_eq_zero] at h
    rw [factorialRatio_neg, Int.cast_neg, ← sub_eq_add_neg]
    rw [Int.cast_natCast] at h ⊢
    rcases le_total e d with hed | hed
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hed
      have key := factorialRatio_natCast_add_natCast (ℓ - (e + k : ℕ)) e k
      have h1 : ℓ - ((e + k : ℕ) : L) + e = ℓ - (k : ℤ) := by push_cast; ring
      have h2 : -((e + k : ℕ) : ℤ) + e = -k := by push_cast; ring
      rw [Nat.cast_add (R := ℤ), key] at h ⊢
      have h0 := left_ne_zero_of_mul h
      rw [← Nat.cast_add, h2, h1, factorialRatio_neg]
      field_simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hed
      have key := factorialRatio_natCast_add_natCast (ℓ - d) d k
      rw [Nat.cast_add, key, inv_mul_cancel_left₀ h, neg_add_cancel_left, sub_add_cancel]
  · exact factorialRatio_add_of_mul_nonneg ℓ (by rw [neg_mul_neg]; positivity)

/-- The **cocycle identity** `(ℓ + d + e)! / ℓ! = ((ℓ + d)! / ℓ!) ((ℓ + d + e)! / (ℓ + d)!)` for
integers `d` and `e`, if `ℓ` is not an integer. -/
theorem factorialRatio_add (ℓ : L) (hℓ : ∀ m : ℤ, ℓ + m ≠ 0) (d e : ℤ) :
    factorialRatio ℓ (d + e) = factorialRatio ℓ d * factorialRatio (ℓ + d) e :=
  factorialRatio_add_of_ne_zero (factorialRatio_ne_zero ℓ hℓ d) e

end TauCeti
