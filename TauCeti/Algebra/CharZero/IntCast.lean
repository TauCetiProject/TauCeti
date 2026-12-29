/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Integer casts in a ring of characteristic zero

In a ring of characteristic zero the integers embed injectively, so the image of a nonzero integer
is nonzero. Consequently an `n`-th root (`n ≠ 0`) of a nonzero integer is itself nonzero; for
example, a square root of a nonzero integer in a number field. In a domain of characteristic zero,
a nonzero element `x` is not an integer multiple of `2 x`, since `2 k - 1` is never zero; for
example, `π ∉ 2π ℤ`. In a division ring of characteristic zero, a half-odd number `m + 1/2` is
not an integer, since `2 m + 1` is odd. Even with zero divisors, integer multiples of each nonzero
element are infinite in number if the additive group is torsion-free.

In any commutative additive group with one, an element that is not a natural step `x - l` below `x`
either differs from `x` by no integer, or lies a positive integer above `x`.

## Main results

* `TauCeti.infinite_range_intCast_mul`: a nonzero step gives infinitely many integer multiples
  when the additive group is torsion-free.
* `TauCeti.ne_zero_of_pow_eq_intCast`: in characteristic zero, an `n`-th root (`n ≠ 0`) of a
  nonzero integer is nonzero.
* `TauCeti.self_ne_two_mul_self_mul_intCast`: a nonzero `x` is not an integer multiple of `2 x`.
* `TauCeti.intCast_add_one_half_ne_intCast`: `m + 1/2` is not an integer.
* `TauCeti.forall_sub_ne_intCast_or_exists_nat_eq_sub_one_sub`: if `y` is not of the form `x - l`
  with `l` a natural number, then `y - x` is not an integer or `x` is a natural step below `y - 1`.
-/

public section

namespace TauCeti

/-- A nonzero element of a ring with torsion-free additive group has infinitely many
distinct integer multiples. No cancellation of ring elements is needed. -/
theorem infinite_range_intCast_mul {R : Type*} [NonAssocRing R] [HasUniqueDiv R]
    {r : R} (hr : r ≠ 0) : (Set.range fun n : ℤ ↦ (n : R) * r).Infinite := by
  simpa only [zsmul_eq_mul] using
    Set.infinite_range_of_injective (IsAddTorsionFree.zsmul_left_injective hr)

/-- In characteristic zero, an `n`-th root of a nonzero integer, for `n ≠ 0`, is nonzero. -/
theorem ne_zero_of_pow_eq_intCast {K : Type*} [Ring K] [CharZero K] {x : K} {n : ℕ} {c : ℤ}
    (hn : n ≠ 0) (hx : x ^ n = algebraMap ℤ K c) (hc : c ≠ 0) : x ≠ 0 :=
  ne_zero_pow hn <| by rwa [hx, eq_intCast, Int.cast_ne_zero]

/-- In a domain of characteristic zero, a nonzero element `x` is not an integer multiple of
`2 x`. -/
theorem self_ne_two_mul_self_mul_intCast {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {x : R} (hx : x ≠ 0) (k : ℤ) : x ≠ 2 * x * k := fun h ↦ by
  have h₁ : x * ((2 * k - 1 : ℤ) : R) = 0 := by push_cast; linear_combination -h
  have h₂ : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast (mul_eq_zero.1 h₁).resolve_left hx
  omega

/-- In a division ring of characteristic zero, the half-odd number `m + 1/2` is not an
integer. -/
theorem intCast_add_one_half_ne_intCast {K : Type*} [DivisionRing K] [CharZero K] (m k : ℤ) :
    (m : K) + 1 / 2 ≠ k := fun h ↦ by
  have h₂ : (m : K) * 2 + 1 = k * 2 := by rw [← h, add_mul, div_mul_cancel₀ _ two_ne_zero]
  have h' : (m * 2 + 1 : ℤ) = k * 2 := by exact_mod_cast h₂
  omega

/-- If `y` differs from every `x - l`, `l ∈ ℕ`, then either `y - x` is not an integer, or it is a
positive integer, so that `x` is a natural step below `y - 1`. -/
theorem forall_sub_ne_intCast_or_exists_nat_eq_sub_one_sub {R : Type*} [AddCommGroupWithOne R]
    {x y : R} (h : ∀ l : ℕ, y ≠ x - l) :
    (∀ k : ℤ, y - x ≠ k) ∨ ∃ l : ℕ, x = y - 1 - l := by
  refine or_iff_not_imp_left.2 fun hy ↦ ?_
  push Not at hy
  obtain ⟨k, hk⟩ := hy
  rw [sub_eq_iff_eq_add] at hk
  obtain ⟨l, rfl | rfl⟩ := k.eq_nat_or_neg
  · obtain _ | l := l
    · exact (h 0 (by simpa using hk)).elim
    · exact ⟨l, by rw [hk]; push_cast; abel⟩
  · exact (h l (by rw [hk]; push_cast; abel)).elim

end TauCeti
