/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Rat.Cast.CharZero

import Mathlib.Tactic.LinearCombination

/-!
# Integer casts in a ring of characteristic zero

In a ring of characteristic zero the integers embed injectively, so the image of a nonzero integer
is nonzero. Consequently an `n`-th root (`n ≠ 0`) of a nonzero integer is itself nonzero; for
example, a square root of a nonzero integer in a number field. In a domain of characteristic zero,
a nonzero element `x` is not an integer multiple of `2 x`, since `2 k - 1` is never zero; for
example, `π ∉ 2π ℤ`. In a field of characteristic zero, a half-odd number `m + 1/2` is not an
integer, since `2 m + 1` is odd. More generally, a rational number maps into the integer
subring of a characteristic-zero division ring exactly when its reduced denominator is one.

## Main results

* `TauCeti.ne_zero_of_pow_eq_intCast`: in characteristic zero, an `n`-th root (`n ≠ 0`) of a
  nonzero integer is nonzero.
* `TauCeti.self_ne_two_mul_self_mul_intCast`: a nonzero `x` is not an integer multiple of `2 x`.
* `TauCeti.intCast_add_one_half_ne_intCast`: `m + 1/2` is not an integer.
-/

public section

namespace TauCeti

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

/-- In a field of characteristic zero, the half-odd number `m + 1/2` is not an integer. -/
theorem intCast_add_one_half_ne_intCast {K : Type*} [Field K] [CharZero K] (m k : ℤ) :
    (m : K) + 1 / 2 ≠ k := fun h ↦ by
  have h' : (2 * m + 1 : ℤ) = 2 * k := by exact_mod_cast (by linear_combination 2 * h :
    2 * (m : K) + 1 = 2 * k)
  omega

/-- A rational number maps into the integer subring of a characteristic-zero division ring
exactly when its reduced denominator is one. -/
@[simp high]
theorem ratCast_mem_intCast_range_iff {K : Type*} [DivisionRing K] [CharZero K] (q : ℚ) :
    (q : K) ∈ (Int.castRingHom K).range ↔ q.den = 1 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := RingHom.mem_range.mp h
    have hq : (m : ℚ) = q := Rat.cast_injective (α := K) (by simpa only [eq_intCast,
      Rat.cast_intCast] using hm)
    rw [← hq, Rat.den_intCast]
  · intro h
    refine RingHom.mem_range.mpr ⟨q.num, ?_⟩
    simpa only [eq_intCast, Rat.cast_intCast] using
      congrArg (fun t : ℚ ↦ (t : K)) (Rat.intCast_num_of_den_eq_one h)

/-- The reciprocal of a natural number is in the integer subring precisely for zero and one. -/
@[simp high]
theorem inv_natCast_mem_intCast_range_iff {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    (n : K)⁻¹ ∈ (Int.castRingHom K).range ↔ n ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h := ratCast_mem_intCast_range_iff (K := K) (n : ℚ)⁻¹
    rw [Rat.cast_inv, Rat.cast_natCast, Rat.inv_natCast_den_of_pos hn] at h
    exact h.trans (by omega)

end TauCeti
