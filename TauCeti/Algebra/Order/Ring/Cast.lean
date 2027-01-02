/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Order.Interval.Set.Defs

/-!
# Order properties of natural and integer casts

In an ordered additive group with one and `0 ≤ 1`, the integer cast is monotone
(`Int.cast_mono`) and additive, so it bundles as an order-preserving additive monoid
homomorphism `Int.castOrderAddMonoidHom R : ℤ →+o R`. This lets APIs that change coefficients
along a map `K →+o L` read integer data in `R`, for example in `ℚ` or `ℝ`.

In a strict ordered ring, translation by a multiple of `n` never moves a point from one interval
`(a, a + 1)` to another with `a < n`: for naturals `a, b < n` and an integer `m`, `x ∈ (a, a + 1)`
and `x + n m ∈ (b, b + 1)` force `a = b` (`Nat.eq_of_mem_Ioo_of_add_mul_mem_Ioo`).

For `k ≥ 1` and `x ≥ 0`, the cast of the truncated difference `n + 1 - k`, multiplied by `x`, is
within `k x` of `n x` (`Nat.abs_cast_add_one_sub_mul_sub_le`).
-/

public section

namespace Int

variable (R : Type*) [AddCommGroupWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R]

/-- The integer cast into an ordered additive group with one and `0 ≤ 1`, as an order-preserving
additive monoid homomorphism. -/
def castOrderAddMonoidHom : ℤ →+o R :=
  .mk' Int.cast cast_mono cast_add

@[simp]
theorem coe_castOrderAddMonoidHom : ⇑(castOrderAddMonoidHom R) = Int.cast :=
  (rfl)

end Int

section StrictOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Two naturals `a, b < n` with `a < x < a + 1` and `b < x + n m < b + 1` for an integer `m` are
equal: `b - a - n m` is an integer strictly between `-1` and `1`, so `b - a` is a multiple of `n`
strictly between `-n` and `n`. -/
theorem Nat.eq_of_mem_Ioo_of_add_mul_mem_Ioo {n a b : ℕ} (ha : a < n) (hb : b < n) {x : R}
    (m : ℤ) (hx : x ∈ Set.Ioo (a : R) (a + 1)) (hx' : x + n * m ∈ Set.Ioo (b : R) (b + 1)) :
    a = b := by
  have h₀ : ((a + n * m : ℤ) : R) < (b + 1 : ℤ) := by
    push_cast
    exact (add_lt_add_left hx.1 _).trans hx'.2
  have h₁ : ((b : ℤ) : R) < (a + 1 + n * m : ℤ) := by
    push_cast
    exact hx'.1.trans (add_lt_add_left hx.2 _)
  rw [Int.cast_lt] at h₀ h₁
  have hd : (b : ℤ) - a = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := n) ⟨m, by omega⟩ (abs_lt.2 ⟨by omega, by omega⟩)
  omega

end StrictOrderedRing

/-- For `k ≥ 1` and `x ≥ 0`, replacing `n x` by `(n + 1 - k) x`, with truncated subtraction, changes
the distance to `c` by at most `k x`. -/
theorem Nat.abs_cast_add_one_sub_mul_sub_le {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n k : ℕ} (hk : 1 ≤ k) {x : R} (hx : 0 ≤ x) (c : R) :
    |((n + 1 - k : ℕ) : R) * x - c| ≤ |n * x - c| + k * x := by
  have h1 : ((n + 1 - k : ℕ) : R) ≤ n := by exact_mod_cast (by omega : n + 1 - k ≤ n)
  have h2 : (n : R) - (n + 1 - k : ℕ) ≤ k :=
    sub_le_iff_le_add'.2 (by exact_mod_cast (by omega : n ≤ n + 1 - k + k))
  refine (abs_sub_le _ (n * x) _).trans ?_
  rw [add_comm, abs_sub_comm _ (n * x), ← sub_mul,
    abs_of_nonneg (mul_nonneg (sub_nonneg.2 h1) hx)]
  gcongr

/-- For an integer `n` and a coefficient `b` of absolute value at most one, the quadratic
`n² + bn` is bounded below by `n² - |n|` and hence is nonnegative. -/
theorem Int.sq_sub_abs_le_sq_add_mul {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (n : ℤ) {b : R} (hb : |b| ≤ 1) :
    (n : R) ^ 2 - |(n : R)| ≤ (n : R) ^ 2 + b * n ∧ 0 ≤ (n : R) ^ 2 + b * n := by
  have h : |b * n| ≤ |(n : R)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hb
  have h' : (n : R) ^ 2 - |(n : R)| ≤ (n : R) ^ 2 + b * n := by
    rw [sub_eq_add_neg]
    exact add_le_add_right ((neg_le_neg h).trans (neg_abs_le _)) _
  refine ⟨h', le_trans (sub_nonneg.mpr ?_) h'⟩
  simpa only [abs_eq_max_neg, Int.cast_mono.map_max, Int.cast_neg, Int.cast_pow] using
    Int.cast_mono (R := R) (show |n| ≤ n ^ 2 from sq_abs n ▸ Int.le_self_sq |n|)
