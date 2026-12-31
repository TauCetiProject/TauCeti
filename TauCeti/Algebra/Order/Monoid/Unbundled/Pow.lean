/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Scalar and power bounds in ordered monoids

This file contains monotonicity and exponent bookkeeping for natural scalar multiples and powers
in ordered monoids. The power bound turns valuation estimates for exponential and logarithm
coefficients into geometric decay on deep ideals.

## Main results

* `TauCeti.nsmul_strictMono_of_pos`: natural scalar multiplication by a positive element is
  strictly monotone.
* `TauCeti.pow_mul_le_mul_pow`: an inequality `a * b ≤ b * c` iterates to
  `a ^ n * b ≤ b * c ^ n`.
* `TauCeti.pow_mul_pow_le_of_le`: bounds a product of powers using a bound `t ≤ γ ^ i` and
  inequalities between the exponents.
* `TauCeti.mem_Ioo_of_sq_eq_mul`, `TauCeti.mem_Ioo_of_two_nsmul_eq_add`: an element whose square is
  `a * b` (whose double is `a + b`) lies strictly between `a` and `b`.
* `TauCeti.denselyOrdered_of_forall_isSquare`, `TauCeti.denselyOrdered_of_forall_even`: a linearly
  ordered monoid in which every element is a square (is a double) is densely ordered.
-/

public section

namespace TauCeti

/-- In a preordered additive group with monotone left addition, natural scalar multiplication by
a positive element is strictly monotone. -/
theorem nsmul_strictMono_of_pos {A : Type*} [AddGroup A] [Preorder A] [AddLeftMono A] {a : A}
    (ha : 0 < a) : StrictMono fun n : ℕ ↦ n • a :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [succ_nsmul]
    apply lt_of_le_not_ge (le_add_of_nonneg_right ha.le)
    intro h
    exact not_le_of_gt ha (by simpa using h)

/-- In a preordered monoid with monotone multiplication, `a * b ≤ b * c` implies
`a ^ n * b ≤ b * c ^ n`. -/
theorem pow_mul_le_mul_pow {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]
    {a b c : M} (h : a * b ≤ b * c) (n : ℕ) : a ^ n * b ≤ b * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a ^ (n + 1) * b = a ^ n * (a * b) := by rw [pow_succ, mul_assoc]
      _ ≤ a ^ n * (b * c) := by gcongr
      _ = a ^ n * b * c := (mul_assoc _ _ _).symm
      _ ≤ b * c ^ n * c := by gcongr
      _ = b * c ^ (n + 1) := by rw [mul_assoc, pow_succ]

/-- If `γ ≤ 1`, `t ≤ γ ^ i`, `e ≤ d * i` and `d * q < m`, then
`t ^ (m * d) * γ ^ (d * i - e) ≤ t ^ d * (γ ^ (d * i - e)) ^ m * γ ^ (d * (e * q))`. -/
theorem pow_mul_pow_le_of_le {M : Type*} [CommMonoid M] [Preorder M] [MulLeftMono M]
    {γ t : M} (hγ : γ ≤ 1) {d e i m q : ℕ} (ht : t ≤ γ ^ i) (hi : e ≤ d * i) (hq : d * q < m) :
    t ^ (m * d) * γ ^ (d * i - e) ≤ t ^ d * (γ ^ (d * i - e)) ^ m * γ ^ (d * (e * q)) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, d * i = s + e := ⟨d * i - e, by omega⟩
  rw [hs, Nat.add_sub_cancel]
  have hexp : s * (m + 1) + d * (e * q) ≤ i * m * d + s := by
    have : e * (d * q) ≤ e * m := Nat.mul_le_mul_left e (by omega)
    nlinarith
  calc t ^ ((m + 1) * d) * γ ^ s = t ^ d * t ^ (m * d) * γ ^ s := by
        rw [add_mul, one_mul, pow_add, mul_comm (t ^ (m * d))]
    _ ≤ t ^ d * (γ ^ i) ^ (m * d) * γ ^ s := by
        gcongr
    _ = t ^ d * γ ^ (i * m * d + s) := by
        rw [← pow_mul, mul_assoc, ← pow_add, ← mul_assoc i]
    _ ≤ t ^ d * γ ^ (s * (m + 1) + d * (e * q)) :=
        mul_le_mul_right (pow_le_pow_right_of_le_one hγ hexp) _
    _ = t ^ d * (γ ^ s) ^ (m + 1) * γ ^ (d * (e * q)) := by
        rw [pow_add, ← pow_mul, mul_assoc]

/-- An element whose square is `a * b` lies strictly between `a` and `b`. -/
@[to_additive mem_Ioo_of_two_nsmul_eq_add
/-- An element whose double is `a + b` lies strictly between `a` and `b`. -/]
theorem mem_Ioo_of_sq_eq_mul {M : Type*} [Monoid M] [LinearOrder M] [MulLeftStrictMono M]
    [MulRightStrictMono M] {a b m : M} (hab : a < b) (hm : m ^ 2 = a * b) : m ∈ Set.Ioo a b :=
  have := mulLeftMono_of_mulLeftStrictMono M
  have := mulRightMono_of_mulRightStrictMono M
  ⟨lt_of_pow_lt_pow_left 2 (by simpa only [hm, sq] using mul_lt_mul_right hab a),
    lt_of_pow_lt_pow_left 2 (by simpa only [hm, sq] using mul_lt_mul_left hab b)⟩

/-- A linearly ordered monoid with strictly monotone multiplication in which every element is a
square is densely ordered. -/
@[to_additive
/-- A linearly ordered additive monoid with strictly monotone addition in which every element is a
double is densely ordered. -/]
theorem denselyOrdered_of_forall_isSquare {M : Type*} [Monoid M] [LinearOrder M]
    [MulLeftStrictMono M] [MulRightStrictMono M] (h : ∀ x : M, IsSquare x) : DenselyOrdered M where
  dense a b hab :=
    let ⟨m, hm⟩ := (h (a * b)).exists_sq
    ⟨m, mem_Ioo_of_sq_eq_mul hab hm.symm⟩

end TauCeti
