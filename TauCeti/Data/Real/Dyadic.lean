/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dyadic real numbers

A real number is *dyadic* (`Real.IsDyadic`) when it is `a / 2 ^ n` for an integer `a` and a
natural number `n`. Dyadic numbers contain the integers and the integer powers of `2`, and are
closed under addition, negation, subtraction, multiplication, multiplication by integer powers of
`2` and division by powers of `2`.

Dyadic numbers are the breakpoints of the piecewise linear maps of Thompson's group `F`, and the
endpoints of the intervals `[a / 2 ^ n, (a + 1) / 2 ^ n]` of dyadic subdivisions of `[0, 1]`.
-/

public section

namespace Real

/-- A real number is *dyadic* when it is `a / 2 ^ n` with `a : ℤ` and `n : ℕ`. -/
def IsDyadic (t : ℝ) : Prop :=
  ∃ (a : ℤ) (n : ℕ), t = a / 2 ^ n

theorem isDyadic_iff {t : ℝ} : t.IsDyadic ↔ ∃ (a : ℤ) (n : ℕ), t = a / 2 ^ n :=
  Iff.rfl

@[simp]
theorem isDyadic_intCast (a : ℤ) : (a : ℝ).IsDyadic :=
  ⟨a, 0, by simp⟩

@[simp]
theorem isDyadic_natCast (a : ℕ) : (a : ℝ).IsDyadic := by
  exact_mod_cast isDyadic_intCast a

@[simp]
theorem isDyadic_zero : (0 : ℝ).IsDyadic := by
  exact_mod_cast isDyadic_intCast 0

@[simp]
theorem isDyadic_one : (1 : ℝ).IsDyadic := by
  exact_mod_cast isDyadic_intCast 1

@[simp]
theorem isDyadic_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : ℝ).IsDyadic :=
  isDyadic_natCast n

namespace IsDyadic

variable {s t : ℝ}

/-- Dyadic numbers are closed under negation. -/
theorem neg (ht : t.IsDyadic) : (-t).IsDyadic := by
  obtain ⟨a, n, rfl⟩ := ht
  exact ⟨-a, n, by push_cast; ring⟩

/-- Dyadic numbers are closed under addition. -/
theorem add (hs : s.IsDyadic) (ht : t.IsDyadic) : (s + t).IsDyadic := by
  obtain ⟨a, m, rfl⟩ := hs
  obtain ⟨b, n, rfl⟩ := ht
  exact ⟨a * 2 ^ n + b * 2 ^ m, m + n, by push_cast; field_simp; ring⟩

/-- Dyadic numbers are closed under subtraction. -/
theorem sub (hs : s.IsDyadic) (ht : t.IsDyadic) : (s - t).IsDyadic := by
  simpa [sub_eq_add_neg] using hs.add ht.neg

/-- Dyadic numbers are closed under multiplication. -/
theorem mul (hs : s.IsDyadic) (ht : t.IsDyadic) : (s * t).IsDyadic := by
  obtain ⟨a, m, rfl⟩ := hs
  obtain ⟨b, n, rfl⟩ := ht
  exact ⟨a * b, m + n, by push_cast; rw [pow_add]; ring⟩

/-- Dyadic numbers are closed under multiplication by integer powers of `2`. -/
theorem two_zpow_mul (ht : t.IsDyadic) (k : ℤ) : ((2 : ℝ) ^ k * t).IsDyadic := by
  obtain ⟨a, n, rfl⟩ := ht
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨a * 2 ^ m, n, by push_cast; rw [zpow_natCast]; ring⟩
  · exact ⟨a, m + n, by rw [zpow_neg, zpow_natCast, pow_add]; field_simp⟩

/-- Dyadic numbers are closed under division by powers of `2`. -/
theorem div_two_pow (ht : t.IsDyadic) (n : ℕ) : (t / 2 ^ n).IsDyadic := by
  simpa [div_eq_inv_mul] using ht.two_zpow_mul (-n)

end IsDyadic

/-- Integer powers of `2` are dyadic. -/
@[simp]
theorem isDyadic_two_zpow (k : ℤ) : ((2 : ℝ) ^ k).IsDyadic := by
  simpa using isDyadic_one.two_zpow_mul k

/-- Powers of `2` are dyadic. -/
@[simp]
theorem isDyadic_two_pow (n : ℕ) : ((2 : ℝ) ^ n).IsDyadic := by
  exact_mod_cast isDyadic_two_zpow n

end Real
