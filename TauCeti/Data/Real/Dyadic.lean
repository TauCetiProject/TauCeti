/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic real numbers

A real number is *dyadic* (`Real.IsDyadic`) when it is `a / 2 ^ n` for an integer `a` and a
natural number `n`. Dyadic numbers contain the integers and the integer powers of `2`, and are
closed under addition, negation, subtraction, multiplication, multiplication by integer powers of
`2` and division by powers of `2`. There is a dyadic number between any two real numbers.

Dyadic numbers are the breakpoints of the piecewise linear maps of Thompson's group `F`, and the
endpoints of the intervals `[a / 2 ^ n, (a + 1) / 2 ^ n]` of dyadic subdivisions of `[0, 1]`.
A standard dyadic interval (`Real.IsDyadicInterval`) has consecutive grid points as endpoints.
Both halves are standard, and a shorter standard interval cannot straddle its midpoint, so two
adjacent standard intervals with a standard union are its halves. The ratio of the lengths of two
standard intervals is a power of `2`.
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

/-- A dyadic number is a multiple of `1 / 2 ^ n` for every large enough `n`. -/
theorem eventually_exists_mul_two_pow_eq (ht : t.IsDyadic) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ c : ℤ, t * 2 ^ n = c := by
  obtain ⟨a, m, rfl⟩ := ht
  refine Filter.eventually_atTop.2 ⟨m, fun n hn ↦ ⟨a * 2 ^ (n - m), ?_⟩⟩
  rw [← pow_sub_mul_pow (2 : ℝ) hn]
  push_cast
  field_simp

end IsDyadic

/-- Integer powers of `2` are dyadic. -/
@[simp]
theorem isDyadic_two_zpow (k : ℤ) : ((2 : ℝ) ^ k).IsDyadic := by
  simpa using isDyadic_one.two_zpow_mul k

/-- Powers of `2` are dyadic. -/
@[simp]
theorem isDyadic_two_pow (n : ℕ) : ((2 : ℝ) ^ n).IsDyadic := by
  exact_mod_cast isDyadic_two_zpow n

/-- Between two real numbers there is a dyadic number. -/
theorem exists_isDyadic_btwn {a b : ℝ} (h : a < b) : ∃ t : ℝ, t.IsDyadic ∧ a < t ∧ t < b := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b - a)⁻¹ one_lt_two
  obtain ⟨z, hz⟩ := exists_div_btwn (n := 2 ^ n) h (by exact_mod_cast hn)
  exact ⟨z / 2 ^ n, ⟨z, n, rfl⟩, by exact_mod_cast hz⟩

/-- A standard dyadic interval has consecutive endpoints on a grid of mesh `1 / 2 ^ n`. -/
def IsDyadicInterval (a b : ℝ) : Prop :=
  ∃ (k : ℤ) (n : ℕ), a = k / 2 ^ n ∧ b = (k + 1 : ℝ) / 2 ^ n

theorem isDyadicInterval_iff {a b : ℝ} :
    IsDyadicInterval a b ↔ ∃ (k : ℤ) (n : ℕ), a = k / 2 ^ n ∧ b = (k + 1 : ℝ) / 2 ^ n :=
  Iff.rfl

@[simp]
theorem isDyadicInterval_zero_one : IsDyadicInterval 0 1 :=
  ⟨0, 0, by simp, by simp⟩

namespace IsDyadicInterval

variable {a b c d : ℝ}

theorem lt (h : IsDyadicInterval a b) : a < b := by
  obtain ⟨k, n, rfl, rfl⟩ := h
  exact div_lt_div_of_pos_right (lt_add_one _) (pow_pos zero_lt_two _)

theorem isDyadic_left (h : IsDyadicInterval a b) : a.IsDyadic := by
  obtain ⟨k, n, ha, -⟩ := h
  exact ⟨k, n, ha⟩

theorem isDyadic_right (h : IsDyadicInterval a b) : b.IsDyadic := by
  obtain ⟨k, n, -, hb⟩ := h
  exact ⟨k + 1, n, by simpa using hb⟩

/-- Bisecting a standard dyadic interval gives two standard dyadic intervals. -/
theorem halves (h : IsDyadicInterval a b) :
    IsDyadicInterval a ((a + b) / 2) ∧ IsDyadicInterval ((a + b) / 2) b := by
  obtain ⟨k, n, rfl, rfl⟩ := h
  refine ⟨⟨2 * k, n + 1, ?_, ?_⟩, ⟨2 * k + 1, n + 1, ?_, ?_⟩⟩ <;>
    push_cast <;> rw [pow_succ] <;> ring

/-- A grid point cannot lie strictly inside a standard interval of at most the grid mesh. -/
theorem le_div_two_pow_or_div_two_pow_le_of_sub_le (h : IsDyadicInterval a b) {n : ℕ}
    (hlen : b - a ≤ 1 / 2 ^ n) (j : ℤ) :
    b ≤ j / 2 ^ n ∨ (j : ℝ) / 2 ^ n ≤ a := by
  obtain ⟨k, m, rfl, rfl⟩ := h
  rw [← sub_div, add_sub_cancel_left] at hlen
  have hnm : n ≤ m := (one_div_pow_strictAnti (one_lt_two : (1 : ℝ) < 2)).le_iff_ge.mp hlen
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have heq : (j : ℝ) / 2 ^ n = ↑(j * 2 ^ r : ℤ) / (2 : ℝ) ^ (n + r) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [heq]
  rcases lt_or_ge k (j * 2 ^ r) with hj | hj
  · exact .inl (div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt hj)
      (pow_nonneg zero_le_two _))
  · exact .inr (div_le_div_of_nonneg_right (by exact_mod_cast hj) (pow_nonneg zero_le_two _))

/-- A shorter standard dyadic interval lies on one side of the midpoint. -/
theorem le_add_div_two_or_add_div_two_le (h : IsDyadicInterval a b) (hcd : IsDyadicInterval c d)
    (hlen : d - c < b - a) : d ≤ (a + b) / 2 ∨ (a + b) / 2 ≤ c := by
  obtain ⟨k, n, rfl, rfl⟩ := h
  rw [← sub_div, add_sub_cancel_left] at hlen
  have hle : d - c ≤ 1 / 2 ^ (n + 1) := by
    obtain ⟨j, m, rfl, rfl⟩ := hcd
    rw [← sub_div, add_sub_cancel_left] at hlen ⊢
    exact one_div_pow_le_one_div_pow_of_le one_le_two
      ((one_div_pow_strictAnti (one_lt_two : (1 : ℝ) < 2)).lt_iff_gt.mp hlen)
  have heq : ((k : ℝ) / 2 ^ n + (k + 1 : ℝ) / 2 ^ n) / 2 =
      ↑(2 * k + 1 : ℤ) / (2 : ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ]
    ring
  rw [heq]
  exact hcd.le_div_two_pow_or_div_two_pow_le_of_sub_le hle _

/-- If two adjacent standard dyadic intervals have a standard dyadic interval as their union, then
they are its halves. -/
theorem eq_add_div_two (hab : IsDyadicInterval a b) (hbc : IsDyadicInterval b c)
    (hac : IsDyadicInterval a c) : b = (a + c) / 2 := by
  have h₁ := hac.le_add_div_two_or_add_div_two_le hab (by linarith [hbc.lt])
  have h₂ := hac.le_add_div_two_or_add_div_two_le hbc (by linarith [hab.lt])
  have := hab.lt
  have := hbc.lt
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> linarith

/-- The ratio of the lengths of two standard dyadic intervals is a power of `2`. -/
theorem exists_div_eq_two_zpow (hab : IsDyadicInterval a b) (hcd : IsDyadicInterval c d) :
    ∃ k : ℤ, (d - c) / (b - a) = (2 : ℝ) ^ k := by
  obtain ⟨i, m, rfl, rfl⟩ := hab
  obtain ⟨j, n, rfl, rfl⟩ := hcd
  refine ⟨m - n, ?_⟩
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  field_simp
  ring

end IsDyadicInterval

end Real
