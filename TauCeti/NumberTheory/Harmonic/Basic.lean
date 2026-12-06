/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic facts about the harmonic numbers

Mathlib defines the harmonic number `harmonic n = ∑_{i < n} 1 / (i + 1)` as a rational number.
This file records its cast to a characteristic-zero division ring as the corresponding sum
(`TauCeti.cast_harmonic_eq_sum_range`), so that users need not unfold the definition, and as the
sum `∑_{0 < a ≤ n} 1 / a` (`TauCeti.cast_harmonic_eq_sum_Ioc`).

The harmonic numbers are nonnegative (`TauCeti.harmonic_nonneg`) and increase
(`TauCeti.harmonic_monotone`), and
`a - b ≤ a * (H_a - H_b)` for all natural `a` and `b`, that is, `H_a - H_b ≥ (a - b) / a` for
`a > 0` (`TauCeti.natCast_sub_le_mul_harmonic_sub`).
-/

public section

namespace TauCeti

/-- The harmonic number `H_n` cast to a characteristic-zero division ring is the sum
`∑_{i < n} 1 / (i + 1)` there. -/
theorem cast_harmonic_eq_sum_range {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    (harmonic n : K) = ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : K)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Finset.sum_range_succ, ih]

/-- The harmonic number `H_n` cast to a characteristic-zero division ring is the sum
`∑_{0 < a ≤ n} 1 / a` there. -/
theorem cast_harmonic_eq_sum_Ioc {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    (harmonic n : K) = ∑ a ∈ Finset.Ioc 0 n, (a : K)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Finset.sum_Ioc_succ_top n.zero_le, ih]

/-- The harmonic numbers increase. -/
theorem harmonic_monotone : Monotone harmonic :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)

/-- The harmonic numbers are nonnegative. -/
theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  simpa using harmonic_monotone n.zero_le

/-- For natural numbers `a` and `b`, the difference `H_a - H_b` is at least `(a - b) / a`;
this is stated without division, so that it also holds for `a = 0`. -/
theorem natCast_sub_le_mul_harmonic_sub (a b : ℕ) :
    (a : ℚ) - b ≤ a * (harmonic a - harmonic b) := by
  rcases le_total b a with hba | hab
  · induction a, hba using Nat.le_induction with
    | base => simp
    | succ a hba ih =>
      have h := sub_nonneg.2 (harmonic_monotone hba)
      rw [harmonic_succ]
      push_cast
      field_simp
      linarith
  · induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h : (a : ℚ) * ((b + 1 : ℕ) : ℚ)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact_mod_cast hab.trans b.le_succ
      rw [harmonic_succ, sub_add_eq_sub_sub, mul_sub]
      push_cast at h ⊢
      linarith

end TauCeti
