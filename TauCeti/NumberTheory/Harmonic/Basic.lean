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
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic facts about the harmonic numbers

Mathlib defines the harmonic number `harmonic n = ∑_{i < n} 1 / (i + 1)` as a rational number.
This file records its cast to a characteristic-zero division ring as the corresponding sum
(`TauCeti.cast_harmonic_eq_sum_range`), so that users need not unfold the definition, and as the
sum `∑_{0 < a ≤ n} 1 / a` (`TauCeti.cast_harmonic_eq_sum_Ioc`), or the reflected sum
`∑_{j ≤ n} 1 / (n - j)` whose term `j = n` is `0⁻¹ = 0`
(`TauCeti.cast_harmonic_eq_sum_range_succ_inv_sub`). For `a ≤ b`, the difference
`H_b - H_a` is the sum `∑_{a < k ≤ b} 1 / k` (`TauCeti.cast_harmonic_sub_harmonic_eq_sum_Ioc`).

The harmonic numbers are nonnegative (`TauCeti.harmonic_nonneg`) and increase
(`TauCeti.harmonic_monotone`), and
`a - b ≤ a * (H_a - H_b)` for all natural `a` and `b`, that is, `H_a - H_b ≥ (a - b) / a` for
`a > 0` (`TauCeti.natCast_sub_le_mul_harmonic_sub`). The first `n` harmonic numbers sum to
`n H_n - n` (`TauCeti.sum_range_harmonic`), so the differences `H_n - H_i` over `i < n` sum to `n`
(`TauCeti.sum_range_harmonic_sub_harmonic`), and their squares sum to `2 n - H_n`
(`TauCeti.sum_range_harmonic_sub_harmonic_sq`).

The alternating binomial sum `∑_{1 ≤ j ≤ n} (−1)^{j−1} C(n, j) / j` equals `H_n`
(`TauCeti.ratCast_harmonic_eq_sum_range_choose`); this identity is adapted from
`GeneralizedExpIntegral.sum_choose_harmonic` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/IncompleteGamma/ExponentialIntegral/RepresentationsAndContinuation.lean`.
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

/-- The harmonic number `H_n` cast to a characteristic-zero division ring is the reflected sum
`∑_{j ≤ n} 1 / (n - j)` there, whose term `j = n` is `0⁻¹ = 0`. -/
theorem cast_harmonic_eq_sum_range_succ_inv_sub {K : Type*} [DivisionRing K] [CharZero K]
    (n : ℕ) : (harmonic n : K) = ∑ j ∈ Finset.range (n + 1), ((n : K) - j)⁻¹ := by
  rw [Finset.sum_range_succ, sub_self, inv_zero, add_zero, ← Finset.sum_range_reflect,
    cast_harmonic_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [sub_sub, sub_sub_cancel, add_comm]

/-- For `a ≤ b`, the difference of harmonic numbers `H_b - H_a`, cast to a characteristic-zero
division ring, is the sum `∑_{a < k ≤ b} 1 / k` there. -/
theorem cast_harmonic_sub_harmonic_eq_sum_Ioc {K : Type*} [DivisionRing K] [CharZero K] {a b : ℕ}
    (hab : a ≤ b) : (harmonic b : K) - harmonic a = ∑ k ∈ Finset.Ioc a b, (k : K)⁻¹ := by
  rw [cast_harmonic_eq_sum_Ioc, cast_harmonic_eq_sum_Ioc,
    ← Finset.sum_Ioc_consecutive _ a.zero_le hab, add_sub_cancel_left]

/-- The harmonic numbers increase. -/
theorem harmonic_monotone : Monotone harmonic :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)

/-- The harmonic numbers are nonnegative. -/
theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  simpa using harmonic_monotone n.zero_le

/-- The first `n` harmonic numbers sum to `∑_{i < n} H_i = n H_n - n`. -/
theorem sum_range_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, harmonic i = n * harmonic n - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    field_simp
    ring

/-- The differences `H_n - H_i` over `i < n` sum to `n`: each `1 / (j + 1)` with `j < n` occurs in
the `j + 1` differences with `i ≤ j`. -/
theorem sum_range_harmonic_sub_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, (harmonic n - harmonic i) = n := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, sum_range_harmonic, nsmul_eq_mul]
  ring

/-- The squared differences `(H_n - H_i)²` over `i < n` sum to `2 n - H_n`. Since `H_n / n → 0`,
their mean tends to `2`. -/
theorem sum_range_harmonic_sub_harmonic_sq (n : ℕ) :
    ∑ i ∈ Finset.range n, (harmonic n - harmonic i) ^ 2 = 2 * n - harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ i ∈ Finset.range (n + 1), (harmonic n - harmonic i) = n := by
      rw [Finset.sum_range_succ, sum_range_harmonic_sub_harmonic, sub_self, add_zero]
    have h2 : ∑ i ∈ Finset.range (n + 1), (harmonic n - harmonic i) ^ 2 = 2 * n - harmonic n := by
      rw [Finset.sum_range_succ, ih, sub_self]
      ring
    calc ∑ i ∈ Finset.range (n + 1), (harmonic (n + 1) - harmonic i) ^ 2
        = ∑ i ∈ Finset.range (n + 1), ((harmonic n - harmonic i) ^ 2 +
            2 * ((n + 1 : ℕ) : ℚ)⁻¹ * (harmonic n - harmonic i) + (((n + 1 : ℕ) : ℚ)⁻¹) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [harmonic_succ]
          ring
      _ = 2 * ((n + 1 : ℕ) : ℚ) - harmonic (n + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, harmonic_succ]
          field_simp
          push_cast
          ring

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

/-- The harmonic number `H_n` is the alternating binomial sum
`∑_{1 ≤ j ≤ n} (−1)^{j−1} C(n, j) / j`, here written with `j + 1` in place of `j`, in any
characteristic-zero division ring. -/
theorem ratCast_harmonic_eq_sum_range_choose {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    (harmonic n : K) = ∑ j ∈ Finset.range n, (-1) ^ j * (n.choose (j + 1) : K) / (j + 1) := by
  suffices h : harmonic n = ∑ j ∈ Finset.range n, (-1) ^ j * (n.choose (j + 1) : ℚ) / (j + 1) by
    rw [h, Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_add, Rat.cast_natCast]
  induction n with
  | zero => simp
  | succ n ih =>
    -- `∑_{j ≤ n} (−1)^j C(n + 1, j + 1) = 1`, from the vanishing alternating row sum
    have halt : ∑ j ∈ Finset.range (n + 1), (-1) ^ j * ((n + 1).choose (j + 1) : ℚ) = 1 := by
      have h := Int.alternating_sum_range_choose (n := n + 1)
      rw [ite_eq_right_iff.2 fun h => absurd h n.succ_ne_zero, Finset.sum_range_succ'] at h
      have h' : ∑ j ∈ Finset.range (n + 1), (-1) ^ j * ((n + 1).choose (j + 1) : ℤ) = 1 := by
        simp only [pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, pow_zero,
          Nat.choose_zero_right, Nat.cast_one] at h
        linarith
      exact_mod_cast h'
    -- `C(n, j) / (j + 1) = C(n + 1, j + 1) / (n + 1)`
    have hshift : ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (n.choose j : ℚ) / (j + 1) =
        ((n : ℚ) + 1)⁻¹ := by
      have hc (j : ℕ) : (-1) ^ j * (n.choose j : ℚ) / (j + 1) =
          (-1) ^ j * ((n + 1).choose (j + 1) : ℚ) / (n + 1) := by
        have h : ((n : ℚ) + 1) * n.choose j = (n + 1).choose (j + 1) * ((j : ℚ) + 1) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n j
        field_simp
        linear_combination h
      rw [Finset.sum_congr rfl fun j _ => hc j, ← Finset.sum_div, halt, one_div]
    -- Pascal's rule splits the sum for `n + 1` into `hshift` and the sum for `n`.
    have hpascal (j : ℕ) : (-1) ^ j * ((n + 1).choose (j + 1) : ℚ) / (j + 1) =
        (-1) ^ j * (n.choose j : ℚ) / (j + 1) + (-1) ^ j * (n.choose (j + 1) : ℚ) / (j + 1) := by
      rw [Nat.choose_succ_succ']
      push_cast
      ring
    rw [harmonic_succ, ih, Finset.sum_congr rfl fun j _ => hpascal j, Finset.sum_add_distrib,
      hshift, Finset.sum_range_succ (fun j => (-1) ^ j * (n.choose (j + 1) : ℚ) / (j + 1)) n,
      Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_div, add_zero, add_comm]
    push_cast
    ring

end TauCeti
