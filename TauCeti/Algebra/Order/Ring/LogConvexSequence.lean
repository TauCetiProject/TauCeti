/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.GroupWithZero.CovBy

/-!
# Log-convex sequences in an ordered ring

A sequence `a` in a linearly ordered commutative ring is log-convex if `aₙ₊₁² ≤ aₙ aₙ₊₂`. For
positive terms this says that the quotients `aₙ₊₁ / aₙ` increase. The results here state it without
division and for nonnegative terms. Interpolation bounds for real sequences are in
`TauCeti/Analysis/Convex/Sequence/LogConvex.lean`. The strict inequality needs no subtraction, and
holds in an ordered commutative monoid with zero.

## Main results

* `TauCeti.forall_pos_or_forall_succ_eq_zero_of_sq_le_mul`: a nonnegative log-convex sequence is
  positive, or all its terms except the first are `0`.
* `TauCeti.mul_succ_le_succ_mul_of_sq_le_mul`: `aₙ aᵢ₊₁ ≤ aₙ₊₁ aᵢ` for `i ≤ n`, for a nonnegative
  log-convex sequence.
* `TauCeti.mul_succ_lt_succ_mul_of_sq_lt_mul`: the strict inequality for `i < n`, for a nonnegative
  strictly log-convex sequence.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a : ℕ → R}

/-- A nonnegative log-convex sequence is positive, or all its terms except the first are `0`. -/
theorem forall_pos_or_forall_succ_eq_zero_of_sq_le_mul (ha : ∀ n, 0 ≤ a n)
    (hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    (∀ n, 0 < a n) ∨ ∀ n, a (n + 1) = 0 := by
  have hsq {n : ℕ} (hn : a n * a (n + 2) = 0) : a (n + 1) = 0 :=
    (pow_eq_zero_iff two_ne_zero).1 (((hlog n).trans_eq hn).antisymm (sq_nonneg _))
  by_cases h₁ : a 1 = 0
  · refine Or.inr fun n ↦ ?_
    induction n with
    | zero => exact h₁
    | succ n ih => exact hsq (by rw [ih, zero_mul])
  · have H (n : ℕ) : a n ≠ 0 ∧ a (n + 1) ≠ 0 := by
      induction n with
      | zero => exact ⟨fun h₀ ↦ h₁ (hsq (by rw [h₀, zero_mul])), h₁⟩
      | succ n ih => exact ⟨ih.2, fun h₂ ↦ ih.2 (hsq (by rw [h₂, mul_zero]))⟩
    exact Or.inl fun n ↦ (ha n).lt_of_ne' (H n).1

/-- The quotients of successive terms of a log-convex sequence increase: `aₙ aᵢ₊₁ ≤ aₙ₊₁ aᵢ` for
`i ≤ n`, if the terms are nonnegative. -/
theorem mul_succ_le_succ_mul_of_sq_le_mul (ha : ∀ n, 0 ≤ a n)
    (hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) {i n : ℕ} (hin : i ≤ n) :
    a n * a (i + 1) ≤ a (n + 1) * a i := by
  rcases forall_pos_or_forall_succ_eq_zero_of_sq_le_mul ha hlog with hpos | hzero
  · induction n, hin using Nat.le_induction with
    | base => rw [mul_comm]
    | succ n _ ih =>
      refine le_of_mul_le_mul_left ?_ (hpos n)
      have h₁ := mul_le_mul_of_nonneg_left ih (ha (n + 1))
      have h₂ := mul_le_mul_of_nonneg_right (hlog n) (ha i)
      linarith
  · simp [hzero]

/-- The quotients of successive terms of a strictly log-convex sequence increase strictly:
`aₙ aᵢ₊₁ < aₙ₊₁ aᵢ` for `i < n`, if the terms are nonnegative. -/
theorem mul_succ_lt_succ_mul_of_sq_lt_mul {M : Type*} [CommMonoidWithZero M] [PartialOrder M]
    [PosMulStrictMono M] [PosMulReflectLT M] {a : ℕ → M} (ha : ∀ n, 0 ≤ a n)
    (hlog : ∀ n, a (n + 1) ^ 2 < a n * a (n + 2)) {i n : ℕ} (hin : i < n) :
    a n * a (i + 1) < a (n + 1) * a i := by
  rw [mul_comm, mul_comm (a (n + 1))]
  refine (forall_mul_lt_mul_iff_forall_covBy ha fun n ↦ ha (n + 1)).2 (fun m k hmk ↦ ?_) hin
  obtain rfl := Nat.covBy_iff_add_one_eq.1 hmk
  simpa only [sq] using hlog m

end TauCeti
