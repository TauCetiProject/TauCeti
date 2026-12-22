/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.WeilNumber.Basic

import Mathlib.NumberTheory.NumberField.Norm

/-!
# Norms of Weil numbers in number fields

All complex conjugates of a Weil `q`-number of weight `n` have absolute value `q ^ (n / 2)`, so
in a number field `K` its norm to `ℚ` has absolute value `q ^ (n [K : ℚ] / 2)`. For an algebraic
integer this determines the absolute norm of the principal ideal that it generates, and hence the
rational primes over which the prime factors of this ideal lie.

## Main results

* `TauCeti.IsWeilNumber.abs_norm_eq`: `|N_{K/ℚ}(α)| = (q ^ (n / 2)) ^ [K : ℚ]`.
* `TauCeti.IsWeilNumber.absNorm_span_singleton_sq`: for an algebraic integer `π` of natural
  base `q` and natural weight `n`, the square of the absolute norm of `(π)` is
  `q ^ (n [K : ℚ])`.
-/

public section

open NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The norm to `ℚ` of a Weil `q`-number of weight `n` in a number field `K` has absolute value
`(q ^ (n / 2)) ^ [K : ℚ]`. -/
theorem IsWeilNumber.abs_norm_eq {q : ℝ} {n : ℤ} {α : K} (h : IsWeilNumber q n α) :
    |(Algebra.norm ℚ α : ℝ)| = (q ^ ((n : ℝ) / 2)) ^ Module.finrank ℚ K := by
  have hw (w : InfinitePlace K) : w α = q ^ ((n : ℝ) / 2) := by
    rw [← w.norm_embedding_eq, h.norm_apply_eq]
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [hw]

/-- If an algebraic integer `π` of a number field `K` is a Weil `q`-number of weight `n`, with `q`
and `n` natural numbers, then the square of the absolute norm of the ideal `(π)` is
`q ^ (n * [K : ℚ])`. -/
theorem IsWeilNumber.absNorm_span_singleton_sq {q n : ℕ} {π : 𝓞 K}
    (h : IsWeilNumber (q : ℝ) n (π : K)) :
    Ideal.absNorm (Ideal.span {π}) ^ 2 = q ^ (n * Module.finrank ℚ K) := by
  have hnorm := h.abs_norm_eq
  rw [← Algebra.coe_norm_int] at hnorm
  have hsq : (q ^ (((n : ℤ) : ℝ) / 2)) ^ 2 = (q : ℝ) ^ n := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
    norm_num
  have habs : (Ideal.absNorm (Ideal.span {π}) : ℝ) = |((Algebra.norm ℤ π : ℚ) : ℝ)| := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, Rat.cast_intCast]
  apply Nat.cast_injective (R := ℝ)
  calc ((Ideal.absNorm (Ideal.span {π}) ^ 2 : ℕ) : ℝ)
      = ((q ^ (((n : ℤ) : ℝ) / 2)) ^ Module.finrank ℚ K) ^ 2 := by rw [Nat.cast_pow, habs, hnorm]
    _ = (q ^ n : ℝ) ^ Module.finrank ℚ K := by rw [pow_right_comm, hsq]
    _ = ((q ^ (n * Module.finrank ℚ K) : ℕ) : ℝ) := by rw [Nat.cast_pow, pow_mul]

end TauCeti
