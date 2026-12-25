/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Algebra.Group.Pow

/-!
# Sequences with a power recursion that decay at the negative end

Let `x : ℤ → R` be a sequence in a normed ring with `x i ^ Q = x (i + d)` for all `i`, where `d` is
positive. Going back by `d` steps takes a `Q`-th root, so the norms along a backward
progression stay bounded below by `min 1 ‖x i‖`. Hence such a sequence is zero if it tends to zero
at `-∞`. This is the mechanism that rules out nonzero sections of a negative twist on a ring of
power series in characteristic `p`, where `Q` is a power of `p`.

If instead `x i ^ Q = x (i - d)`, going back by `d` steps takes a `Q`-th power. For a
power-multiplicative norm, such a sequence can tend to zero at `-∞` only if all its terms have norm
less than one. This bounds the coefficients of the sections of a positive twist.

## Main results

* `TauCeti.nonpos_of_forall_le_norm_sub_mul`: if a sequence tends to zero at `-∞`, its norms along a
  backward progression have no positive lower bound.
* `TauCeti.norm_lt_one_of_pow_eq_of_tendsto_atBot`: the terms of a sequence with
  `x i ^ Q = x (i - d)` for all `i` that tends to zero at `-∞` have norm less than one, if the norm
  is power-multiplicative.
* `TauCeti.eq_zero_of_pow_eq_of_tendsto_atBot`: a sequence with `x i ^ Q = x (i + d)` for all `i`
  that tends to zero at `-∞` is zero.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459 (2021).
-/

open Filter Topology

namespace TauCeti

public section

/-- If a sequence tends to zero at `-∞`, a lower bound for its norms along a backward progression
`i - k * d`, `k = 0, 1, …`, `d > 0`, is at most zero. -/
theorem nonpos_of_forall_le_norm_sub_mul {E : Type*} [SeminormedAddGroup E] {d : ℤ}
    (hd : 0 < d) {x : ℤ → E} (hdecay : Tendsto x atBot (𝓝 0)) {c : ℝ} {i : ℤ}
    (h : ∀ k : ℕ, c ≤ ‖x (i - k * d)‖) : c ≤ 0 := by
  have hback : Tendsto (fun k : ℕ ↦ i - k * d) atTop atBot := by
    simp only [sub_eq_add_neg, ← nsmul_eq_mul, ← smul_neg]
    exact tendsto_atBot_add_const_left _ i
      (tendsto_id.atTop_nsmul_neg_const (neg_neg_of_pos hd))
  exact (ge_of_tendsto' (hdecay.comp hback).norm h).trans_eq norm_zero

/-- If the norm is power-multiplicative and a sequence with `x i ^ Q = x (i - d)` for all `i` and
some `d > 0` tends to zero at `-∞`, then all its terms have norm less than one. -/
theorem norm_lt_one_of_pow_eq_of_tendsto_atBot {R : Type*} [SeminormedRing R]
    (hR : IsPowMul (‖·‖ : R → ℝ)) {Q d : ℕ} (hd : 0 < d) {x : ℤ → R}
    (hx : ∀ i, x i ^ Q = x (i - d)) (hdecay : Tendsto x atBot (𝓝 0)) (i : ℤ) : ‖x i‖ < 1 := by
  by_contra! h
  -- Otherwise the norms along the backward progression `i - k * d` stay at least one.
  have hbound (k : ℕ) : 1 ≤ ‖x (i - k * (d : ℤ))‖ := by
    rw [apply_sub_mul_eq_pow_of_pow_eq hx]
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · -- For `Q = 0` every term of the sequence is `1`.
      have h1 : x i = 1 := by rw [← add_sub_cancel_right i (d : ℤ), ← hx, pow_zero]
      rwa [h1, one_pow, ← h1]
    · exact (one_le_pow₀ h).trans_eq (hR _ (pow_pos hQ k)).symm
  exact one_pos.not_ge (nonpos_of_forall_le_norm_sub_mul (Int.natCast_pos.2 hd) hdecay hbound)

variable {R : Type*} [NormedRing R]

/-- If `x i ^ Q = x (i + d)` for all `i`, the norms along the backward progression `i - k * d` stay
above `min 1 ‖x i‖`. -/
private theorem min_one_norm_le_norm_of_pow_eq {Q d : ℕ} {x : ℤ → R}
    (hx : ∀ i, x i ^ Q = x (i + d)) (i : ℤ) (k : ℕ) :
    min 1 ‖x i‖ ≤ ‖x (i - k * (d : ℤ))‖ := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · -- For `Q = 0` every term of the sequence is `1`.
    have h1 (j : ℤ) : x j = 1 := by
      rw [← sub_add_cancel j (d : ℤ), ← hx, pow_zero]
    simp [h1]
  rcases le_total 1 ‖x (i - k * (d : ℤ))‖ with h | h
  · exact min_le_of_left_le h
  · have hpow := apply_sub_mul_eq_pow_of_pow_eq (d := -d) (by simpa using hx) (i - k * (d : ℤ)) k
    rw [mul_neg, sub_neg_eq_add, sub_add_cancel] at hpow
    rw [hpow]
    exact min_le_of_right_le <| (norm_pow_le' _ (pow_pos hQ k)).trans <|
      pow_le_of_le_one (norm_nonneg _) h (pow_pos hQ k).ne'

/-- A sequence `x : ℤ → R` in a normed ring with `x i ^ Q = x (i + d)` for all `i` and some `d > 0`
is zero as soon as it tends to zero at `-∞`. -/
theorem eq_zero_of_pow_eq_of_tendsto_atBot {Q d : ℕ} (hd : 0 < d) {x : ℤ → R}
    (hx : ∀ i, x i ^ Q = x (i + d)) (hdecay : Tendsto x atBot (𝓝 0)) : x = 0 := by
  funext i
  have hle := nonpos_of_forall_le_norm_sub_mul (Int.natCast_pos.2 hd) hdecay
    (min_one_norm_le_norm_of_pow_eq hx i)
  rw [min_le_iff, norm_le_zero_iff] at hle
  exact hle.resolve_left one_pos.not_ge

end

end TauCeti
