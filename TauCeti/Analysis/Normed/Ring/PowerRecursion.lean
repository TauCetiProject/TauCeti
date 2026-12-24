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

* `TauCeti.apply_sub_mul_eq_pow_of_pow_eq`: if `x i ^ Q = x (i - d)` for all `i`, then
  `x (i - k * d) = x i ^ Q ^ k`.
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

/-- Going back by `k` steps of length `d` in a sequence with `x i ^ Q = x (i - d)` raises the term
to the power `Q ^ k`. The integer `d` may be negative. -/
theorem apply_sub_mul_eq_pow_of_pow_eq {M : Type*} [Monoid M] {x : ℤ → M} {Q : ℕ} {d : ℤ}
    (hx : ∀ i, x i ^ Q = x (i - d)) (i : ℤ) (k : ℕ) : x (i - k * d) = x i ^ Q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih, hx]
    congr 1
    push_cast
    ring

/-- The backward progression `i - k * d` with `d > 0` tends to `-∞`. -/
private theorem tendsto_sub_natCast_mul_atBot {d : ℕ} (hd : 0 < d) (i : ℤ) :
    Tendsto (fun k : ℕ ↦ i - k * (d : ℤ)) atTop atBot :=
  tendsto_atBot_add_const_left _ i <| tendsto_neg_atTop_atBot.comp <|
    tendsto_natCast_atTop_atTop.atTop_mul_const' (Int.natCast_pos.2 hd)

/-- If the norm is power-multiplicative and a sequence with `x i ^ Q = x (i - d)` for all `i` and
some `d > 0` tends to zero at `-∞`, then all its terms have norm less than one. -/
theorem norm_lt_one_of_pow_eq_of_tendsto_atBot {R : Type*} [SeminormedRing R]
    (hR : IsPowMul (‖·‖ : R → ℝ)) {Q d : ℕ} (hd : 0 < d) {x : ℤ → R}
    (hx : ∀ i, x i ^ Q = x (i - d)) (hdecay : Tendsto x atBot (𝓝 0)) (i : ℤ) : ‖x i‖ < 1 := by
  obtain ⟨k, hk⟩ := ((hdecay.comp (tendsto_sub_natCast_mul_atBot hd i)).norm.eventually
    (gt_mem_nhds (by simp : ‖(0 : R)‖ < 1))).exists
  rw [Function.comp_apply] at hk
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · -- For `Q = 0` every term of the sequence is `1`.
    have h1 (j : ℤ) : x j = 1 := by
      rw [← add_sub_cancel_right j (d : ℤ), ← hx, pow_zero]
    simpa only [h1] using hk
  · rw [apply_sub_mul_eq_pow_of_pow_eq hx] at hk
    have hpow : ‖x i ^ Q ^ k‖ = ‖x i‖ ^ Q ^ k := hR _ (pow_pos hQ k)
    exact lt_of_not_ge fun h ↦ (hpow ▸ hk).not_ge (one_le_pow₀ h)

variable {R : Type*} [NormedRing R]

/-- Along the backward progression `i - k * d`, the norms stay above `min 1 ‖x i‖`. -/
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
  by_contra hi
  have hm : 0 < min 1 ‖x i‖ := lt_min one_pos (norm_pos_iff.2 hi)
  obtain ⟨k, hk⟩ := ((hdecay.comp (tendsto_sub_natCast_mul_atBot hd i)).norm.eventually
    (gt_mem_nhds (by rwa [norm_zero]))).exists
  exact hk.not_ge (min_one_norm_le_norm_of_pow_eq hx i k)

end

end TauCeti
