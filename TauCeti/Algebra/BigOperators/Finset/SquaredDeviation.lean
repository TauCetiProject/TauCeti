/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.WeightedVariance
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Field

/-!
# Squared deviations from a finite mean

The sum of squared deviations splits into the sum at the mean and the squared excess, over any
field of characteristic zero. Over `ℝ` the mean therefore minimizes the sum of squared deviations,
and on a nonempty set only the mean does. Each squared deviation is bounded by the total
`∑ yⱼ ^ 2 - (∑ yⱼ) ^ 2 / card s` (`Finset.sq_sub_mean_le`). Similarly, a solution `β` of the normal
equation `β ∑ vᵢ ^ 2 = ∑ uᵢ vᵢ` minimizes `∑ (uᵢ - b vᵢ) ^ 2` over `b` (`Finset.sum_sq_sub_mul_le`).
-/

public section

namespace Finset

/-- The sum of squared deviations from `c` equals the sum at the mean plus the excess, over any
field of characteristic zero. This also holds for the empty set, where the mean is defined as
zero. -/
theorem sum_sq_sub_mean {ι R : Type*} [Field R] [CharZero R] (s : Finset ι) (t : ι → R) (c : R) :
    (∑ i ∈ s, (t i - c) ^ 2) =
      (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) +
        s.card * (c - (∑ j ∈ s, t j) / s.card) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hcard : (s.card : R) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hs)
  -- The weighted identity with the uniform weights `1 / card s`, scaled by `card s`.
  have h := sum_mul_sub_sq_eq s (w := fun _ ↦ (s.card : R)⁻¹) (by simp [hcard]) c t
  simp only [← mul_sum, ← div_eq_inv_mul (∑ i ∈ s, t i)] at h
  have hflip (a : R) : ∑ i ∈ s, (a - t i) ^ 2 = ∑ i ∈ s, (t i - a) ^ 2 :=
    sum_congr rfl fun i _ ↦ by ring
  rw [hflip, hflip] at h
  have hscaled := congrArg ((s.card : R) * ·) h
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul] at hscaled
  rw [hscaled, add_comm]

/-- The mean minimizes the sum of squared deviations, even for an empty set. -/
theorem sum_sq_sub_mean_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) ≤
      ∑ i ∈ s, (t i - c) ^ 2 := by
  calc
    (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) ≤
        (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) +
          s.card * (c - (∑ j ∈ s, t j) / s.card) ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = ∑ i ∈ s, (t i - c) ^ 2 := (sum_sq_sub_mean s t c).symm

/-- **Least squares with one coefficient.** A solution `β` of the normal equation minimizes the sum
of the squares of the residuals `u i - b * v i`, over any linearly ordered commutative ring. -/
theorem sum_sq_sub_mul_le {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : Finset ι} {u v : ι → R} {β : R} (hβ : β * ∑ i ∈ s, v i ^ 2 = ∑ i ∈ s, u i * v i) (b : R) :
    ∑ i ∈ s, (u i - β * v i) ^ 2 ≤ ∑ i ∈ s, (u i - b * v i) ^ 2 := by
  have hexp (c : R) : ∑ i ∈ s, (u i - c * v i) ^ 2 =
      ∑ i ∈ s, u i ^ 2 - 2 * c * ∑ i ∈ s, u i * v i + c ^ 2 * ∑ i ∈ s, v i ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  -- The two sums differ by `(b - β) ^ 2 * ∑ i ∈ s, v i ^ 2`.
  rw [hexp, hexp, ← hβ]
  linarith [mul_nonneg (sq_nonneg (b - β)) (sum_nonneg fun i (_ : i ∈ s) ↦ sq_nonneg (v i))]

/-- One squared deviation from the mean is at most the total squared deviation of a finite
family over a linearly ordered field. -/
theorem sq_sub_mean_le {ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) (y : ι → R) {i : ι} (hi : i ∈ s) :
    (y i - (∑ j ∈ s, y j) / s.card) ^ 2 ≤
      ∑ j ∈ s, y j ^ 2 - (∑ j ∈ s, y j) ^ 2 / s.card := by
  have hsum := sum_sq_div_sub_sq_sum_div s (a := y) (b := fun _ ↦ (1 : R)) (by simp)
  simp only [div_one, sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [hsum]
  exact single_le_sum (fun j _ ↦ sq_nonneg (y j - (∑ k ∈ s, y k) / s.card)) hi

/-- On a nonempty set, equality with the minimum holds only at the mean. -/
theorem sum_sq_sub_mean_eq_iff {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (hs : s.Nonempty) (c : ℝ) :
    (∑ i ∈ s, (t i - c) ^ 2) =
        (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) ↔
      c = (∑ j ∈ s, t j) / s.card := by
  rw [sum_sq_sub_mean, add_eq_left]
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_ne_zero.mpr hs)
  rw [mul_eq_zero, or_iff_right hcard, sq_eq_zero_iff, sub_eq_zero]

end Finset
