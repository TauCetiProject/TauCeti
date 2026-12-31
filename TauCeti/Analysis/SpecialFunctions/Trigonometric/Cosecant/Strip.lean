/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Zeros and strip estimates for lattice sums of cosecants

As `n` ranges over the integers, the zeros of `sin(π(t − nτ))` together form `ℤ + τℤ`
(`Complex.exists_sin_pi_mul_sub_eq_zero_iff`). These are the poles of the corresponding
cosecant terms.

`Complex.le_abs_im_pi_mul_sub` bounds `|Im(π(t − nτ))|` below by `π(|n| Im τ − |Im t|)`.
On a strip `|Im t| ≤ c` with `c < Im τ`, `Complex.le_abs_im_pi_mul_sub_of_abs_im_le` gives
the uniform lower bound `π(Im τ − c)|n|`. Together with exponential decay of the cosecant,
these estimates give locally uniform convergence of `∑ₙ aₙ / sin(π(t − nτ))` away from the
lattice when `Im τ > 0` and the coefficients `aₙ` are bounded.
-/

public section

open scoped Real

namespace Complex

/-- The zeros of the translated sines `sin(π(z − nτ))` together form `ℤ + τℤ`. -/
theorem exists_sin_pi_mul_sub_eq_zero_iff {τ z : ℂ} :
    (∃ n : ℤ, sin (π * (z - n * τ)) = 0) ↔ ∃ m n : ℤ, z = m + n * τ := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 hn
    exact ⟨m, n, sub_eq_iff_eq_add.mp
      (mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (hm.trans (mul_comm _ _)))⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, by rw [add_sub_cancel_right, mul_comm, sin_int_mul_pi]⟩

/-- The point `π(t − nτ)` has `|Im| ≥ π(|n| Im τ − |Im t|)`. -/
lemma le_abs_im_pi_mul_sub (τ t : ℂ) (n : ℤ) :
    π * (|(n : ℝ)| * τ.im - |t.im|) ≤ |(π * (t - n * τ)).im| := by
  have him : (π * (t - n * τ)).im = π * (t.im - n * τ.im) := by simp
  have h := abs_sub_abs_le_abs_sub (n * τ.im) t.im
  rw [abs_mul, abs_sub_comm] at h
  rw [him, abs_mul, abs_of_pos Real.pi_pos]
  have hτ := mul_le_mul_of_nonneg_left (le_abs_self τ.im) (abs_nonneg (n : ℝ))
  exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le

/-- On the strip `|Im t| ≤ c`, the point `π(t − nτ)` has `|Im| ≥ |n| π (Im τ − c)`. -/
lemma le_abs_im_pi_mul_sub_of_abs_im_le {τ t : ℂ} {c : ℝ} (n : ℤ)
    (ht : |t.im| ≤ c) : π * (τ.im - c) * n.natAbs ≤ |(π * (t - n * τ)).im| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using mul_nonneg Real.pi_pos.le (abs_nonneg t.im)
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  refine le_trans ?_ (le_abs_im_pi_mul_sub τ t n)
  rw [Nat.cast_natAbs, Int.cast_abs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  rw [sub_mul, mul_comm τ.im]
  exact sub_le_sub_left (ht.trans (le_mul_of_one_le_right ((abs_nonneg _).trans ht) hn1)) _

end Complex
