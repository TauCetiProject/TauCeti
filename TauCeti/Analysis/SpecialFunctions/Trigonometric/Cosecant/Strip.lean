/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# Zeros and strip estimates for lattice sums of cosecants

Translations by integer multiples of `τ` cover the plane with copies of the strip
`|Im t| < 3 Im τ/4` when `Im τ > 0`. On its closure the imaginary parts of the noncentral
arguments `π(t − nτ)` grow at least linearly in `|n|`.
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

/-- For `|Im t| ≤ 3 Im τ/4`, the point `π(t − nτ)` has `|Im| ≥ |n| π Im τ/4`. -/
lemma le_abs_im_pi_mul_sub_of_abs_im_le {τ : ℂ} (n : ℤ) {t : ℂ}
    (ht : |t.im| ≤ 3 / 4 * τ.im) : π * τ.im / 4 * n.natAbs ≤ |(π * (t - n * τ)).im| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using mul_nonneg Real.pi_pos.le (abs_nonneg t.im)
  have hτ : 0 ≤ τ.im := by linarith [abs_nonneg t.im]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  refine le_trans ?_ (le_abs_im_pi_mul_sub τ t n)
  rw [Nat.cast_natAbs, Int.cast_abs]
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hn1)) hτ,
    mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

end Complex

namespace UpperHalfPlane

open Complex

/-- The half-integers `k + 1/2` lie off the lattice `ℤ + τℤ`. -/
lemma sin_pi_mul_intCast_add_half_sub_ne_zero (τ : ℍ) (k n : ℤ) :
    sin (π * ((k + 1 / 2 : ℂ) - n * τ)) ≠ 0 := by
  intro h
  obtain ⟨j, l, hjl⟩ := Complex.exists_sin_pi_mul_sub_eq_zero_iff.mp ⟨n, h⟩
  apply τ.periodPair.ω₂_div_two_notMem_lattice
  rw [periodPair_ω₂, show (1 : ℂ) / 2 = l * τ + ↑(j - k) by
    push_cast
    linear_combination hjl]
  exact intCast_mul_add_intCast_mem_lattice_periodPair τ l (j - k)

end UpperHalfPlane
