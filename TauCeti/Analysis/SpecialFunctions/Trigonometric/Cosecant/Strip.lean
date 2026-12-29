/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Round
import TauCeti.Analysis.Complex.HorizontalStrip

/-!
# A central strip for lattice sums of cosecants

Translations by integer multiples of `τ` cover the plane with copies of the strip
`|Im t| < 3 Im τ/4` when `Im τ > 0`. On its closure the imaginary parts of the noncentral
arguments `π(t − nτ)` grow at least linearly in `|n|`.
-/

public section

open scoped Real

namespace TauCeti

/-- The open horizontal strip of points at distance less than `c` from the real axis. -/
def symmHorizontalStrip (c : ℝ) : Set ℂ := {t | |t.im| < c}

@[simp] theorem mem_symmHorizontalStrip {c : ℝ} {t : ℂ} :
    t ∈ symmHorizontalStrip c ↔ |t.im| < c := (Iff.rfl)

theorem zero_mem_symmHorizontalStrip {c : ℝ} (hc : 0 < c) : (0 : ℂ) ∈ symmHorizontalStrip c := by
  simp [hc]

theorem isOpen_symmHorizontalStrip (c : ℝ) : IsOpen (symmHorizontalStrip c) :=
  isOpen_setOf_abs_im_lt c

end TauCeti

namespace Complex

/-- Subtracting a suitable multiple of `τ` puts any point within `Im τ/2` of the real axis. -/
theorem exists_abs_im_sub_intCast_mul_le {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    ∃ j : ℤ, |(t - j * τ).im| ≤ 1 / 2 * τ.im := by
  refine ⟨round (t.im / τ.im), ?_⟩
  have h := abs_sub_round (t.im / τ.im)
  have he : (t - (round (t.im / τ.im) : ℂ) * τ).im =
      τ.im * (t.im / τ.im - round (t.im / τ.im)) := by
    simp only [sub_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    field_simp
  rw [he, abs_mul, abs_of_pos hτ]
  nlinarith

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
