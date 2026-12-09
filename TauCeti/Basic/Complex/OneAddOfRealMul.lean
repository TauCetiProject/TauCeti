/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The factor `1 + t m` for real `t`

For real `t` and complex `m` off the real axis, `1 + t m` does not vanish, and the kernel
`t / (1 + t m)` is bounded by `|Im m|⁻¹`, with imaginary part `-Im m |t / (1 + t m)|²`. These are
the kernels of Silverstein's equation for the companion transform of a population covariance
spectrum. Also `Im m ≤ |m| |1 + t m|`, which bounds the kernel in terms of `t` and `m`.
-/

public section

open Complex

namespace Complex

/-- For real `t` and `m` off the real axis, `1 + t m ≠ 0`. -/
theorem one_add_ofReal_mul_ne_zero {m : ℂ} (hm : m.im ≠ 0) (t : ℝ) : 1 + (t : ℂ) * m ≠ 0 := by
  intro h
  have h₁ : t * m.im = 0 := by simpa using congrArg im h
  rcases mul_eq_zero.1 h₁ with rfl | h₂
  · simp at h
  · exact hm h₂

/-- For real `t` and `m` off the real axis, `|t / (1 + t m)| ≤ |Im m|⁻¹`. -/
theorem norm_ofReal_div_one_add_ofReal_mul_le {m : ℂ} (hm : m.im ≠ 0) (t : ℝ) :
    ‖(t : ℂ) / (1 + t * m)‖ ≤ |m.im|⁻¹ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (norm_pos_iff.2 (one_add_ofReal_mul_ne_zero hm t))]
  have h₁ : |t| * |m.im| ≤ ‖1 + (t : ℂ) * m‖ := by
    rw [← abs_mul]
    simpa using abs_im_le_norm (1 + (t : ℂ) * m)
  calc |t| = |m.im|⁻¹ * (|t| * |m.im|) := by field_simp [abs_pos.2 hm]
    _ ≤ |m.im|⁻¹ * ‖1 + (t : ℂ) * m‖ := by gcongr

/-- For real `t`, the imaginary part of `t / (1 + t m)` is `-Im m |t / (1 + t m)|²`. -/
theorem im_ofReal_div_one_add_ofReal_mul (t : ℝ) (m : ℂ) :
    ((t : ℂ) / (1 + t * m)).im = -m.im * ‖(t : ℂ) / (1 + t * m)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_div, Complex.normSq_ofReal, Complex.div_im]
  simp
  ring

/-- For real `t`, `Im m ≤ |m| |1 + t m|`, since `Im (conj m (1 + t m)) = -Im m`. -/
theorem im_le_norm_mul_norm_one_add_ofReal_mul (m : ℂ) (t : ℝ) :
    m.im ≤ ‖m‖ * ‖1 + (t : ℂ) * m‖ := by
  have him : ((starRingEnd ℂ) m * (1 + t * m)).im = -m.im := by
    simp only [mul_im, conj_re, conj_im, add_re, add_im, one_re, one_im, mul_re, ofReal_re,
      ofReal_im]
    ring
  calc m.im ≤ |((starRingEnd ℂ) m * (1 + t * m)).im| := by rw [him, abs_neg]; exact le_abs_self _
    _ ≤ ‖(starRingEnd ℂ) m * (1 + t * m)‖ := abs_im_le_norm _
    _ = ‖m‖ * ‖1 + (t : ℂ) * m‖ := by rw [norm_mul, Complex.norm_conj]

end Complex
