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
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The factor `1 + t m` for real `t`

For real `t` and complex `m` off the real axis, `1 + t m` lies in the slit plane
(`TauCeti.one_add_ofReal_mul_mem_slitPlane`), so it does not vanish, and the kernel
`t / (1 + t m)` is bounded by `|Im m|⁻¹`, with imaginary part `-Im m |t / (1 + t m)|²`. These are
the kernels of Silverstein's equation for the companion transform of a population covariance
spectrum. Also `|Im m| ≤ |m| |1 + t m|`, which bounds the kernel in terms of `t` and `m`:
`|Im m| |t / (1 + t m)| ≤ |m| |t|`, and `|t / (1 + t m)| ≤ |t| + t² / s` when `s |m|² ≤ Im m`
for some `s > 0`. In that region also `|m| ≤ s⁻¹`. The kernel `g = t m / (1 + t m)` satisfies
`g - |g|² = m t / |1 + t m|²` (`Complex.ofReal_mul_div_one_add_ofReal_mul_sub_sq_norm`).

For `t ≥ 0` the factor is also bounded below on the region `0 ≤ Im (z m)`, where `Im z > 0`, which
contains the real `m ≥ 0`: there `Im z ≤ |z| |1 + t m|`. So `(1 + t m)⁻¹` has modulus at most
`|z| / Im z`, and it is Lipschitz in `m` with constant `(|z| / Im z)² t`.
-/

public section

open Complex

namespace Complex

/-- For real `t` and `m` off the real axis, `|t / (1 + t m)| ≤ |Im m|⁻¹`. -/
theorem norm_ofReal_div_one_add_ofReal_mul_le {m : ℂ} (hm : m.im ≠ 0) (t : ℝ) :
    ‖(t : ℂ) / (1 + t * m)‖ ≤ |m.im|⁻¹ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (norm_pos_iff.2
    (slitPlane_ne_zero (TauCeti.one_add_ofReal_mul_mem_slitPlane hm t)))]
  have h₁ : |t| * |m.im| ≤ ‖1 + (t : ℂ) * m‖ := by
    rw [← abs_mul]
    simpa using abs_im_le_norm (1 + (t : ℂ) * m)
  calc |t| = |m.im|⁻¹ * (|t| * |m.im|) := by field_simp [abs_pos.2 hm]
    _ ≤ |m.im|⁻¹ * ‖1 + (t : ℂ) * m‖ := by gcongr

/-- For real `t`, the imaginary part of `t / (1 + t m)` is `-Im m |t / (1 + t m)|²`. -/
theorem im_ofReal_div_one_add_ofReal_mul (t : ℝ) (m : ℂ) :
    ((t : ℂ) / (1 + t * m)).im = -m.im * ‖(t : ℂ) / (1 + t * m)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_div, Complex.normSq_ofReal, Complex.div_im]
  simp only [ofReal_im, add_re, one_re, mul_re, ofReal_re, zero_mul, sub_zero, zero_div, add_im,
    one_im, mul_im, add_zero, zero_add, zero_sub, neg_mul, neg_inj]
  ring

/-- For real `t`, the kernel `g = t m / (1 + t m)` satisfies `g - |g|² = m t / |1 + t m|²`. -/
theorem ofReal_mul_div_one_add_ofReal_mul_sub_sq_norm (m : ℂ) (t : ℝ) :
    (t : ℂ) * m / (1 + t * m) - ((‖(t : ℂ) * m / (1 + t * m)‖ ^ 2 : ℝ) : ℂ) =
      m * ((t / ‖1 + (t : ℂ) * m‖ ^ 2 : ℝ) : ℂ) := by
  rcases eq_or_ne (1 + (t : ℂ) * m) 0 with h | h
  · simp [h]
  have h' : (‖1 + (t : ℂ) * m‖ : ℂ) ^ 2 = (1 + t * m) * (starRingEnd ℂ) (1 + t * m) :=
    (mul_conj' _).symm
  have hc : (starRingEnd ℂ) (1 + (t : ℂ) * m) ≠ 0 := (map_ne_zero _).2 h
  simp only [norm_div, div_pow, ofReal_div, ofReal_pow, h']
  rw [← mul_conj' ((t : ℂ) * m), div_sub_div _ _ h (mul_ne_zero h hc), ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero h (mul_ne_zero h hc)) (mul_ne_zero h hc)]
  simp only [map_add, map_one, map_mul, conj_ofReal]
  ring

/-- For real `t`, `|Im m| ≤ |m| |1 + t m|`, since `Im (conj m (1 + t m)) = -Im m`. -/
theorem abs_im_le_norm_mul_norm_one_add_ofReal_mul (m : ℂ) (t : ℝ) :
    |m.im| ≤ ‖m‖ * ‖1 + (t : ℂ) * m‖ := by
  have him : ((starRingEnd ℂ) m * (1 + t * m)).im = -m.im := by
    simp only [mul_im, conj_re, conj_im, add_re, add_im, one_re, one_im, mul_re, ofReal_re,
      ofReal_im]
    ring
  calc |m.im| = |((starRingEnd ℂ) m * (1 + t * m)).im| := by rw [him, abs_neg]
    _ ≤ ‖(starRingEnd ℂ) m * (1 + t * m)‖ := abs_im_le_norm _
    _ = ‖m‖ * ‖1 + (t : ℂ) * m‖ := by rw [norm_mul, Complex.norm_conj]

/-- For real `t`, `|Im m| |t / (1 + t m)| ≤ |m| |t|`. -/
theorem abs_im_mul_norm_ofReal_div_one_add_ofReal_mul_le (m : ℂ) (t : ℝ) :
    |m.im| * ‖(t : ℂ) / (1 + t * m)‖ ≤ ‖m‖ * |t| := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne (1 + (t : ℂ) * m) 0 with h | h
  · rw [h, norm_zero, div_zero, mul_zero]
    positivity
  rw [mul_div_assoc', div_le_iff₀ (norm_pos_iff.2 h)]
  calc |m.im| * |t| ≤ ‖m‖ * ‖1 + (t : ℂ) * m‖ * |t| := by
        gcongr
        exact abs_im_le_norm_mul_norm_one_add_ofReal_mul m t
    _ = ‖m‖ * |t| * ‖1 + (t : ℂ) * m‖ := by ring

/-- If `s |m|² ≤ Im m` for some `s > 0`, then `|m| ≤ s⁻¹`. -/
theorem norm_le_inv_of_mul_sq_norm_le_im {m : ℂ} {s : ℝ} (hs : 0 < s) (hP : s * ‖m‖ ^ 2 ≤ m.im) :
    ‖m‖ ≤ s⁻¹ := by
  rw [← one_div, le_div_iff₀ hs]
  nlinarith [im_le_norm m, norm_nonneg m]

/-- If `s |m|² ≤ Im m` for some `s > 0`, then `|t / (1 + t m)| ≤ |t| + t² / s` for real `t`. -/
theorem norm_ofReal_div_one_add_ofReal_mul_le_abs_add {m : ℂ} {s : ℝ} (hs : 0 < s)
    (hP : s * ‖m‖ ^ 2 ≤ m.im) (t : ℝ) :
    ‖(t : ℂ) / (1 + t * m)‖ ≤ |t| + t ^ 2 / s := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [mul_zero, add_zero, div_one, Complex.norm_real, Real.norm_eq_abs]
    exact le_add_of_nonneg_right (by positivity)
  have hm : 0 < m.im := (mul_pos hs (pow_pos (norm_pos_iff.2 hm0) 2)).trans_le hP
  have hd := slitPlane_ne_zero (TauCeti.one_add_ofReal_mul_mem_slitPlane hm.ne' t)
  have hsplit : (t : ℂ) / (1 + t * m) = t - t * (t * m / (1 + t * m)) := by
    field_simp
    ring
  have hbd : ‖(t : ℂ) * m / (1 + t * m)‖ ≤ |t| / s := by
    -- `Im m ≤ |m| |1 + t m|`, so `|t m / (1 + t m)| ≤ |t| |m|² / Im m ≤ |t| / s`.
    have hd' := (le_abs_self _).trans (abs_im_le_norm_mul_norm_one_add_ofReal_mul m t)
    have hpos := norm_pos_iff.2 hd
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_le_div_iff₀ hpos hs]
    have := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ |t| * ‖m‖)
    nlinarith [abs_nonneg t, norm_nonneg m, mul_le_mul_of_nonneg_left hP (abs_nonneg t)]
  rw [hsplit]
  calc ‖(t : ℂ) - t * (t * m / (1 + t * m))‖ ≤ ‖(t : ℂ)‖ + ‖(t : ℂ)‖ * (|t| / s) := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        gcongr
    _ = |t| + t ^ 2 / s := by
        rw [Complex.norm_real, Real.norm_eq_abs, mul_div_assoc', ← sq, sq_abs]

/-- For `t ≥ 0` and `0 ≤ Im (z m)`, `Im z ≤ |z| |1 + t m|`. -/
theorem im_le_norm_mul_norm_one_add_ofReal_mul {z m : ℂ} (hm : 0 ≤ (z * m).im) {t : ℝ}
    (ht : 0 ≤ t) : z.im ≤ ‖z‖ * ‖1 + (t : ℂ) * m‖ := by
  have him : (z * (1 + t * m)).im = z.im + t * (z * m).im := by
    rw [mul_add, mul_one, mul_left_comm, add_im, im_ofReal_mul]
  calc z.im ≤ z.im + t * (z * m).im := le_add_of_nonneg_right (mul_nonneg ht hm)
    _ ≤ ‖z * (1 + t * m)‖ := him ▸ im_le_norm _
    _ = _ := norm_mul _ _

/-- For `t ≥ 0`, `Im z > 0` and `0 ≤ Im (z m)`, the factor `1 + t m` does not vanish. -/
theorem one_add_ofReal_mul_ne_zero {z m : ℂ} (hz : 0 < z.im) (hm : 0 ≤ (z * m).im) {t : ℝ}
    (ht : 0 ≤ t) : 1 + (t : ℂ) * m ≠ 0 := fun h ↦ by
  have := im_le_norm_mul_norm_one_add_ofReal_mul hm ht
  rw [h, norm_zero, mul_zero] at this
  exact hz.not_ge this

/-- For `t ≥ 0`, `Im z > 0` and `0 ≤ Im (z m)`, `|(1 + t m)⁻¹| ≤ |z| / Im z`. -/
theorem norm_inv_one_add_ofReal_mul_le {z m : ℂ} (hz : 0 < z.im) (hm : 0 ≤ (z * m).im) {t : ℝ}
    (ht : 0 ≤ t) : ‖(1 + (t : ℂ) * m)⁻¹‖ ≤ ‖z‖ / z.im := by
  rw [norm_inv, le_div_iff₀ hz,
    inv_mul_le_iff₀ (norm_pos_iff.2 (one_add_ofReal_mul_ne_zero hz hm ht)), mul_comm]
  exact im_le_norm_mul_norm_one_add_ofReal_mul hm ht

/-- For `t ≥ 0` and `Im z > 0`, the kernel `(1 + t m)⁻¹` is Lipschitz in `m` on the region
`0 ≤ Im (z m)`, with constant `(|z| / Im z)² t`. -/
theorem norm_inv_one_add_ofReal_mul_sub_le {z m₁ m₂ : ℂ} (hz : 0 < z.im) (hm₁ : 0 ≤ (z * m₁).im)
    (hm₂ : 0 ≤ (z * m₂).im) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 + (t : ℂ) * m₁)⁻¹ - (1 + (t : ℂ) * m₂)⁻¹‖ ≤ (‖z‖ / z.im) ^ 2 * (t * ‖m₁ - m₂‖) := by
  have h : (1 + (t : ℂ) * m₁)⁻¹ - (1 + (t : ℂ) * m₂)⁻¹ =
      (1 + (t : ℂ) * m₁)⁻¹ * (1 + (t : ℂ) * m₂)⁻¹ * (t * (m₂ - m₁)) := by
    rw [inv_sub_inv' (one_add_ofReal_mul_ne_zero hz hm₁ ht) (one_add_ofReal_mul_ne_zero hz hm₂ ht)]
    ring
  rw [h, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ht, norm_sub_rev, sq]
  gcongr
  exacts [norm_inv_one_add_ofReal_mul_le hz hm₁ ht, norm_inv_one_add_ofReal_mul_le hz hm₂ ht]

end Complex
