/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The Ward identity for the resolvent transform

For a finite measure `μ` on `ℝ` with resolvent transform `m_μ(z) = ∫ (x - z)⁻¹ dμ(x)`, the
imaginary part of the kernel is `Im (x - z)⁻¹ = Im z |x - z|⁻²`, so

`Im m_μ(z) = Im z ∫ |x - z|⁻² dμ(x)`.

This is the Ward identity of random matrix theory, written for a spectral measure; its matrix form
is `Matrix.IsHermitian.sum_norm_inv_sub_smul_one_apply_sq`. Together with the Cauchy–Schwarz
inequality for the kernels at two points, it controls differences
`m_μ(z) - m_μ(w) = (z - w) ∫ (x - z)⁻¹ (x - w)⁻¹ dμ(x)` by the imaginary parts of the transform.
This is how the uniqueness of solutions of self-consistent equations such as the Pastur equation
is proved. The Cauchy–Schwarz inequality against the constant `1` gives
`Im z |m_μ(z)|² ≤ μ(ℝ) Im m_μ(z)` in the closed upper half-plane.

## Main results

* `Complex.im_resolvent_real_eq_mul_sq_norm`: the imaginary part of the kernel.
* `MeasureTheory.im_resolventTransform_eq_mul_integral_sq_norm_resolvent`: the Ward identity.
* `MeasureTheory.memLp_resolvent_real`: off the real axis the kernel is in every `Lᵖ` space of a
  finite measure.
* `MeasureTheory.norm_integral_resolvent_mul_resolvent_sq_le`: the Cauchy–Schwarz inequality
  `|∫ (x - z)⁻¹ (x - w)⁻¹ dμ|² ≤ ∫ |x - z|⁻² dμ ∫ |x - w|⁻² dμ`.
* `MeasureTheory.mul_sq_norm_resolventTransform_le_mul_im`: `Im z |m_μ(z)|² ≤ μ(ℝ) Im m_μ(z)`
  for `Im z ≥ 0`.

## References

* L. Erdős, H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes
  in Mathematics 28, AMS, 2017, for the Ward identity.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ENNReal

namespace Complex

/-- The imaginary part of the real resolvent kernel is `Im z |x - z|⁻²`. -/
theorem im_resolvent_real_eq_mul_sq_norm (z : ℂ) (x : ℝ) :
    (resolvent z x).im = z.im * ‖resolvent z x‖ ^ 2 := by
  rw [im_resolvent_real, resolvent_real_eq_inv]
  simp [Complex.sq_norm, normSq_apply]
  ring

end Complex

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {z w : ℂ}

variable (μ z) in
/-- **The Ward identity**: for a finite measure `μ` on `ℝ`,
`Im m_μ(z) = Im z ∫ |x - z|⁻² dμ(x)`. -/
theorem im_resolventTransform_eq_mul_integral_sq_norm_resolvent :
    (resolventTransform μ z).im = z.im * ∫ x, ‖resolvent z x‖ ^ 2 ∂μ := by
  rw [im_resolventTransform, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [← Complex.im_resolvent_real_eq_mul_sq_norm, Complex.im_resolvent_real]

variable (μ) in
/-- Off the real axis, the real resolvent kernel is in every `Lᵖ` space of a finite measure, since
it is bounded by `|Im z|⁻¹`. -/
theorem memLp_resolvent_real (hz : z.im ≠ 0) (p : ℝ≥0∞) :
    MemLp (resolvent (R := ℝ) z) p μ :=
  MemLp.of_bound (Complex.continuous_resolvent_real hz).aestronglyMeasurable |z.im|⁻¹
    (ae_of_all _ fun x ↦ Complex.norm_resolvent_real_le z x hz)

/-- The Cauchy–Schwarz inequality for the resolvent kernels at two points off the real axis:
`|∫ (x - z)⁻¹ (x - w)⁻¹ dμ|² ≤ ∫ |x - z|⁻² dμ ∫ |x - w|⁻² dμ`. -/
theorem norm_integral_resolvent_mul_resolvent_sq_le (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖∫ x, resolvent z x * resolvent w x ∂μ‖ ^ 2 ≤
      (∫ x, ‖resolvent z x‖ ^ 2 ∂μ) * ∫ x, ‖resolvent w x‖ ^ 2 ∂μ := by
  calc _ ≤ (∫ x, ‖resolvent z x‖ * ‖resolvent w x‖ ∂μ) ^ 2 := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul])
    _ ≤ _ := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        ((memLp_resolvent_real μ hz 2).norm) ((memLp_resolvent_real μ hw 2).norm)

/-- The Cauchy–Schwarz inequality against the constant `1`:
`|m_μ(z)|² ≤ μ(ℝ) ∫ |x - z|⁻² dμ(x)` off the real axis. -/
theorem sq_norm_resolventTransform_le_mul_integral_sq_norm_resolvent (hz : z.im ≠ 0) :
    ‖resolventTransform μ z‖ ^ 2 ≤ μ.real Set.univ * ∫ x, ‖resolvent z x‖ ^ 2 ∂μ := by
  calc _ ≤ (∫ x, (1 : ℝ) * ‖resolvent z x‖ ∂μ) ^ 2 := by
        gcongr
        rw [resolventTransform_apply]
        simpa only [one_mul] using norm_integral_le_integral_norm (resolvent (R := ℝ) z) (μ := μ)
    _ ≤ (∫ _, (1 : ℝ) ^ 2 ∂μ) * ∫ x, ‖resolvent z x‖ ^ 2 ∂μ :=
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const 1)
          (memLp_resolvent_real μ hz 2).norm
    _ = _ := by simp

/-- In the closed upper half-plane, the resolvent transform of a finite measure satisfies
`Im z |m_μ(z)|² ≤ μ(ℝ) Im m_μ(z)`. -/
theorem mul_sq_norm_resolventTransform_le_mul_im (hz : 0 ≤ z.im) :
    z.im * ‖resolventTransform μ z‖ ^ 2 ≤ μ.real Set.univ * (resolventTransform μ z).im := by
  rw [im_resolventTransform_eq_mul_integral_sq_norm_resolvent]
  rcases hz.eq_or_lt with hz | hz
  · simp [← hz]
  calc _ ≤ z.im * (μ.real Set.univ * ∫ x, ‖resolvent z x‖ ^ 2 ∂μ) := by
        gcongr
        exact sq_norm_resolventTransform_le_mul_integral_sq_norm_resolvent hz.ne'
    _ = _ := by ring

end MeasureTheory
