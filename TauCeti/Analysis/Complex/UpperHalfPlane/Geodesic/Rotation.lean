/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle

/-!
# Geodesic angles under rotation about the base point

The sine of the angle with the imaginary axis has the same square as the sine of twice the
matrix rotation parameter. When this sine is zero, the rotated line has the same range.

The comparison and the degenerate case follow the rotation argument in PaperLib under
Apache 2.0. [Public adaptation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/CollarInequality.lean#L336),
[original file](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Geometry/Hyperbolic/CollarInequality.lean).
-/

public section

open Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- The squared sine of the angle between the vertical axis and its rotation is the squared
sine of twice the rotation parameter. -/
theorem sin_sq_geodesicAngle_one_rotation (φ : ℝ) :
    Real.sin (geodesicAngle 1 ↑(rotation φ)) ^ 2 = Real.sin (2 * φ) ^ 2 := by
  have hvelocity : velocity ↑(rotation φ) 0 / velocity 1 0 =
      Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
    simp only [velocity_rotation_zero, velocity_one, Real.exp_zero, Complex.ofReal_one,
      mul_one, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    push_cast
    ring
  have hcos : Real.cos (geodesicAngle 1 ↑(rotation φ)) = Real.cos (2 * φ) := by
    rw [geodesicAngle_comm, geodesicAngle_eq_abs_arg, hvelocity]
    simp only [Real.cos_abs, Complex.cos_arg (Complex.exp_ne_zero _),
      Complex.exp_ofReal_mul_I_re, Complex.norm_exp_ofReal_mul_I, div_one]
  linarith [Real.sin_sq_add_cos_sq (geodesicAngle 1 ↑(rotation φ)),
    Real.sin_sq_add_cos_sq (2 * φ), congrArg (· ^ 2) hcos]

private theorem coe_rotation_eq_smul_rotation {φ ψ c : ℝ}
    (hcos : Real.cos φ = c * Real.cos ψ) (hsin : Real.sin φ = c * Real.sin ψ) :
    (rotation φ : Matrix (Fin 2) (Fin 2) ℝ) = c • (rotation ψ : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_rotation, hcos, hsin, mul_neg]

/-- A rotation with zero sine of twice its parameter leaves the range of the vertical
geodesic unchanged. This equality persists in any frame. -/
theorem range_geodesicLine_mul_rotation_of_sin_two_mul_eq_zero (p : PSL(2, ℝ))
    {φ : ℝ} (hφ : Real.sin (2 * φ) = 0) :
    Set.range (geodesicLine (p * ↑(rotation φ))) = Set.range (geodesicLine p) := by
  rw [Real.sin_two_mul, mul_assoc, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero] at hφ
  have same {ψ : ℝ} (hcos : Real.cos φ = Real.cos ψ) (hsin : Real.sin φ = Real.sin ψ) :
      rotation φ = rotation ψ := Subtype.ext (by
    simpa only [one_smul] using coe_rotation_eq_smul_rotation
      (c := 1) (by simpa using hcos) (by simpa using hsin))
  have opp {ψ : ℝ} (hcos : Real.cos φ = -Real.cos ψ) (hsin : Real.sin φ = -Real.sin ψ) :
      rotation φ = -rotation ψ := Subtype.ext (by
    simpa only [neg_one_smul, coe_neg] using coe_rotation_eq_smul_rotation
      (c := -1) (by simpa using hcos) (by simpa using hsin))
  rcases hφ with hs | hc
  · rcases Real.sin_eq_zero_iff_cos_eq.mp hs with h | h
    · rw [same (ψ := 0) (by simpa using h) (by simpa using hs), rotation_zero,
        QuotientGroup.mk_one, mul_one]
    · rw [opp (ψ := 0) (by simpa using h) (by simpa using hs), rotation_zero,
        Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one, mul_one]
  · rcases Real.cos_eq_zero_iff_sin_eq.mp hc with h | h
    · rw [same (ψ := Real.pi / 2) (by simpa using hc) (by simpa using h),
        pslMk_rotation_pi_div_two, range_geodesicLine_mul_pslS]
    · rw [opp (ψ := Real.pi / 2) (by simpa using hc) (by simpa using h),
        Matrix.ProjectiveSpecialLinearGroup.mk_neg, pslMk_rotation_pi_div_two,
        range_geodesicLine_mul_pslS]

end TauCeti.UpperHalfPlane
