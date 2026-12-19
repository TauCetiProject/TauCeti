/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.IdealBoundary
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Bounded displacement and the ideal boundary

An element of the full projective linear group whose hyperbolic displacement is bounded on a
set fixes every point of its ideal boundary. This includes orientation-reversing elements.
-/

public section

open Complex Metric Set UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise

namespace Matrix.ProjGenLinGroup

private theorem smul_infty_eq_self_of_dist_le {A : Set ℍ} {C : ℝ} (a : PGL(2, ℝ))
    (h : ∀ z ∈ A, dist z (a • z) ≤ C) (htop : ∞ ∈ idealBoundary A) :
    a • (∞ : OnePoint ℝ) = ∞ := by
  obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective a
  rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff]
  by_contra hc
  let K := |g.det.val| * Real.exp C
  have hK : 0 ≤ K := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨z, hz, hlarge⟩ := infty_mem_idealBoundary_iff.1 htop
    ((K + 1 + |g 1 1|) / |g 1 0|)
  have him : z.im ≤ (g • z).im * Real.exp C :=
    (im_le_im_mul_exp_dist z (g • z)).trans <| by
      gcongr
      simpa only [UpperHalfPlane.pglMk_smul] using h z hz
  rw [im_smul_eq_div_normSq, div_mul_eq_mul_div,
    le_div_iff₀ (normSq_denom_pos g z.im_ne_zero)] at him
  have hdenom : ‖denom g z‖ ^ 2 ≤ K := by
    rw [← Complex.normSq_eq_norm_sq]
    apply le_of_mul_le_mul_left (a := z.im) _ z.im_pos
    calc z.im * Complex.normSq (denom g z) ≤ |g.det.val| * z.im * Real.exp C := him
      _ = z.im * K := by dsimp only [K]; ring
  have hnorm : ‖denom g z‖ ≤ K + 1 := by
    nlinarith [sq_nonneg (‖denom g z‖ - 1)]
  have htriangle : |g 1 0| * ‖(z : ℂ)‖ ≤ ‖denom g z‖ + |g 1 1| := by
    calc |g 1 0| * ‖(z : ℂ)‖ = ‖denom g z - (g 1 1 : ℂ)‖ := by
          simp [denom]
      _ ≤ ‖denom g z‖ + |g 1 1| := by simpa using norm_sub_le (denom g z) (g 1 1 : ℂ)
  rw [div_lt_iff₀ (abs_pos.2 hc)] at hlarge
  nlinarith

/-- An element with uniformly bounded displacement on a set fixes each point of its ideal
boundary. No orientation condition is imposed on the projective transformation. -/
theorem smul_eq_self_of_mem_idealBoundary_of_dist_le {A : Set ℍ} {C : ℝ} (a : PGL(2, ℝ))
    (h : ∀ z ∈ A, dist z (a • z) ≤ C) {ξ : OnePoint ℝ} (hξ : ξ ∈ idealBoundary A) :
    a • ξ = ξ := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
  have htop : ∞ ∈ idealBoundary (g⁻¹ • A) := by
    rw [idealBoundary_smul, mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact hξ
  have hconj : ∀ z ∈ g⁻¹ • A,
      dist z ((Matrix.ProjectiveSpecialLinearGroup.toPGL g⁻¹ * a *
        Matrix.ProjectiveSpecialLinearGroup.toPGL g) • z) ≤ C := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mul_smul, mul_smul, UpperHalfPlane.toPGL_smul, UpperHalfPlane.toPGL_smul,
      smul_inv_smul, dist_smul]
    exact h w hw
  have hfix := smul_infty_eq_self_of_dist_le _ hconj htop
  apply MulAction.injective g⁻¹
  simpa only [mul_smul, Matrix.ProjectiveSpecialLinearGroup.toPGL_smul, inv_smul_smul]
    using hfix

end Matrix.ProjGenLinGroup
