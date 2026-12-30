/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.Complex.SlitPlane
public import TauCeti.Analysis.SpecialFunctions.Complex.PolarCoord
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Polar coordinates cut along the positive real axis

Shifting the angle in Mathlib's `Complex.polarCoord` by π and negating the complex
coordinate gives a smooth branch with argument in (0, 2π). This places the cut at
the initial point of the usual counterclockwise parametrization of the unit circle.
-/

public noncomputable section

open TopologicalSpace Set Complex
open scoped Manifold Real ContDiff

namespace TauCeti

/-- Positive radii with angles strictly between zero and one full turn. -/
abbrev polarStrip : Opens (ℝ × ℝ) :=
  ⟨Ioi (0 : ℝ) ×ˢ Ioo 0 (2 * π), isOpen_Ioi.prod isOpen_Ioo⟩

/-- The complex plane cut along the nonnegative real ray. -/
abbrev positiveRayCompl : Opens ℂ :=
  ⟨{z : ℂ | -z ∈ slitPlane}, isOpen_setOf_neg_mem_slitPlane⟩

/-- The polar strip excludes both endpoints of the angle interval. -/
@[simp↓] theorem mem_polarStrip {p : ℝ × ℝ} :
    p ∈ polarStrip ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 2 * π := Iff.rfl

/-- The removed ray consists of points with zero imaginary part and nonnegative real part. -/
@[simp↓] theorem mem_positiveRayCompl {z : ℂ} :
    z ∈ positiveRayCompl ↔ z.re < 0 ∨ z.im ≠ 0 := by
  simp [positiveRayCompl, Complex.slitPlane]

/-- Subtracting π from the angle negates the Cartesian point. -/
theorem polarCoord_symm_sub_pi (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ - π) = -Complex.polarCoord.symm (r, θ) := by
  simp only [Complex.polarCoord_symm_apply, Real.cos_sub_pi, Real.sin_sub_pi, ofReal_neg]
  ring

private theorem shifted_mem_target (p : polarStrip) :
    ((p : ℝ × ℝ).1, (p : ℝ × ℝ).2 - π) ∈ Complex.polarCoord.target := by
  obtain ⟨hr, hθ, hθ'⟩ := p.property
  rw [Complex.polarCoord_target]
  exact ⟨hr, by linarith, by linarith⟩

private theorem shifted_mem_strip (z : positiveRayCompl) :
    (‖(z : ℂ)‖, (log (-(z : ℂ))).im + π) ∈ polarStrip := by
  have h := Complex.polarCoord.map_source (x := -(z : ℂ)) z.property
  rw [Complex.polarCoord_apply, Complex.polarCoord_target, norm_neg] at h
  rw [log_im]
  exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

/-- Smooth polar parametrization with the nonnegative real ray removed. -/
def polarCoordDiffeomorph :
    polarStrip ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℂ)⟯ positiveRayCompl where
  toFun p := ⟨Complex.polarCoord.symm p, by
    have h := Complex.polarCoord.map_target (shifted_mem_target p)
    rw [polarCoord_symm_sub_pi] at h
    exact h⟩
  invFun z := ⟨_, shifted_mem_strip z⟩
  left_inv p := by
    apply Subtype.ext
    have h := Complex.polarCoord.right_inv (shifted_mem_target p)
    rw [polarCoord_symm_sub_pi, Complex.polarCoord_apply, norm_neg] at h
    rw [Prod.mk.injEq] at h
    refine Prod.ext h.1 ?_
    dsimp only
    rw [log_im, h.2, sub_add_cancel]
  right_inv z := by
    apply Subtype.ext
    have h := Complex.polarCoord.left_inv (x := -(z : ℂ)) z.property
    rw [Complex.polarCoord_apply, norm_neg] at h
    rw [← neg_inj, ← polarCoord_symm_sub_pi, add_sub_cancel_right, log_im]
    exact h
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    have h : ContDiff ℝ ∞ Complex.polarCoord.symm := by
      simpa only [zero_add] using contDiff_add_polarCoord_symm (n := ∞) 0
    exact h.contMDiff.comp contMDiff_subtypeVal
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    intro z
    apply (contMDiffAt_subtype_iff (f := fun w : ℂ ↦ (‖w‖, (log (-w)).im + π))).mpr
    apply ContDiffAt.contMDiffAt
    have hz : -(z : ℂ) ∈ slitPlane := z.property
    have hlog := (Complex.contDiffAt_log (n := ∞) hz).restrict_scalars ℝ
    exact (contDiffAt_norm ℝ (neg_ne_zero.mp (slitPlane_ne_zero hz))).prodMk
      ((imCLM.contDiff.contDiffAt.comp _ (hlog.comp _ contDiffAt_id.neg)).add contDiffAt_const)

/-- The forward map is the usual polar parametrization. -/
@[simp] theorem polarCoordDiffeomorph_apply (p : polarStrip) :
    (polarCoordDiffeomorph p : ℂ) = Complex.polarCoord.symm p := (rfl)

/-- The inverse recovers the radius and the argument in (0, 2π). -/
@[simp] theorem polarCoordDiffeomorph_symm_apply (z : positiveRayCompl) :
    (polarCoordDiffeomorph.symm z : ℝ × ℝ) = (‖(z : ℂ)‖, (log (-(z : ℂ))).im + π) := (rfl)

end TauCeti
