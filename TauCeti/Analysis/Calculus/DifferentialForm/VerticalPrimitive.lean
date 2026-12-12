/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Vertical primitives on a disk

Integrating a continuous Banach-valued coefficient vertically from a horizontal diameter
gives a right inverse to differentiation in the imaginary direction. The fixed-interval
formula lets us apply `ContDiffOn.parametric_intervalIntegral` on the disk itself,
so the coefficient need only be regular inside the disk. This constructs the coefficient
of a primitive of a planar two-form in the order `dy ∧ dx`.
-/

public section

open Set Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a z : ℂ} {r : ℝ} {f : ℂ → F}

/-- The vertical segment from the horizontal diameter to a point of an open disk
stays inside the disk, including the projection onto the diameter. -/
theorem Complex.re_add_mul_I_mem_ball (hz : z ∈ ball a r) {t : ℝ}
    (ht : t ∈ uIcc a.im z.im) : (z.re : ℂ) + t * Complex.I ∈ ball a r := by
  refine mem_ball_iff_norm.mpr (lt_of_le_of_lt ?_ (mem_ball_iff_norm.mp hz))
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
    neg_zero, add_zero, zero_add]
  simpa only [sq] using add_le_add_right (sq_le_sq.mpr (abs_sub_left_of_mem_uIcc ht))
    ((z.re - a.re) * (z.re - a.re))

namespace TauCeti

/-- The oriented vertical integral from height `b` to `z.im` at fixed real coordinate. -/
noncomputable def planarVerticalPrimitive (f : ℂ → F) (b : ℝ) (z : ℂ) : F :=
  ∫ t in b..z.im, f (z.re + t * Complex.I)

/-- The variable-limit formula for the vertical primitive. -/
theorem planarVerticalPrimitive_def (f : ℂ → F) (b : ℝ) (z : ℂ) :
    planarVerticalPrimitive f b z = ∫ t in b..z.im, f (z.re + t * Complex.I) := (rfl)

/-- The primitive is normalized to vanish on the starting horizontal line. -/
@[simp]
theorem planarVerticalPrimitive_im (f : ℂ → F) (z : ℂ) :
    planarVerticalPrimitive f z.im z = 0 := by
  simp [planarVerticalPrimitive_def]

/-- Affine substitution keeps the integral on a fixed interval on both sides of the
starting line, with the signed height as prefactor. -/
theorem planarVerticalPrimitive_eq_smul_integral (f : ℂ → F) (b : ℝ) (z : ℂ) :
    planarVerticalPrimitive f b z = (z.im - b) •
      ∫ s in (0 : ℝ)..1, f (z.re + (b + (z.im - b) * s : ℝ) * Complex.I) := by
  simpa [planarVerticalPrimitive_def] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t : ℝ ↦ f (z.re + t * Complex.I)) (z.im - b) b).symm

/-- Vertical integration from the horizontal diameter preserves every finite order
of regularity and smoothness on an open disk. -/
theorem _root_.ContDiffOn.planarVerticalPrimitive {n : ℕ∞}
    (hf : ContDiffOn ℝ n f (ball a r)) :
    ContDiffOn ℝ n (TauCeti.planarVerticalPrimitive f a.im) (ball a r) := by
  let L : ℂ × ℝ → ℂ := fun p ↦ p.1.re + (a.im + (p.1.im - a.im) * p.2 : ℝ) * Complex.I
  have hL : ContDiff ℝ n L := by
    exact (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
        (((Complex.imCLM.contDiff.comp contDiff_fst).sub contDiff_const).mul contDiff_snd))).mul
          contDiff_const)
  have hi : ContDiffOn ℝ n (fun z ↦ ∫ s in (0 : ℝ)..1, f (L (z, s))) (ball a r) := by
    apply ContDiffOn.parametric_intervalIntegral isOpen_ball
    rw [uIcc_of_le zero_le_one]
    refine hf.comp hL.contDiffOn ?_
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    refine Complex.re_add_mul_I_mem_ball hz (t := a.im + (z.im - a.im) * s) ?_
    rw [← segment_eq_uIcc]
    simpa [AffineMap.lineMap_apply_ring', mul_comm, add_comm] using
      lineMap_mem_segment ℝ a.im z.im hs
  have hh : ContDiff ℝ n (fun z : ℂ ↦ z.im - a.im) :=
    Complex.imCLM.contDiff.sub contDiff_const
  refine (hh.contDiffOn.smul hi).congr fun z _ ↦ ?_
  exact planarVerticalPrimitive_eq_smul_integral f a.im z

/-- The derivative along the vertical line through `z` recovers the coefficient.
Only continuity is required for this partial derivative. -/
theorem _root_.ContinuousOn.hasDerivAt_planarVerticalPrimitive [CompleteSpace F]
    (hf : ContinuousOn f (ball a r)) (hz : z ∈ ball a r) :
    HasDerivAt (fun t : ℝ ↦ planarVerticalPrimitive f a.im (z.re + t * Complex.I))
      (f z) z.im := by
  let l : ℝ → ℂ := fun t ↦ z.re + t * Complex.I
  have hl : Continuous l := by unfold l; fun_prop
  have hv : IsOpen (l ⁻¹' ball a r) := isOpen_ball.preimage hl
  have hc : ContinuousOn (f ∘ l) (l ⁻¹' ball a r) :=
    hf.comp hl.continuousOn (mapsTo_preimage _ _)
  have hm : z.im ∈ l ⁻¹' ball a r := by simpa [l] using hz
  have hi : IntervalIntegrable (f ∘ l) volume a.im z.im := (hc.mono
    (fun _ ht ↦ Complex.re_add_mul_I_mem_ball hz ht)).intervalIntegrable
  simpa [planarVerticalPrimitive_def, l, Function.comp_def] using
    intervalIntegral.integral_hasDerivAt_right hi (hc.stronglyMeasurableAtFilter hv _ hm)
      (hc.continuousAt (hv.mem_nhds hm))

/-- The value in the imaginary direction of the Fréchet derivative
of the vertical primitive. -/
theorem _root_.ContDiffOn.fderiv_planarVerticalPrimitive_I [CompleteSpace F]
    (hf : ContDiffOn ℝ 1 f (ball a r)) (hz : z ∈ ball a r) :
    fderiv ℝ (planarVerticalPrimitive f a.im) z Complex.I = f z := by
  have hp := (ContDiffOn.planarVerticalPrimitive (n := 1) hf).differentiableOn one_ne_zero
  have hl : HasDerivAt (fun t : ℝ ↦ (z.re : ℂ) + t * Complex.I) Complex.I z.im := by
    simpa [Complex.real_smul] using
      ((hasDerivAt_id' z.im).smul_const Complex.I).const_add (z.re : ℂ)
  have hm : (z.re : ℂ) + z.im * Complex.I ∈ ball a r := by simpa using hz
  have hd := (hp.differentiableAt (isOpen_ball.mem_nhds hm)).hasFDerivAt
  refine HasDerivAt.unique ?_ (hf.continuousOn.hasDerivAt_planarVerticalPrimitive hz)
  simpa only [Function.comp_def, Complex.re_add_im] using hd.comp_hasDerivAt z.im hl

end TauCeti
