/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SlitPlane
public import TauCeti.Analysis.SpecialFunctions.Complex.PolarCoord
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace

/-!
# Angular and radial logarithmic forms

The imaginary and real parts of the logarithmic differential of the inclusion of an open
plane domain give the angular and logarithmic radial forms away from zero. Their polar
pullbacks are independent of any choice of argument. On the plane cut
along the nonnegative real ray, `mextDeriv_angle_add_log_norm` exhibits a primitive for their sum.

In the flat evaluations below, `erw` identifies the tangent space at a point of an open
subset of a model space with the model space itself.
-/

public noncomputable section

open TopologicalSpace Complex
open scoped Manifold Real ContDiff Topology

open TauCeti

namespace TopologicalSpace.Opens

variable (V : Opens ℂ)

/-- The angular form on a plane domain, meaningful away from zero. -/
def angularForm : RoughForm 𝓘(ℝ, ℂ) V ℝ 1 :=
  RoughForm.mapCoeff imCLM (mlogDeriv 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ))

/-- The imaginary part of the logarithmic differential as a whole form. -/
theorem angularForm_def :
    angularForm V = RoughForm.mapCoeff imCLM (mlogDeriv 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ)) := (rfl)

/-- The logarithmic radial form on a plane domain, meaningful away from zero. -/
def logRadiusForm : RoughForm 𝓘(ℝ, ℂ) V ℝ 1 :=
  RoughForm.mapCoeff reCLM (mlogDeriv 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ))

/-- The real part of the logarithmic differential as a whole form. -/
theorem logRadiusForm_def :
    logRadiusForm V = RoughForm.mapCoeff reCLM (mlogDeriv 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ)) := (rfl)

/-- Cartesian coordinates of the angular form. -/
@[simp] theorem angularForm_apply (z : V) (v : Fin 1 → ℂ) :
    angularForm V z v = (-(z : ℂ).im * (v 0).re + (z : ℂ).re * (v 0).im) /
      ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) := by
  erw [angularForm_def, RoughForm.mapCoeff_apply, mlogDeriv_apply,
    Manifold.mvfderiv_subtype_val_apply,
    imCLM_apply, inv_mul_eq_div, div_im, normSq_apply]
  ring

/-- Cartesian coordinates of the logarithmic radial form. -/
@[simp] theorem logRadiusForm_apply (z : V) (v : Fin 1 → ℂ) :
    logRadiusForm V z v = ((z : ℂ).re * (v 0).re + (z : ℂ).im * (v 0).im) /
      ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) := by
  erw [logRadiusForm_def, RoughForm.mapCoeff_apply, mlogDeriv_apply,
    Manifold.mvfderiv_subtype_val_apply, reCLM_apply, inv_mul_eq_div, div_re, normSq_apply]
  ring

end TopologicalSpace.Opens

namespace TauCeti

open TopologicalSpace.Opens

variable {V : Opens ℂ} {U : Opens (ℝ × ℝ)} {φ : U → V}

/-- The angular form is smooth off the origin. -/
theorem isSmoothForm_angularForm {n : WithTop ℕ∞} (h : (0 : ℂ) ∉ V) :
    IsSmoothForm 𝓘(ℝ, ℂ) n (angularForm V) :=
  (isSmoothForm_mlogDeriv contMDiff_subtypeVal
    (fun z : V ↦ ne_of_mem_of_not_mem z.property h)).mapCoeff imCLM

/-- The logarithmic radial form is smooth off the origin. -/
theorem isSmoothForm_logRadiusForm {n : WithTop ℕ∞} (h : (0 : ℂ) ∉ V) :
    IsSmoothForm 𝓘(ℝ, ℂ) n (logRadiusForm V) :=
  (isSmoothForm_mlogDeriv contMDiff_subtypeVal
    (fun z : V ↦ ne_of_mem_of_not_mem z.property h)).mapCoeff reCLM

/-- In polar coordinates the logarithmic differential is dr/r + i dθ. -/
theorem mpullback_mlogDeriv_polarCoord_symm_apply
    (hφ : Subtype.val ∘ φ = Complex.polarCoord.symm ∘ Subtype.val)
    (p : U) (hp : (p : ℝ × ℝ).1 ≠ 0) (v : Fin 1 → ℝ × ℝ) :
    mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) φ (mlogDeriv 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ)) p v =
      ↑((v 0).1 / (p : ℝ × ℝ).1) + ↑(v 0).2 * I := by
  have he : (φ p : ℂ) = Complex.polarCoord.symm p := congrFun hφ p
  have hz : (φ p : ℂ) ≠ 0 := by
    rw [he, Complex.polarCoord_symm_apply, ← Complex.exp_ofReal_mul_I]
    exact mul_ne_zero (ofReal_ne_zero.mpr hp) (exp_ne_zero _)
  erw [mpullback_apply, mlogDeriv_apply, Manifold.mvfderiv_subtype_val_apply,
    Manifold.mfderiv_apply_of_subtype_val_comp_eq hφ, mfderiv_eq_fderiv,
    fderiv_complexPolarCoord_symm, inv_mul_eq_div, div_eq_iff hz]
  -- Both fromTangentSpace maps in mfderiv_eq_fderiv are identities on model spaces.
  change fderivComplexPolarCoordSymm p (v 0) = _
  rw [he, Complex.polarCoord_symm_apply, fderivComplexPolarCoordSymm_apply]
  apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin] <;> field_simp

/-- The polar pullback of the angular form is the second coordinate differential. -/
theorem mpullback_angularForm_polarCoord_symm
    (hφ : Subtype.val ∘ φ = Complex.polarCoord.symm ∘ Subtype.val)
    (hp : ∀ p : U, (p : ℝ × ℝ).1 ≠ 0) :
    mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) φ (angularForm V) =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) fun p : U ↦ (p : ℝ × ℝ).2) := by
  apply (RoughForm.flatOneFormEquiv U).injective
  funext p
  apply ContinuousLinearMap.ext
  intro v
  rw [RoughForm.flatOneFormEquiv_mextDeriv_ofFunction Prod.snd, fderiv_snd,
    RoughForm.flatOneFormEquiv_apply, angularForm_def, mpullback_mapCoeff]
  erw [RoughForm.mapCoeff_apply, mpullback_mlogDeriv_polarCoord_symm_apply hφ p (hp p)]
  simp

/-- The polar pullback of the logarithmic radial form is the first coordinate
differential divided by the radius, with both sides zero at radius zero. -/
theorem mpullback_logRadiusForm_polarCoord_symm
    (hφ : Subtype.val ∘ φ = Complex.polarCoord.symm ∘ Subtype.val) :
    mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) φ (logRadiusForm V) =
      fun p : U ↦ (p : ℝ × ℝ).1⁻¹ •
        mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) fun q : U ↦ (q : ℝ × ℝ).1) p := by
  apply (RoughForm.flatOneFormEquiv U).injective
  funext p
  apply ContinuousLinearMap.ext
  intro v
  have h := DFunLike.congr_fun
    (RoughForm.flatOneFormEquiv_mextDeriv_ofFunction Prod.fst p) v
  rw [RoughForm.flatOneFormEquiv_apply, fderiv_fst] at h
  rw [logRadiusForm_def, mpullback_mapCoeff, RoughForm.flatOneFormEquiv_apply,
    RoughForm.flatOneFormEquiv_apply]
  erw [RoughForm.mapCoeff_apply, _root_.smul_apply, h]
  by_cases hp : (p : ℝ × ℝ).1 = 0
  · have hz : (φ p : ℂ) = 0 := by
      rw [show (φ p : ℂ) = Complex.polarCoord.symm p from congrFun hφ p,
        Complex.polarCoord_symm_apply, hp]
      simp
    erw [mpullback_apply, mlogDeriv_apply]
    simp [hz, hp]
  · erw [mpullback_mlogDeriv_polarCoord_symm_apply hφ p hp]
    simp [-ofReal_div, inv_mul_eq_div]

/-- On a domain avoiding the nonnegative real ray, any real-linear component of
the logarithmic differential has the corresponding component of log(-z) as a primitive. -/
theorem mextDeriv_ofFunction_log_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hV : V ≤ positiveRayCompl) (L : ℂ →L[ℝ] F) (c : F) :
    mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℂ) fun z : V ↦ L (log (-(z : ℂ))) + c) =
      RoughForm.mapCoeff L (mlogDeriv 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ)) := by
  let g : V → ℂ := fun z ↦ log (-(z : ℂ))
  have hz (z : V) : -(z : ℂ) ∈ slitPlane := hV z.property
  funext z
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z := by
    have hlog := (Complex.contDiffAt_log (n := 1) (hz z)).restrict_scalars ℝ
    have h := hlog.comp (z : ℂ) contDiffAt_id.neg
    exact ((contMDiffAt_subtype_iff (f := fun w : ℂ ↦ log (-w))).mpr
      h.contMDiffAt).mdifferentiableAt one_ne_zero
  have he : ∀ᶠ y : V in 𝓝 z, (y : ℂ) = -1 * exp (g y) :=
    Filter.Eventually.of_forall fun y ↦ by simp [g, exp_log (slitPlane_ne_zero (hz y))]
  rw [mextDeriv_ofFunction_eq_of_eventuallyEq_add_const
    (f := fun w : V ↦ L (log (-(w : ℂ))) + c) (g := L ∘ g) (c := c)
    (Filter.Eventually.of_forall fun _ ↦ rfl)]
  ext v
  rw [RoughForm.mapCoeff_apply, mlogDeriv_eq_of_eventuallyEq_mul_exp (by simp) hg he]
  simp only [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rw [mvfderiv_comp_apply_of_differentiableAt L.differentiableAt hg, L.fderiv]

/-- On the slit branch the angle plus the log radius is a primitive of the sum
of the angular and logarithmic radial forms. -/
theorem mextDeriv_angle_add_log_norm (hV : V ≤ positiveRayCompl) :
    mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℂ) fun z : V ↦
      (log (-(z : ℂ))).im + π + Real.log ‖(z : ℂ)‖) = angularForm V + logRadiusForm V := by
  have h (z : V) : (log (-(z : ℂ))).im + π + Real.log ‖(z : ℂ)‖ =
      (imCLM + reCLM) (log (-(z : ℂ))) + π := by
    simp [log_re, add_right_comm]
  simp_rw [h]
  rw [mextDeriv_ofFunction_log_neg hV, angularForm_def, logRadiusForm_def]
  funext z
  ext v
  simp [RoughForm.mapCoeff_apply]

end TauCeti
