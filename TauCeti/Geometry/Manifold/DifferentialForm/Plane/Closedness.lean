/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Opens
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.Wedge

/-!
# Closed complex-valued `(0,1)`-forms on a planar domain

A form `a dbar z` with differentiable scalar coefficient on an open subset of the plane
is closed exactly when the conjugate of its coefficient is holomorphic. The exterior
derivative vanishes at a point exactly when the conjugate coefficient is complex
differentiable there. In both statements the coefficient may be read in any ambient
representative on the open set.

The two-form coefficient of the exterior derivative in the positive real frame is
`-2i ∂_z a`. Complex conjugation switches the Wirtinger derivatives, so its
vanishing is the Cauchy–Riemann equation for the conjugate coefficient.
-/

public section

open Complex Set TopologicalSpace
open scoped ComplexConjugate Manifold

namespace TauCeti

/-- A planar alternating two-form vanishes at a point exactly when its coefficient
in the real coordinate frame does. -/
theorem planarTwoFormCoeff_apply_eq_zero_iff {U : Opens ℂ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (η : RoughForm 𝓘(ℝ, ℂ) U F 2) (z : U) :
    planarTwoFormCoeff η z = 0 ↔ η z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · conv_lhs => rw [roughForm_two_eq_wedgeWith_complexDx_wedge_complexDy η]
    ext v
    rw [RoughForm.wedgeWith_ofFunction_mpullback_apply, h, map_zero,
      zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  · simp only [planarTwoFormCoeff_apply, h, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]

variable {U : Opens ℂ} {a : U → ℂ} {a' : ℂ → ℂ}

private theorem planarTwoFormCoeff_mextDeriv_wedgeWith_complexDzBar_eq_zero_iff
    (ha_eq : ∀ z : U, a' z = a z) {z : U}
    (ha : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a z) :
    planarTwoFormCoeff (mextDeriv (RoughForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℂ).flip
      (RoughForm.ofFunction 𝓘(ℝ, ℂ) a)
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) SmoothForm.complexDzBar.val))) z = 0 ↔
      DifferentiableAt ℂ (conj ∘ a') (z : ℂ) := by
  have ha' : DifferentiableAt ℝ a' (z : ℂ) := by
    have heq : a' ∘ (Subtype.val : U → ℂ) = a := funext ha_eq
    exact mdifferentiableAt_iff_differentiableAt.mp
      (Manifold.mdifferentiableAt_comp_subtype_val_iff.mp (heq ▸ ha))
  have hc : DifferentiableAt ℝ (conj ∘ a') (z : ℂ) :=
    (Complex.conjCLE.hasFDerivAt.comp _ ha'.hasFDerivAt).differentiableAt
  have hw := conjWirtingerDeriv_conj_comp_apply a' (z : ℂ) 1
  change conjWirtingerDeriv (conj ∘ a') (z : ℂ) 1 = _ at hw
  rw [planarTwoFormCoeff_mextDeriv_wedgeWith_complexDzBar ha_eq ha,
    differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hc, hw, smul_eq_mul]
  simp [mul_eq_zero, Complex.I_ne_zero]

/-- The native exterior derivative of `a dbar z` vanishes at a point of an open planar domain
exactly when the conjugate of the coefficient is complex differentiable there. -/
theorem mextDeriv_wedgeWith_complexDzBar_apply_eq_zero_iff
    (ha_eq : ∀ z : U, a' z = a z) {z : U}
    (ha : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a z) :
    mextDeriv (RoughForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℂ).flip
      (RoughForm.ofFunction 𝓘(ℝ, ℂ) a)
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) SmoothForm.complexDzBar.val)) z = 0 ↔
      DifferentiableAt ℂ (conj ∘ a') (z : ℂ) := by
  rw [← planarTwoFormCoeff_apply_eq_zero_iff,
    planarTwoFormCoeff_mextDeriv_wedgeWith_complexDzBar_eq_zero_iff ha_eq ha]

/-- The scalar form `a dbar z` is closed on an open planar domain exactly when the conjugate
coefficient is holomorphic there. The differentiable coefficient is given on the actual
open subtype, and its ambient representative need only agree there. -/
theorem mextDeriv_wedgeWith_complexDzBar_eq_zero_iff
    (ha_eq : ∀ z : U, a' z = a z) (ha : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a) :
    mextDeriv (RoughForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℂ).flip
      (RoughForm.ofFunction 𝓘(ℝ, ℂ) a)
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) SmoothForm.complexDzBar.val)) = 0 ↔
      DifferentiableOn ℂ (conj ∘ a') (U : Set ℂ) := by
  constructor
  · intro h z hz
    exact ((mextDeriv_wedgeWith_complexDzBar_apply_eq_zero_iff ha_eq (ha ⟨z, hz⟩)).1
      (congrFun h ⟨z, hz⟩)).differentiableWithinAt
  · intro h
    apply planarTwoFormCoeff_injective
    funext z
    rw [planarTwoFormCoeff_zero, planarTwoFormCoeff_mextDeriv_wedgeWith_complexDzBar_eq_zero_iff
      ha_eq (ha z)]
    exact (h z z.property).differentiableAt (U.isOpen.mem_nhds z.property)

end TauCeti
