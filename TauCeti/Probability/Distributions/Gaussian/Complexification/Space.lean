/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Complexification.Basic

/-!
# Gaussian complexifications as normed spaces

`TauCeti.GaussianComplexification p X` is the algebraic complexification of a real normed
space with the Gaussian norm at exponent `1 ≤ p < ∞`. Its coordinate projections are
contractions, and its real inclusion is an isometry. The coordinate maps provide measurability
for Bochner spaces. Completeness follows from equivalence with the product norm.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (Gaussian complexification).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The complexification of `X` equipped with the Gaussian norm at exponent `p`.
The normed space instances require `1 ≤ p < ∞`. -/
-- The carrier synonym is exposed so its algebraic structures can be reused definitionally.
@[expose] def GaussianComplexification (_p : ℝ≥0∞) (X : Type*) := Complexification X

namespace GaussianComplexification

variable {p : ℝ≥0∞} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

instance : AddCommGroup (GaussianComplexification p X) :=
  Complexification.instAddCommGroup

instance instModuleComplex : Module ℂ (GaussianComplexification p X) :=
  inferInstanceAs (Module ℂ (Complexification X))

/-- The algebraic identification with the usual complexification. -/
def equiv : GaussianComplexification p X ≃ₗ[ℂ] Complexification X := LinearEquiv.refl ℂ _

variable [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

instance : NormedAddCommGroup (GaussianComplexification p X) := fast_instance%
  (Complexification.gaussianPairAddGroupNorm (X := X) (Fact.out : 1 ≤ p)
    (Fact.out : p ≠ ∞)).toNormedAddCommGroup

/-- The norm is the Gaussian norm of the underlying complexification. -/
theorem norm_def (z : GaussianComplexification p X) :
    ‖z‖ = Complexification.gaussianPairNorm p (equiv z) := by
  exact congrFun (Complexification.coe_gaussianPairAddGroupNorm
    (X := X) (Fact.out : 1 ≤ p) (Fact.out : p ≠ ∞)) (equiv z)

instance : NormedSpace ℂ (GaussianComplexification p X) where
  __ := (inferInstance : Module ℂ (GaussianComplexification p X))
  norm_smul_le c z := by
    rw [norm_def, map_smul, Complexification.gaussianPairNorm_smul, norm_def]

instance : NormedSpace ℝ (GaussianComplexification p X) := .restrictScalars ℝ ℂ _

instance [CompleteSpace X] : CompleteSpace (GaussianComplexification p X) := by
  unfold GaussianComplexification
  exact Complexification.completeSpace_gaussianPairAddGroupNorm Fact.out Fact.out

/-- The real coordinate as a contraction. -/
def reCLM : GaussianComplexification p X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (equiv z).re
      map_add' := fun z w ↦ congrArg _ (map_add (equiv (p := p)) z w)
      map_smul' := fun c z ↦ by
        rw [← Complex.coe_smul, map_smul]
        simp }
    1 (fun z ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_def] using
        Complexification.norm_re_le_gaussianPairNorm Fact.out Fact.out (equiv z))

/-- The imaginary coordinate as a contraction. -/
def imCLM : GaussianComplexification p X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (equiv z).im
      map_add' := fun z w ↦ congrArg _ (map_add (equiv (p := p)) z w)
      map_smul' := fun c z ↦ by
        rw [← Complex.coe_smul, map_smul]
        simp }
    1 (fun z ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_def] using
        Complexification.norm_im_le_gaussianPairNorm Fact.out Fact.out (equiv z))

@[simp] theorem reCLM_apply (z : GaussianComplexification p X) :
    reCLM z = (equiv z).re := (rfl)

@[simp] theorem imCLM_apply (z : GaussianComplexification p X) :
    imCLM z = (equiv z).im := (rfl)

/-- The real coordinate projection has operator norm at most one. -/
theorem norm_reCLM_le : ‖(reCLM : GaussianComplexification p X →L[ℝ] X)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  simpa only [one_mul, reCLM_apply, norm_def] using
    Complexification.norm_re_le_gaussianPairNorm Fact.out Fact.out (equiv z)

/-- The imaginary coordinate projection has operator norm at most one. -/
theorem norm_imCLM_le : ‖(imCLM : GaussianComplexification p X →L[ℝ] X)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  simpa only [one_mul, imCLM_apply, norm_def] using
    Complexification.norm_im_le_gaussianPairNorm Fact.out Fact.out (equiv z)

/-- The real coordinate of a complex scalar multiple. -/
theorem reCLM_complex_smul (z : GaussianComplexification p X) (c : ℂ) :
    reCLM (c • z) = c.re • reCLM z - c.im • imCLM z := by
  simp

/-- The imaginary coordinate of a complex scalar multiple. -/
theorem imCLM_complex_smul (z : GaussianComplexification p X) (c : ℂ) :
    imCLM (c • z) = c.im • reCLM z + c.re • imCLM z := by
  simp

/-- Equality in the Gaussian complexification is equality of both coordinates. -/
@[ext] theorem ext {z w : GaussianComplexification p X}
    (hr : reCLM z = reCLM w) (hi : imCLM z = imCLM w) : z = w :=
  equiv.injective (Complexification.ext hr hi)

/-- The real copy of `X` in its Gaussian complexification is isometric. -/
def ofRealLI : X →ₗᵢ[ℝ] GaussianComplexification p X where
  toFun x := equiv.symm (Complexification.ofReal x)
  map_add' x y := by
    simp only [← Complexification.ofRealLm_apply, map_add]
  map_smul' c x := by
    rw [← Complexification.ofRealLm_apply, map_smul]
    rw [Complexification.ofRealLm_apply]
    exact (equiv.symm.restrictScalars ℝ).map_smul c _
  norm_map' x := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simpa only [norm_def, LinearEquiv.apply_symm_apply] using
      Complexification.gaussianPairNorm_ofReal
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' Fact.out x

@[simp] theorem equiv_ofRealLI (x : X) : equiv (ofRealLI x : GaussianComplexification p X) =
    Complexification.ofReal x := LinearEquiv.apply_symm_apply _ _

/-- Every vector is the sum of its real and imaginary coordinates. -/
theorem re_add_I_smul_im (z : GaussianComplexification p X) :
    ofRealLI (reCLM z) + Complex.I • ofRealLI (imCLM z) = z :=
  (equiv (p := p)).injective (by
    simpa only [map_add, map_smul, reCLM_apply, imCLM_apply, equiv_ofRealLI] using
      Complexification.re_add_I_smul_im (equiv z))

/-- The norm is bounded by the sum of the coordinate norms. -/
theorem norm_le (z : GaussianComplexification p X) : ‖z‖ ≤ ‖reCLM z‖ + ‖imCLM z‖ := by
  simpa only [norm_def, reCLM_apply, imCLM_apply] using
    Complexification.gaussianPairNorm_le_norm_re_add_norm_im
      (Fact.out : 1 ≤ p) (Fact.out : p ≠ ∞) (equiv z)

end GaussianComplexification
end TauCeti
