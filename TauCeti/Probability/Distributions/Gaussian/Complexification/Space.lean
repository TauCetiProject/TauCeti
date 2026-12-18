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
contractions, and its real inclusion is an isometry. The bounded coordinate maps
`reCLM` and `imCLM` are the maps through which the coordinate equivalence for Bochner spaces is
built. Completeness follows from equivalence with the product norm. Conjugation is a
norm-preserving conjugate-linear star structure, whose fixed points are exactly the real vectors.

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

/-- Conjugation `x + iy ↦ x - iy` on the Gaussian complexification, transported through
`equiv`. It is conjugate-linear and preserves the Gaussian norm. -/
instance : StarAddMonoid (GaussianComplexification p X) where
  star z := equiv.symm (Complexification.conj X (equiv z))
  star_involutive z := by simp
  star_add z w := by simp

/-- The algebraic identification intertwines the two conjugations. -/
@[simp] theorem equiv_star (z : GaussianComplexification p X) :
    equiv (star z) = Complexification.conj X (equiv z) := by simp [star]

/-- Conjugation on the Gaussian complexification is conjugate-linear. -/
instance : StarModule ℂ (GaussianComplexification p X) where
  star_smul c z := by
    apply equiv.injective
    simp only [equiv_star, map_smul, map_smulₛₗ, starRingEnd_apply]

variable [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

instance : NormedAddCommGroup (GaussianComplexification p X) := fast_instance%
  (Complexification.gaussianPairAddGroupNorm (X := X) (Fact.out : 1 ≤ p)
    (Fact.out : p ≠ ∞)).toNormedAddCommGroup

/-- The norm is the Gaussian norm of the underlying complexification. -/
theorem norm_def (z : GaussianComplexification p X) :
    ‖z‖ = Complexification.gaussianPairNorm p (equiv z) := by
  exact congrFun (Complexification.coe_gaussianPairAddGroupNorm
    (X := X) (Fact.out : 1 ≤ p) (Fact.out : p ≠ ∞)) (equiv z)

/-- Conjugation preserves the Gaussian complexification norm. -/
instance : NormedStarGroup (GaussianComplexification p X) where
  norm_star_le z := by simp [norm_def]

instance : NormedSpace ℂ (GaussianComplexification p X) where
  __ := (inferInstance : Module ℂ (GaussianComplexification p X))
  norm_smul_le c z := by
    rw [norm_def, map_smul, Complexification.gaussianPairNorm_smul, norm_def]

instance : NormedSpace ℝ (GaussianComplexification p X) := .restrictScalars ℝ ℂ _

-- After unfolding the synonym, the uniform structure of the `fast_instance%` norm above is
-- definitionally that of `gaussianPairAddGroupNorm.toNormedAddCommGroup`, which is the one the
-- completeness lemma is stated for.
instance [CompleteSpace X] : CompleteSpace (GaussianComplexification p X) := by
  unfold GaussianComplexification
  exact Complexification.completeSpace_gaussianPairAddGroupNorm Fact.out Fact.out

/-- The real coordinate as a contraction. -/
def reCLM : GaussianComplexification p X →L[ℝ] X :=
  (Complexification.reLm X ∘ₗ ((equiv (p := p)).restrictScalars ℝ).toLinearMap).mkContinuous
    1 (fun z ↦ by
      simpa only [LinearMap.coe_comp, Function.comp_apply, Complexification.reLm_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply, one_mul, norm_def] using
        Complexification.norm_re_le_gaussianPairNorm (p := p) Fact.out Fact.out (equiv z))

/-- The imaginary coordinate as a contraction. -/
def imCLM : GaussianComplexification p X →L[ℝ] X :=
  (Complexification.imLm X ∘ₗ ((equiv (p := p)).restrictScalars ℝ).toLinearMap).mkContinuous
    1 (fun z ↦ by
      simpa only [LinearMap.coe_comp, Function.comp_apply, Complexification.imLm_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply, one_mul, norm_def] using
        Complexification.norm_im_le_gaussianPairNorm (p := p) Fact.out Fact.out (equiv z))

@[simp] theorem reCLM_apply (z : GaussianComplexification p X) :
    reCLM z = (equiv z).re :=
  Complexification.reLm_apply (equiv z)

@[simp] theorem imCLM_apply (z : GaussianComplexification p X) :
    imCLM z = (equiv z).im :=
  Complexification.imLm_apply (equiv z)

/-- The real coordinate projection has operator norm at most one. -/
theorem norm_reCLM_le : ‖(reCLM : GaussianComplexification p X →L[ℝ] X)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The imaginary coordinate projection has operator norm at most one. -/
theorem norm_imCLM_le : ‖(imCLM : GaussianComplexification p X →L[ℝ] X)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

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
  equiv.injective (Complexification.ext
    ((reCLM_apply z).symm.trans (hr.trans (reCLM_apply w)))
    ((imCLM_apply z).symm.trans (hi.trans (imCLM_apply w))))

/-- The real copy of `X` in its Gaussian complexification is isometric. -/
def ofRealLI : X →ₗᵢ[ℝ] GaussianComplexification p X where
  toLinearMap := (equiv.symm.restrictScalars ℝ).toLinearMap ∘ₗ Complexification.ofRealLm X
  norm_map' x := by
    simpa only [LinearMap.coe_comp, Function.comp_apply, Complexification.ofRealLm_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply, norm_def,
      LinearEquiv.apply_symm_apply] using
      Complexification.gaussianPairNorm_ofReal
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' Fact.out x

@[simp] theorem equiv_ofRealLI (x : X) : equiv (ofRealLI x : GaussianComplexification p X) =
    Complexification.ofReal x :=
  (LinearEquiv.apply_symm_apply equiv _).trans (Complexification.ofRealLm_apply x)

/-- The real coordinate of a complex scalar multiple of a real vector. -/
theorem reCLM_smul_ofRealLI (c : ℂ) (x : X) :
    reCLM (c • ofRealLI x : GaussianComplexification p X) = c.re • x := by
  simp

/-- The real inclusion is fixed by conjugation. -/
@[simp] theorem star_ofRealLI (x : X) :
    star (ofRealLI x : GaussianComplexification p X) = ofRealLI x := by
  apply equiv.injective
  simp

/-- A vector is real precisely when conjugation fixes it. -/
@[simp] theorem isSelfAdjoint_iff_imCLM_eq_zero (z : GaussianComplexification p X) :
    IsSelfAdjoint z ↔ imCLM z = 0 := by
  constructor
  · intro h
    have hi : -imCLM z = imCLM z := by
      simpa only [imCLM_apply, equiv_star, Complexification.conj_im] using
        congrArg imCLM h.star_eq
    have htwo : (2 : ℝ) • imCLM z = 0 := by
      rw [two_smul]
      exact (congrArg (· + imCLM z) hi.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  · intro h
    simp only [imCLM_apply] at h
    apply ext <;> simp [h]

/-- A self-adjoint Gaussian vector is the inclusion of its real coordinate. -/
theorem ofRealLI_reCLM_of_isSelfAdjoint {z : GaussianComplexification p X}
    (hz : IsSelfAdjoint z) : ofRealLI (reCLM z) = z := by
  apply ext
  · simp only [reCLM_apply, equiv_ofRealLI, Complexification.ofReal_re]
  · simpa only [imCLM_apply, equiv_ofRealLI, Complexification.ofReal_im] using
      ((isSelfAdjoint_iff_imCLM_eq_zero z).mp hz).symm

/-- Every vector is the sum of its real and imaginary coordinates. -/
theorem re_add_I_smul_im (z : GaussianComplexification p X) :
    ofRealLI (reCLM z) + Complex.I • ofRealLI (imCLM z) = z :=
  (equiv (p := p)).injective (by
    simpa only [map_add, map_smul, reCLM_apply, imCLM_apply, equiv_ofRealLI] using
      Complexification.re_add_I_smul_im (equiv z))

/-- The norm is bounded by the sum of the coordinate norms. -/
theorem norm_le_norm_reCLM_add_norm_imCLM (z : GaussianComplexification p X) :
    ‖z‖ ≤ ‖reCLM z‖ + ‖imCLM z‖ := by
  simpa only [norm_def, reCLM_apply, imCLM_apply] using
    Complexification.gaussianPairNorm_le_norm_re_add_norm_im
      (Fact.out : 1 ≤ p) (Fact.out : p ≠ ∞) (equiv z)

end GaussianComplexification
end TauCeti
