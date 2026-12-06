/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Radial first variation on Euclidean varifolds

For a scalar test profile `φ`, the tangential divergence of `x ↦ φ(x) (x - a)` is
`k φ(x) + Dφ(x)[P(x - a)]`, with `P` the projection onto the tangent `k`-plane. Integrating gives
an identity for the first variation in terms of the weight and the projected radial derivative.
For a profile of the squared radius, the derivative term is twice the scalar derivative times the
squared length of the projected position. This is the radial test used in Euclidean mass-ratio
monotonicity.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §40.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {W : Opens E}

/-- The tangential divergence of the radial field `y ↦ φ(y) (y - a)`. -/
theorem tangentialDivergence_smul_sub {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x)
    (a : E) (P : grassmannian ℝ E k) :
    tangentialDivergence (fun y ↦ φ y • (y - a)) x P =
      (k : ℝ) * φ x + fderiv ℝ φ x (P.val (x - a)) := by
  have hsub : DifferentiableAt ℝ (fun y : E ↦ y - a) x := differentiableAt_id.sub_const a
  rw [tangentialDivergence_def, fderiv_fun_smul hφ hsub, fderiv_sub_const, fderiv_fun_id,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, grassmannian.trace_eq P.property, smul_eq_mul, mul_comm (φ x)]
  congr 1
  have hcomp : P.val ∘L (fderiv ℝ φ x).smulRight (x - a) =
      (fderiv ℝ φ x).smulRight (P.val (x - a)) := by
    ext v
    simp
  rw [hcomp, ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
  rfl

/-- For a function of squared distance, the tangential divergence involves the squared length of
`P (x - a)`. Squared distance is differentiable at the center as well. -/
theorem tangentialDivergence_sqProfile (a x : E) (P : grassmannian ℝ E k) {c : ℝ → ℝ}
    (hc : DifferentiableAt ℝ c (‖x - a‖ ^ 2)) :
    tangentialDivergence (fun y ↦ c (‖y - a‖ ^ 2) • (y - a)) x P =
      (k : ℝ) * c (‖x - a‖ ^ 2) +
        2 * deriv c (‖x - a‖ ^ 2) * ‖P.val (x - a)‖ ^ 2 := by
  have hd := hc.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_sq_sub a x)
  change tangentialDivergence (fun y ↦ (c ∘ fun z : E ↦ ‖z - a‖ ^ 2) y • (y - a)) x P = _
  rw [tangentialDivergence_smul_sub hd.differentiableAt a P]
  rw [hd.fderiv]
  obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range P.property
  simp only [Function.comp_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [hP]
  have hip : ⟪x - a, (LinearMap.range P.val.toLinearMap).starProjection (x - a)⟫_ℝ =
      ‖(LinearMap.range P.val.toLinearMap).starProjection (x - a)‖ ^ 2 := by
    rw [real_inner_comm]
    exact Submodule.re_inner_starProjection_eq_normSq (LinearMap.range P.val.toLinearMap) (x - a)
  rw [hip]
  ring

/-- Multiply the position relative to `a` by a scalar test profile. The resulting vector field
has compact support in the domain of the profile. -/
def radialTestField (a : E) (φ : 𝓓^{1}(W, ℝ)) : 𝓓^{1}(W, E) where
  toFun x := φ x • (x - a)
  contDiff' := φ.contDiff.smul (contDiff_id.sub contDiff_const)
  hasCompactSupport' := φ.hasCompactSupport.smul_right
  tsupport_subset' := (tsupport_smul_subset_left (⇑φ) (fun x ↦ x - a)).trans φ.tsupport_subset

variable [MeasurableSpace E] [BorelSpace E] {V : Measure (W × grassmannian ℝ E k)}
  [IsFiniteMeasureOnCompacts V]

/-- The first variation of a radial test field is the sum of the weight term and the integral
of the derivative of the profile in the projected radial direction. -/
theorem firstVariation_radialTestField (a : E) (φ : 𝓓^{1}(W, ℝ)) :
    firstVariation V (radialTestField a φ) =
      (k : ℝ) * ∫ x, φ x ∂weight V +
        ∫ p : W × grassmannian ℝ E k,
          fderiv ℝ φ p.1 (p.2.val ((p.1 : E) - a)) ∂V := by
  have hπ : Continuous (fun p : W × grassmannian ℝ E k ↦ (p.1 : E)) :=
    continuous_subtypeVal.comp continuous_fst
  have hs : HasCompactSupport (fun p : W × grassmannian ℝ E k ↦ φ p.1) := by
    refine HasCompactSupport.intro (isProperMap_fst_of_compactSpace.isCompact_preimage
      (Topology.IsInducing.subtypeVal.isCompact_preimage' φ.hasCompactSupport
        (by simpa using φ.tsupport_subset))) ?_
    intro p hp
    exact image_eq_zero_of_notMem_tsupport hp
  have hφint : Integrable (fun p : W × grassmannian ℝ E k ↦ φ p.1) V :=
    (φ.continuous.comp hπ).integrable_of_hasCompactSupport hs
  have hpoint (p : W × grassmannian ℝ E k) :
      tangentialDivergence (radialTestField a φ) p.1 p.2 =
        (k : ℝ) * φ p.1 + fderiv ℝ φ p.1 (p.2.val ((p.1 : E) - a)) :=
    tangentialDivergence_smul_sub (φ.contDiff.differentiable one_ne_zero).differentiableAt a p.2
  have hderiv : Integrable (fun p : W × grassmannian ℝ E k ↦
      fderiv ℝ φ p.1 (p.2.val ((p.1 : E) - a))) V := by
    convert (integrable_tangentialDivergence (V := V) (radialTestField a φ)).sub
      (hφint.const_mul (k : ℝ)) using 1
    funext p
    simp [hpoint p]
  simp_rw [firstVariation_apply, hpoint]
  rw [integral_add (hφint.const_mul (k : ℝ)) hderiv, integral_const_mul,
    integral_weight φ.continuous.aestronglyMeasurable]

/-- For a stationary varifold, the weight term and the projected radial derivative cancel. -/
theorem IsStationary.integral_radialTestField (hV : IsStationary V) (a : E)
    (φ : 𝓓^{1}(W, ℝ)) :
    (k : ℝ) * ∫ x, φ x ∂weight V +
      ∫ p : W × grassmannian ℝ E k,
        fderiv ℝ φ p.1 (p.2.val ((p.1 : E) - a)) ∂V = 0 := by
  rw [← firstVariation_radialTestField, isStationary_iff.mp hV (radialTestField a φ)]

end Euclidean
