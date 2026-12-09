/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import TauCeti.Analysis.Calculus.FDeriv.Norm
public import TauCeti.Analysis.Distribution.TestFunction.Divergence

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
* Adapted from Riccardo Brasca, *ColdingMinicozziTheory*,
  [radial divergence](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/8e1333be2e7d1c725f91c4bd446c186a2961a5a2/ForTauCeti/Geometry/MeasureTheory/Varifold/FirstVariationRadial.lean),
  [radial stationarity](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/8e1333be2e7d1c725f91c4bd446c186a2961a5a2/ForTauCeti/Geometry/MeasureTheory/Varifold/FirstVariationRadialStationary.lean), and
  [squared-radius profiles](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/8e1333be2e7d1c725f91c4bd446c186a2961a5a2/ForTauCeti/Geometry/MeasureTheory/Varifold/Monotonicity/SquaredProfile.lean).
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
  rw [tangentialDivergence_smul (X := fun y : E ↦ y - a) hφ
    (differentiableAt_id.sub_const a)]
  simp [tangentialDivergence_def, fderiv_sub_const, grassmannian.trace_eq P.property, mul_comm]

/-- For a function of squared distance, the tangential divergence involves the squared length of
`P (x - a)`. Squared distance is differentiable at the center as well. -/
theorem tangentialDivergence_comp_norm_sub_sq_smul_sub (a x : E) (P : grassmannian ℝ E k)
    {c : ℝ → ℝ}
    (hc : DifferentiableAt ℝ c (‖x - a‖ ^ 2)) :
    tangentialDivergence (fun y ↦ c (‖y - a‖ ^ 2) • (y - a)) x P =
      (k : ℝ) * c (‖x - a‖ ^ 2) +
        2 * deriv c (‖x - a‖ ^ 2) * ‖P.val (x - a)‖ ^ 2 := by
  have hd : HasFDerivAt (fun y ↦ c (‖y - a‖ ^ 2))
      (deriv c (‖x - a‖ ^ 2) • 2 • innerSL ℝ (x - a)) x :=
    hc.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_sq_sub a x)
  rw [tangentialDivergence_smul_sub hd.differentiableAt a P]
  rw [hd.fderiv]
  obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range P.property
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [hP]
  have hip : ⟪x - a, (LinearMap.range P.val.toLinearMap).starProjection (x - a)⟫_ℝ =
      ‖(LinearMap.range P.val.toLinearMap).starProjection (x - a)‖ ^ 2 := by
    rw [real_inner_comm]
    exact Submodule.re_inner_starProjection_eq_normSq (LinearMap.range P.val.toLinearMap) (x - a)
  rw [hip]
  ring

variable [MeasurableSpace E] [BorelSpace E] {V : Measure (W × grassmannian ℝ E k)}
  [IsFiniteMeasureOnCompacts V]

/-- The first variation of a radial test field is the sum of the weight term and the integral
of the derivative of the profile in the projected radial direction, for a varifold finite on
compact sets. -/
theorem firstVariation_smulTestField_sub (a : E) (φ : 𝓓^{1}(W, ℝ)) :
    firstVariation V (TauCeti.smulTestField (b := fun x : E ↦ x - a)
      (contDiff_id.sub contDiff_const).contDiffOn φ) =
      (k : ℝ) * ∫ x, φ x ∂weight V +
        ∫ p : W × grassmannian ℝ E k,
          fderiv ℝ φ p.1 (p.2.val ((p.1 : E) - a)) ∂V := by
  have hφweight : Integrable φ (weight V) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero
      (s := tsupport φ) ?_ (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
    exact φ.continuous.continuousOn.integrableOn_of_subset_isCompact φ.hasCompactSupport
      φ.hasCompactSupport.measurableSet Subset.rfl
      (weight_lt_top_of_isCompact φ.hasCompactSupport φ.tsupport_subset).ne
  have hφint : Integrable (fun p : W × grassmannian ℝ E k ↦ φ p.1) V := by
    rw [weight_def] at hφweight
    exact hφweight.comp_measurable (measurable_subtypeVal.comp measurable_fst)
  have hpoint (p : W × grassmannian ℝ E k) :
      tangentialDivergence (TauCeti.smulTestField (b := fun x : E ↦ x - a)
        (contDiff_id.sub contDiff_const).contDiffOn φ) p.1 p.2 =
        (k : ℝ) * φ p.1 + fderiv ℝ φ p.1 (p.2.val ((p.1 : E) - a)) := by
    rw [TauCeti.coe_smulTestField]
    exact tangentialDivergence_smul_sub
      (φ.contDiff.differentiable one_ne_zero).differentiableAt a p.2
  have hderiv : Integrable (fun p : W × grassmannian ℝ E k ↦
      fderiv ℝ φ p.1 (p.2.val ((p.1 : E) - a))) V := by
    convert (integrable_tangentialDivergence (V := V)
      (TauCeti.smulTestField (b := fun x : E ↦ x - a)
        (contDiff_id.sub contDiff_const).contDiffOn φ)).sub
      (hφint.const_mul (k : ℝ)) using 1
    funext p
    simp [hpoint p]
  simp_rw [firstVariation_apply, hpoint]
  rw [integral_add (hφint.const_mul (k : ℝ)) hderiv, integral_const_mul,
    integral_weight φ.continuous.aestronglyMeasurable]

/-- For a stationary varifold finite on compact sets, the weight term and the projected radial
derivative cancel. -/
theorem IsStationary.mul_integral_weight_add_integral_radial_fderiv_eq_zero (hV : IsStationary V)
    (a : E) (φ : 𝓓^{1}(W, ℝ)) :
    (k : ℝ) * ∫ x, φ x ∂weight V +
      ∫ p : W × grassmannian ℝ E k,
        fderiv ℝ φ p.1 (p.2.val ((p.1 : E) - a)) ∂V = 0 := by
  rw [← firstVariation_smulTestField_sub, isStationary_iff.mp hV]

end Euclidean
