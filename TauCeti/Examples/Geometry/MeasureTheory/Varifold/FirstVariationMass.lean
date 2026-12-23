/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Mass

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic

/-!
# Examples of total first variations on a manifold

* The Riemannian volume of a manifold without boundary, as a varifold of full dimension, is
  stationary: this is the divergence theorem. Hence its total first variation vanishes.
* A point mass on the line, as a varifold of full dimension, does not have locally bounded first
  variation: its first variation is `X ↦ X'(p)`, and the fields `sin (n (x - p))`, cut off near `p`,
  are bounded by one with derivative `n` at `p`. So locally bounded first variation can fail.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Examples.BundleFirstVariationMass

open grassmannBundle

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [T2Space M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- A varifold of full dimension whose weight is the Riemannian volume is stationary. -/
theorem isStationary_of_weight_eq_riemannianVolume
    {V : Measure (grassmannBundle E (TangentSpace I : M → Type _) (Module.finrank ℝ E))}
    (hV : weight V = riemannianVolume I M) : IsStationary I V :=
  (isStationary_iff I V).2 fun X hX hXc ↦ by
    rw [firstVariation_finrank, hV, Manifold.integral_divergence_eq_zero hX hXc]

/-- The total first variation of the Riemannian volume vanishes. -/
theorem firstVariationMass_eq_zero_of_weight_eq_riemannianVolume
    {V : Measure (grassmannBundle E (TangentSpace I : M → Type _) (Module.finrank ℝ E))}
    (hV : weight V = riemannianVolume I M) (U : Set M) : firstVariationMass I V U = 0 :=
  (isStationary_of_weight_eq_riemannianVolume hV).firstVariationMass_eq_zero U

end Volume

section PointMass

/-- For every `a` there is a `C¹` function on the line, supported in `[p - 1, p + 1]` and bounded by
one, with derivative `a` at `p`. -/
theorem exists_contDiff_deriv_eq (p a : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ tsupport f ⊆ Metric.closedBall p 1 ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      deriv f p = a := by
  let χ : ContDiffBump p := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨fun x ↦ χ x * Real.sin (a * (x - p)), χ.contDiff.mul (by fun_prop), ?_, fun x ↦ ?_, ?_⟩
  · exact (tsupport_mul_subset_left (f := χ)).trans χ.tsupport_eq.subset
  · rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_mul χ.le_one (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  · have hs : HasDerivAt (fun x ↦ Real.sin (a * (x - p))) a p := by
      simpa using (((hasDerivAt_id p).sub_const p).const_mul a).sin
    refine (hs.congr_of_eventuallyEq ?_).deriv
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [hx]

/-- The first variation of a point mass on the line is the derivative of the field at the point.
Tangent vectors to the line are read as real numbers through `TangentSpace 𝓘(ℝ, ℝ) x = ℝ`. -/
theorem firstVariation_dirac_real
    (p : grassmannBundle ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (Module.finrank ℝ ℝ))
    {X : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x} (hX : ContDiff ℝ 1 (F := ℝ) X) :
    firstVariation 𝓘(ℝ, ℝ) (Measure.dirac p) X = deriv (F := ℝ) X (proj p) := by
  rw [firstVariation_def, integral_dirac' _ _ (continuous_tangentialDivergence 𝓘(ℝ, ℝ)
    (contMDiff_vectorSpace_iff_contDiff.2 hX)).stronglyMeasurable, tangentialDivergence_finrank]
  refine (Manifold.divergence_eq_trace_fderiv_model_space
    (hX.differentiable one_ne_zero (proj p))).trans ?_
  simpa [LinearMap.trace_eq_sum_inner _ (OrthonormalBasis.singleton Unit ℝ)] using
    fderiv_apply_one_eq_deriv (𝕜 := ℝ) (F := ℝ) (f := X) (x := proj p)

/-- A point mass on the line, as a varifold of full dimension, does not have locally bounded first
variation. -/
theorem not_hasLocallyBoundedFirstVariation_dirac_real
    (p : grassmannBundle ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (Module.finrank ℝ ℝ)) :
    ¬HasLocallyBoundedFirstVariation 𝓘(ℝ, ℝ) (Measure.dirac p) := by
  rw [hasLocallyBoundedFirstVariation_def]
  intro h
  obtain ⟨C, hC⟩ := h (Metric.closedBall (proj p) 1) (isCompact_closedBall _ _)
  obtain ⟨f, hf, hfK, hf1, hfd⟩ := exists_contDiff_deriv_eq (proj p) (|C| + 1)
  let X : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := f
  have := hC X (contMDiff_vectorSpace_iff_contDiff.2 hf) hfK fun x ↦
    (norm_tangentSpace_vectorSpace (v := X x)).trans_le (hf1 x)
  rw [firstVariation_dirac_real p (X := X) hf, hfd, abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]

end PointMass

end TauCeti.Examples.BundleFirstVariationMass
