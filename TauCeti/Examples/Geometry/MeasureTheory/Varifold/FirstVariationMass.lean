/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Mass

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.BumpFunction.PrescribedDeriv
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

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [T2Space M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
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

/-- The first variation of a point mass on the line is the derivative of the field at the point.
Tangent vectors to the line are read as real numbers through `TangentSpace 𝓘(ℝ, ℝ) x = ℝ`. -/
theorem firstVariation_dirac_real
    (p : grassmannBundle ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (Module.finrank ℝ ℝ))
    {X : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x} (hX : DifferentiableAt ℝ (F := ℝ) X (proj p)) :
    firstVariation 𝓘(ℝ, ℝ) (Measure.dirac p) X = deriv (F := ℝ) X (proj p) := by
  rw [firstVariation_finrank, weight_dirac, integral_dirac]
  refine (Manifold.divergence_eq_trace_fderiv_model_space hX).trans ?_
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
  obtain ⟨f, hf, hfK, hf1, hfd⟩ := exists_contDiff_tsupport_subset_hasFDerivAt (proj p) one_pos
    (ContinuousLinearMap.toSpanSingleton ℝ (|C| + 1))
  let X : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := f
  have := hC X (contMDiff_vectorSpace_iff_contDiff.2 (hf.of_le (mod_cast le_top))) hfK fun x ↦
    (norm_tangentSpace_vectorSpace (v := X x)).trans_le (hf1 x)
  rw [firstVariation_dirac_real p (X := X) hfd.differentiableAt, hfd.hasDerivAt.deriv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]

end PointMass

end TauCeti.Examples.BundleFirstVariationMass
