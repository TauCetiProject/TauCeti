/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.ApproximateIdentity
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.RepresentationTheory.Continuous.Integrated.LocallyConvex

/-!
# Test functions acting on a locally convex representation of a Lie group

Let `G` be a real Lie group which acts jointly continuously on a complete Hausdorff locally convex
complex vector space `V`. The test functions on `G` act on `V` through
`ContRepresentation.locallyConvexIntegratedOperatorCc`. This file shows that convolution of test
functions acts by composition, and that `π(u_U) v` tends to `v` for the smooth approximate
identities `u_U`. For Banach spaces these are
`ContRepresentation.lieIntegratedOperator_convolution` and
`ContRepresentation.tendsto_lieIntegratedOperator_smoothApproximateIdentity`.

## Main results

* `ContRepresentation.locallyConvexIntegratedOperatorCc_convolution`: `π(a ⋆ b) = π(a) ∘ π(b)` for
  a left-invariant measure.
* `ContRepresentation.tendsto_locallyConvexIntegratedOperatorCc_smoothApproximateIdentity`:
  `π(u_U) v` tends to `v` as `U` shrinks to the identity, if the measure is positive on nonempty
  open sets.

## References

* G. Warner, *Harmonic Analysis on Semi-Simple Lie Groups I*, §4.1.1 and §4.4.1.
-/

public section

open Filter MeasureTheory TauCeti Topology
open scoped ComplexOrder ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V] [CompleteSpace V] [T2Space V]
  (π : ContRepresentation ℂ G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2) (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- **Convolution of test functions acts by composition**: `π(a ⋆ b) = π(a) ∘ π(b)` for a
left-invariant measure. -/
theorem locallyConvexIntegratedOperatorCc_convolution [MeasurableMul G] [μ.IsMulLeftInvariant]
    (a b : LieTestFunction I G) :
    locallyConvexIntegratedOperatorCc π hπ μ (LieTestFunction.toCompactlySupportedContinuousMap I G
        (LieTestFunction.convolution μ a b)) =
      locallyConvexIntegratedOperatorCc π hπ μ
          (LieTestFunction.toCompactlySupportedContinuousMap I G a) ∘L
        locallyConvexIntegratedOperatorCc π hπ μ
          (LieTestFunction.toCompactlySupportedContinuousMap I G b) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact locallyConvexIntegratedOperatorCc_eq_comp_of_mconvolution π hπ μ fun g ↦ by
    simp [mconvolution_def]

variable (I) in
/-- **Smooth approximate identities act as an approximate identity**: `π(u_U) v` tends to `v` as `U`
shrinks to the identity, for every vector `v` of a complete Hausdorff locally convex representation,
if the measure is positive on nonempty open sets. -/
theorem tendsto_locallyConvexIntegratedOperatorCc_smoothApproximateIdentity [FiniteDimensional ℝ E]
    [μ.IsOpenPosMeasure] (v : V) :
    Tendsto (fun U ↦ locallyConvexIntegratedOperatorCc π hπ μ
      (LieTestFunction.toCompactlySupportedContinuousMap I G
        (LieTestFunction.smoothApproximateIdentity I μ U)) v) atBot (𝓝 v) := by
  refine tendsto_locallyConvexIntegratedOperatorCc π hπ μ (by simp) (fun φ hφ hφ₁ ↦ ?_) v
  have h := (Complex.continuous_re.tendsto _).comp <|
    LieTestFunction.tendsto_integral_smoothApproximateIdentity_smul I μ
      (Complex.continuous_ofReal.comp hφ)
  simp only [Function.comp_apply, hφ₁, Complex.ofReal_zero, Complex.zero_re] at h
  refine h.congr fun U ↦ ?_
  have hn (x : G) : LieTestFunction.smoothApproximateIdentity I μ U x =
      ‖LieTestFunction.smoothApproximateIdentity I μ U x‖ :=
    (Complex.norm_of_nonneg' (LieTestFunction.smoothApproximateIdentity_nonneg I μ U x)).symm
  have hi : ∫ x, LieTestFunction.smoothApproximateIdentity I μ U x • (φ x : ℂ) ∂μ =
      ((∫ x, ‖LieTestFunction.smoothApproximateIdentity I μ U x‖ * φ x ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1 with x
    rw [hn x]
    simp
  simpa using congr(Complex.re $hi)

end ContRepresentation
