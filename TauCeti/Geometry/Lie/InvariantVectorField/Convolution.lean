/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
import TauCeti.Geometry.Lie.InvariantVectorField.ParametricIntegral

/-!
# Convolution with an integrable function on a Lie group

Let `G` be a real Lie group with a measure `μ`, let `a` be an integrable function on `G` and let `b`
be a smooth function all of whose iterated right derivatives `R_v b` are bounded, where
`R_X b (g) = d/dt|₀ b (g exp(tX))`. For a continuous bilinear map `L` the convolution
`x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ` is smooth and its right derivatives are the convolutions of `a`
with `R_v b`. No function needs to have compact support and `a` need not be continuous.

The derivatives of the integrand are dominated by multiples of `‖a‖`, so this is differentiation
under the integral sign (`TauCeti.contMDiff_integral_of_dominated_mulInvariantVectorField`).

## Main results

* `ContinuousLinearMap.contMDiff_integral_inv_mul_of_integrable`: the convolution is smooth.
* `ContinuousLinearMap.frameDerivWord_integral_inv_mul_of_integrable`: its right derivatives.
-/

public section

open Function MeasureTheory
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {μ : Measure G} (L : E₁ →L[ℝ] E₂ →L[ℝ] F) {a : G → E₁} {b : G → E₂}
  (ha : Integrable a μ) (hb : ContMDiff I 𝓘(ℝ, E₂) ∞ b)
  (hB : ∀ v : List (GroupLieAlgebra I G), ∃ B : ℝ, ∀ x,
    ‖frameDerivWord I mulInvariantVectorField v b x‖ ≤ B)
include ha hb hB

omit [FiniteDimensional ℝ E] [I.Boundaryless] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] ha hB in
/-- The right derivatives of the integrand of a convolution. -/
private theorem frameDerivWord_apply_inv_mul (v : List (GroupLieAlgebra I G)) (y : G) :
    frameDerivWord I mulInvariantVectorField v (fun x ↦ L (a y) (b (y⁻¹ * x))) =
      fun x ↦ L (a y) (frameDerivWord I mulInvariantVectorField v b (y⁻¹ * x)) := by
  have h := invariantDeriv_comp_mul_left hb [] v y⁻¹
  simp only [invariantDeriv_def, List.map_nil, frameDerivWord_nil] at h
  exact (frameDerivWord_clm_comp contMDiff_mulInvariantVectorField_infty v (L (a y))
    (hb.comp (contMDiff_mul_left (a := y⁻¹)))).trans (congrArg (L (a y) ∘ ·) h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] hB in
/-- The integrand of a convolution is measurable. -/
private theorem aestronglyMeasurable_apply_inv_mul (x : G) :
    AEStronglyMeasurable (fun y ↦ L (a y) (b (y⁻¹ * x))) μ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact L.aestronglyMeasurable_comp₂ ha.aestronglyMeasurable
    (hb.continuous.comp (by fun_prop : Continuous fun y : G ↦ y⁻¹ * x)).aestronglyMeasurable

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BorelSpace G] [SecondCountableTopology G] in
/-- The right derivatives of the integrand of a convolution are dominated by multiples of `‖a‖`. -/
private theorem exists_integrable_norm_frameDerivWord_le (v : List (GroupLieAlgebra I G)) (x₀ : G) :
    ∃ B : G → ℝ, Integrable B μ ∧ ∃ u ∈ 𝓝 x₀, ∀ᵐ y ∂μ, ∀ x ∈ u,
      ‖frameDerivWord I mulInvariantVectorField v (fun x ↦ L (a y) (b (y⁻¹ * x))) x‖ ≤ B y := by
  obtain ⟨B, hB⟩ := hB v
  simp only [frameDerivWord_apply_inv_mul L hb]
  exact ⟨fun y ↦ ‖L‖ * ‖a y‖ * B, (ha.norm.const_mul _).mul_const _, _, Filter.univ_mem,
    .of_forall fun y x _ ↦
      (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hB _) (by positivity))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] ha hB in
/-- The integrand of a convolution is smooth. -/
private theorem contMDiff_apply_inv_mul (y : G) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ L (a y) (b (y⁻¹ * x)) :=
  (L (a y)).contMDiff.comp (hb.comp (contMDiff_mul_left (a := y⁻¹)))

/-- **Smoothness of a convolution without compact support.** If `a` is integrable and all iterated
right derivatives of the smooth function `b` are bounded, then the convolution
`x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ` is smooth, for every continuous bilinear map `L`. Only `b` is
differentiated. -/
theorem _root_.ContinuousLinearMap.contMDiff_integral_inv_mul_of_integrable :
    ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ :=
  contMDiff_integral_of_dominated_mulInvariantVectorField
    (.of_forall (contMDiff_apply_inv_mul L hb)) (aestronglyMeasurable_apply_inv_mul L ha hb)
    (exists_integrable_norm_frameDerivWord_le L ha hb hB)

/-- **Right derivatives of a convolution without compact support** fall on the second factor:
`R_v (a * b) = a * R_v b`, if `a` is integrable and all iterated right derivatives of the smooth
function `b` are bounded. -/
theorem _root_.ContinuousLinearMap.frameDerivWord_integral_inv_mul_of_integrable
    (v : List (GroupLieAlgebra I G)) :
    frameDerivWord I mulInvariantVectorField v (fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ) =
      fun x ↦ ∫ y, L (a y) (frameDerivWord I mulInvariantVectorField v b (y⁻¹ * x)) ∂μ := by
  rw [frameDerivWord_mulInvariantVectorField_integral_of_dominated
    (f := fun y x ↦ L (a y) (b (y⁻¹ * x)))
    (.of_forall (contMDiff_apply_inv_mul L hb)) (aestronglyMeasurable_apply_inv_mul L ha hb)
    (exists_integrable_norm_frameDerivWord_le L ha hb hB)]
  simp only [frameDerivWord_apply_inv_mul L hb]

end TauCeti
