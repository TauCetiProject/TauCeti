/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Probability.Martingale.Transform.Basic
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Matrix
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
import TauCeti.Probability.Martingale.Transform.Matrix

/-!
# Interpolation of finite scalar martingale transforms

A fixed scalar transform on a finite discrete sample space with a finite measure and a
filtration acts almost everywhere by the same matrix on every Banach fibre. Bounds at
exponents `p₀`, `p₁` on a compatible couple therefore give the geometric-mean bound on its
Lions–Peetre second mean space at the interpolated exponent. The initial value is
transformed as well. Atom masses are arbitrary, and the coefficients may depend on the
sample point.

The same bound holds on Calderón's complex interpolation space of a couple of complex Banach
spaces, through the complex matrix interpolation theorem
`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le`.

The statements concern one transform at one horizon. Consequently uniform endpoint
bounds give uniform interpolated bounds, with no dependence on the depth or atom masses.
In particular this applies to deterministic phase transforms on finite sign cubes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 292–294.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*,
  Publ. Math. IHÉS 19 (1964), Chapter I.
* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Filtration

variable {K 𝕜 X₀ X₁ V : Type*} [Finite K]
  {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀]
  [IsScalarTower ℝ 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : TauCeti.CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (θ ∈ Set.Ioo 0 1)]

variable [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)]
  [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]

/-- Endpoint bounds for the same finite conditional-expectation transform interpolate on
the second mean space with the geometric mean of the constants. The sample space is
finite and discrete, and the measure is finite. Endpoint exponents may
be infinite and endpoint bounds may be zero. No predictability or modulus restriction
on the coefficients is needed for this interpolation statement. -/
theorem eLpNorm_scalarTransform_condExp_meanSpace_le (F : Filtration ℕ mK)
    (μ : Measure K) [IsFiniteMeasure μ]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (v : ℕ → K → 𝕜) (n : ℕ) {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ g : K → X₀,
      eLpNorm (TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n) p₀ μ ≤
        C₀ * eLpNorm g p₀ μ)
    (h₁ : ∀ g : K → X₁,
      eLpNorm (TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n) p₁ μ ≤
        C₁ * eLpNorm g p₁ μ)
    (g : K → C.MeanSpace θ p₀ p₁) :
    eLpNorm (TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n) p μ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm g p μ := by
  classical
  let := Fintype.ofFinite K
  rw [eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
  apply TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le hp (F.scalarTransformCoeff μ v n)
  · intro g
    rw [← eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
    exact h₀ g
  · intro g
    rw [← eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
    exact h₁ g

/-- A bound for all endpoint martingales at a fixed horizon interpolates to every
martingale in the second mean space on a finite discrete sample space with a finite measure.
The coefficient sequence is fixed throughout;
applying this theorem to each deterministic phase sequence retains uniform constants. -/
theorem eLpNorm_scalarTransform_meanSpace_le (F : Filtration ℕ mK)
    (μ : Measure K) [IsFiniteMeasure μ]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (v : ℕ → K → 𝕜) (n : ℕ) {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ f : ℕ → K → X₀, Martingale f F μ →
      eLpNorm (TauCeti.scalarTransform v f n) p₀ μ ≤ C₀ * eLpNorm (f n) p₀ μ)
    (h₁ : ∀ f : ℕ → K → X₁, Martingale f F μ →
      eLpNorm (TauCeti.scalarTransform v f n) p₁ μ ≤ C₁ * eLpNorm (f n) p₁ μ)
    {f : ℕ → K → C.MeanSpace θ p₀ p₁} (hf : Martingale f F μ) :
    eLpNorm (TauCeti.scalarTransform v f n) p μ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm (f n) p μ := by
  rw [← eLpNorm_congr_ae (hf.ae_scalarTransform_condExp_eq v le_rfl)]
  apply F.eLpNorm_scalarTransform_condExp_meanSpace_le μ hp v n
  · exact F.eLpNorm_scalarTransform_condExp_le μ Fact.out v n h₀
  · exact F.eLpNorm_scalarTransform_condExp_le μ Fact.out v n h₁

end MeasureTheory.Filtration

namespace MeasureTheory.Filtration

variable {K X₀ X₁ V : Type*} [Finite K]
  {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : TauCeti.CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- Endpoint bounds for the same finite conditional-expectation transform interpolate on
Calderón's complex interpolation space with the geometric mean of the constants. The sample space
is finite and discrete, and the measure is finite. Endpoint exponents may be infinite and endpoint
bounds may be zero. No predictability or modulus restriction on the coefficients is needed for
this interpolation statement. -/
theorem eLpNorm_scalarTransform_condExp_complexMethodSpace_le (F : Filtration ℕ mK)
    (μ : Measure K) [IsFiniteMeasure μ] (hθ : θ ∈ Set.Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (v : ℕ → K → ℂ) (n : ℕ) {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ g : K → X₀,
      eLpNorm (TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n) p₀ μ ≤ C₀ * eLpNorm g p₀ μ)
    (h₁ : ∀ g : K → X₁,
      eLpNorm (TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n) p₁ μ ≤ C₁ * eLpNorm g p₁ μ)
    (g : K → C.ComplexMethodSpace θ) :
    eLpNorm (TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n) p μ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm g p μ := by
  classical
  let := Fintype.ofFinite K
  rw [eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
  apply TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le hθ hp
    (F.scalarTransformCoeff μ v n)
  · intro g
    rw [← eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
    exact h₀ g
  · intro g
    rw [← eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
    exact h₁ g

/-- A bound for all endpoint martingales at a fixed horizon interpolates to every
martingale in Calderón's complex interpolation space on a finite discrete sample space with a
finite measure. The coefficient sequence is fixed throughout; applying this theorem to each
deterministic phase sequence retains uniform constants. -/
theorem eLpNorm_scalarTransform_complexMethodSpace_le (F : Filtration ℕ mK)
    (μ : Measure K) [IsFiniteMeasure μ] (hθ : θ ∈ Set.Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (v : ℕ → K → ℂ) (n : ℕ) {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ f : ℕ → K → X₀, Martingale f F μ →
      eLpNorm (TauCeti.scalarTransform v f n) p₀ μ ≤ C₀ * eLpNorm (f n) p₀ μ)
    (h₁ : ∀ f : ℕ → K → X₁, Martingale f F μ →
      eLpNorm (TauCeti.scalarTransform v f n) p₁ μ ≤ C₁ * eLpNorm (f n) p₁ μ)
    {f : ℕ → K → C.ComplexMethodSpace θ} (hf : Martingale f F μ) :
    eLpNorm (TauCeti.scalarTransform v f n) p μ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm (f n) p μ := by
  rw [← eLpNorm_congr_ae (hf.ae_scalarTransform_condExp_eq v le_rfl)]
  apply F.eLpNorm_scalarTransform_condExp_complexMethodSpace_le μ hθ hp v n
  · exact F.eLpNorm_scalarTransform_condExp_le μ Fact.out v n h₀
  · exact F.eLpNorm_scalarTransform_condExp_le μ Fact.out v n h₁

end MeasureTheory.Filtration
