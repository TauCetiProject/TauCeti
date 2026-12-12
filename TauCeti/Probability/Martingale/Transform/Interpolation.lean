/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
public import TauCeti.Probability.Martingale.Transform.Matrix

/-!
# Interpolation of finite scalar martingale transforms

A fixed scalar transform on a finite filtered measure space acts by the same matrix on
every Banach fibre. Bounds at exponents `p₀`, `p₁` on a compatible couple therefore give
the geometric-mean bound on its Lions–Peetre second mean space at the interpolated
exponent. The initial value is transformed as well. Atom masses are arbitrary, and the
coefficients may depend on the sample point.

The statements concern one transform at one horizon. Consequently uniform endpoint
bounds give uniform interpolated bounds, with no dependence on the depth or atom masses.
In particular this applies to deterministic phase transforms on finite sign cubes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 292–294.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*,
  Publ. Math. IHÉS 19 (1964), Chapter I.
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
  [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]

/-- Endpoint bounds for the same finite conditional-expectation transform interpolate on
the second mean space with the geometric mean of the constants. Endpoint exponents may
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
  let k := fun x y ↦ ∑ j ∈ Finset.range (n + 1),
    v j x * algebraMap ℝ 𝕜 (TauCeti.diffCoeff μ F j x y)
  rw [eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
  apply TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le hp k
  · intro g
    rw [← eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
    exact h₀ g
  · intro g
    rw [← eLpNorm_congr_ae (F.ae_scalarTransform_condExp_eq_sum_smul μ v n g)]
    exact h₁ g

/-- A bound for all endpoint martingales at a fixed horizon interpolates to every
martingale in the second mean space. The coefficient sequence is fixed throughout;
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
  have hterminal : TauCeti.scalarTransform v (fun j ↦ μ[f n | F j]) n =ᵐ[μ]
      TauCeti.scalarTransform v f n := by
    have hlevels : ∀ᵐ x ∂μ, ∀ j ≤ n, μ[f n | F j] x = f j x := by
      simp only [ae_all_iff]
      intro j hj
      exact hf.condExp_ae_eq hj
    filter_upwards [hlevels] with x hx
    simp only [TauCeti.scalarTransform_apply, hx 0 (Nat.zero_le _)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hx (j + 1) (by omega), hx j (by omega)]
  rw [← eLpNorm_congr_ae hterminal]
  apply F.eLpNorm_scalarTransform_condExp_meanSpace_le μ hp v n
  · intro g
    refine (h₀ _ (martingale_condExp g F μ)).trans ?_
    gcongr
    exact eLpNorm_condExp_le_eLpNorm g Fact.out
  · intro g
    refine (h₁ _ (martingale_condExp g F μ)).trans ?_
    gcongr
    exact eLpNorm_condExp_le_eLpNorm g Fact.out

end MeasureTheory.Filtration
