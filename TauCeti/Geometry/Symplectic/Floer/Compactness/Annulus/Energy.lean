/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Floer energy on closed annuli

The perturbed and pseudoholomorphic neck estimates both read the energy density in the complex
coordinate on the domain. Continuity of the chart fields and a `C¹` map give integrability on
compact annuli. Separately, the Floer equation and tameness along the map give nonnegativity,
hence monotonicity of the integral whenever the density is integrable on the larger annulus.
-/

public section

open Complex MeasureTheory Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {Ω : Set (ℝ × ℝ)} {w₀ : ℂ} {r₁ r₂ : ℝ}

/-- The Floer energy density of a `C¹` map with continuous chart fields is integrable on every
closed annulus in its domain. -/
theorem integrableOn_floerEnergyDensity_annulus {V : Set (ℝ × ℝ)}
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hΩ : IsOpen Ω) (hΩV : Ω ⊆ V) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u Ω)
    (hAΩ : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ Ω) :
    IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
      {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} := by
  have hρ := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ hu
    (fun α ↦ (hXs α).mono (prod_mono hΩV subset_rfl))
    (fun α ↦ (hXt α).mono (prod_mono hΩV subset_rfl))
  exact (hρ.comp equivRealProdCLM.continuous.continuousOn hAΩ).integrableOn_compact
    (isCompact_setOf_le_norm_sub_le w₀ r₁ r₂)

variable {J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z))}

/-- The energy density of a Floer solution for structures tamed along the map is nonnegative
almost everywhere on each closed annulus in its domain. -/
theorem IsNondegenerate.ae_nonneg_floerEnergyDensity_annulus (hω : ω.IsNondegenerate)
    (hfl : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hJ : ∀ z ∈ Ω, (hω.symplecticFormAt (u z)).Tames (J z))
    (hAΩ : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ Ω) :
    0 ≤ᵐ[volume.restrict {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}]
      fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) :=
  ae_restrict_of_forall_mem (isCompact_setOf_le_norm_sub_le _ _ _).isClosed.measurableSet
    fun w hw ↦ floerEnergyDensity_nonneg hω (hJ _ (hAΩ w hw)) (hfl _ (hAΩ w hw))

/-- For a Floer solution with tamed structures, a closed annulus carries at most the energy of
any enclosing closed annulus in the domain on which the density is integrable. -/
theorem IsNondegenerate.setIntegral_annulus_le_setIntegral_annulus (hω : ω.IsNondegenerate)
    (hfl : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hJ : ∀ z ∈ Ω, (hω.symplecticFormAt (u z)).Tames (J z))
    (hAΩ : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ Ω)
    (hint : IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
      {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}) {w₁ : ℂ} {s₁ s₂ : ℝ}
    (hsub : {w : ℂ | s₁ ≤ ‖w - w₁‖ ∧ ‖w - w₁‖ ≤ s₂} ⊆
      {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}) :
    ∫ w in {w : ℂ | s₁ ≤ ‖w - w₁‖ ∧ ‖w - w₁‖ ≤ s₂},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
      ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) :=
  setIntegral_mono_set hint (hω.ae_nonneg_floerEnergyDensity_annulus hfl hJ hAΩ)
    (Filter.Eventually.of_forall hsub)

end TauCeti.SmoothTwoForm
