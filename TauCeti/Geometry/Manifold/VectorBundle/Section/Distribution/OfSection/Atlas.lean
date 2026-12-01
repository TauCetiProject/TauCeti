/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep

/-!
# The distributional section of a section supported in one chart

Let `A` be a finite bundle atlas of a smooth vector bundle `V → M` over a manifold without boundary
modelled on a finite-dimensional real inner product space `E`, and let `s` be a locally integrable
section of `V` vanishing off the domain of chart `i`. Its distributional section
`TauCeti.BundleDistribution.ofSection` pairs a test `φ` of the dual-density bundle `V →L |Λ|` as a
single integral over the chart image: the integral of the reading of `φ` in the preferred frame of
the dual-density bundle at the centre of chart `i`, applied to the reading `A.coord i s` of `s`,
for the Haar measure of the fixed basis of `E`
(`TauCeti.FiniteBundleAtlas.ofSection_apply_of_forall_notMem_eq_zero`).

This is how distributional sections assembled chart by chart, for instance from the localizations
of a distribution over a partition of unity, are compared with the distributions they come from.
-/

public section

noncomputable section

open Bundle Set MeasureTheory Module
open scoped Manifold ContDiff

universe u

namespace TauCeti.FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {A : FiniteBundleAtlas E M F V}

/-- **The distributional section of a section supported in one chart.** For a locally integrable
section `s` vanishing off the domain of chart `i`, the distributional section pairs a test `φ` of
the dual-density bundle as the integral over the image of chart `i`, for the Haar measure of the
fixed basis of `E`, of the reading of `φ` in the preferred frame at the centre of chart `i` applied
to the reading of `s` in chart `i`. -/
theorem ofSection_apply_of_forall_notMem_eq_zero {i : Fin A.n} {s : ∀ x, V x}
    (hs : LocallyIntegrableSection 𝓘(ℝ, E) F s) (h0 : ∀ x ∉ A.dom i, s x = 0)
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F s φ = ∫ y in A.image i,
      (trivializationAt (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
        ⟨(A.chart i).symm y, φ ((A.chart i).symm y)⟩).2 (A.coord i s y)
        ∂(finBasis ℝ E).addHaar := by
  let d : RoughDensity 𝓘(ℝ, E) M (finrank ℝ E) := fun x ↦ φ x (s x)
  have hdom : {x | d x ≠ 0} ⊆ A.dom i := fun x hx ↦ by
    by_contra h
    exact hx (by simp [d, h0 x h])
  have hsrc : {x | d x ≠ 0} ⊆ (extChartAt 𝓘(ℝ, E) (A.center i)).source := by
    simpa only [extChartAt_source] using hdom.trans (A.dom_subset_chart_source i)
  rw [BundleDistribution.ofSection_apply hs, integralDensity_eq_integral_inChartAt
    (hs.integrableDensity φ) (finBasis ℝ E) (A.center i) hsrc]
  -- The density read in the chart vanishes off the chart image.
  have hzero : ∀ y ∉ (A.image i : Set E), d.inChartAt (finBasis ℝ E) (A.center i) y = 0 := by
    intro y hy
    by_cases ht : y ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).target
    · have hd : d ((extChartAt 𝓘(ℝ, E) (A.center i)).symm y) = 0 := by
        by_contra h
        exact hy ((A.image_extChartAt_center (𝕜 := ℝ) i) ▸
          ⟨_, hdom h, (extChartAt 𝓘(ℝ, E) (A.center i)).right_inv ht⟩)
      rw [d.inChartAt_of_mem_target _ _ ht, hd, Density.zero_apply]
    · exact d.inChartAt_of_notMem_target _ _ ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine setIntegral_congr_fun (A.image i).isOpen.measurableSet fun y hyi ↦ ?_
  have ht : y ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).target := by
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hyi
    exact (extChartAt 𝓘(ℝ, E) (A.center i)).map_source
      (by simpa only [extChartAt_source] using A.dom_subset_chart_source i hx)
  have hb : (A.chart i).symm y ∈ (A.triv i).baseSet :=
    A.dom_subset_baseSet i (A.symm_mem_dom hyi)
  dsimp only [d]
  rw [RoughDensity.inChartAt_pairing φ s (A.center i) ht (by simpa using hb), A.coord_def]
  simp

end TauCeti.FiniteBundleAtlas
