/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Family
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Family

/-!
# Smooth families of sections are continuous in the Sobolev spaces

Let `M` be a manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M`, with the
Sobolev spaces `H^s(M; E)` of chart and frame data (`TauCeti.sectionChartSobolevSpace`). This file
shows that a family `u p` of smooth sections of `E`, jointly smooth in a parameter `p` of a manifold
and the point of `M`, depends continuously on `p` in `H^s(M; E)`, for every real `s`
(`TauCeti.continuous_toSectionChartSobolevSpace_of_contMDiff`). For instance `u g` can be a fixed
smooth section moved by an element `g` of a Lie group acting smoothly on `E`.

The chart readings of `u p` are the readings in the charts of its cut-off frame coefficients. These
are jointly smooth families of functions, so their readings are continuous in the Schwartz space,
which maps continuously to `H^s(ℝⁿ)`.
-/

public section

open Bundle
open scoped ContDiff Manifold Distributions BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J ∞ P]

/-- The chart readings in `H^s` of smooth sections `u p` of `E`, depending on a parameter `p` of a
manifold, jointly smooth in `p` and the point of `M`, depend continuously on `p`. -/
theorem continuous_sectionChartReading_of_contMDiff
    {u : P → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : P × M ↦ TotalSpace.mk' V z.2 (u z.1 z.2)) (s : ℝ) :
    Continuous fun p ↦ sectionChartReading he ψ t ρ hρ b s (u p) := by
  refine (PiLp.continuous_toLp 2 _).comp (f := fun p ik ↦ sectionChartReading he ψ t ρ hρ b s (u p)
    ik) (continuous_pi fun ik ↦ ?_)
  simp only [sectionChartReading_apply]
  exact (SchwartzMap.toBesselPotentialSpaceCLM s 2).continuous.comp
    (OpenPartialHomeomorph.continuous_cutoffPushforwardSchwartz_of_contMDiff (he ik.1) (ψ ik.1)
      ((t ik.1).contMDiff_cutoffFrameCoeff_apply hu (ρ ik.1) (hρ ik.1) _))

/-- **Smooth families of sections are continuous in `H^s(M; E)`.** Let `u p` be smooth sections of
`E`, depending on a parameter `p` of a manifold, jointly smooth in `p` and the point of `M`. For
every real `s`, the elements `u p` of `H^s(M; E)` depend continuously on `p`. -/
theorem continuous_toSectionChartSobolevSpace_of_contMDiff [Fintype ι] [Fintype κ]
    {u : P → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : P × M ↦ TotalSpace.mk' V z.2 (u z.1 z.2)) (s : ℝ) :
    Continuous fun p ↦ toSectionChartSobolevSpace he ψ t ρ hρ b s (u p) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  simpa only [Function.comp_def, LinearMap.coe_toRangeClosure] using
    continuous_sectionChartReading_of_contMDiff hu s

end TauCeti
