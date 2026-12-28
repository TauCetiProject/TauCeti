/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology

/-!
# Continuity of the pullback of scalar distributions in the normal topology

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let `Γ` be a cone of nonzero covectors of `Y`, closed in the complement
of the zero section, which does not meet the normal set of `f`: no `η ∈ Γ` at a point `f x` has
`η ∘ D f(x) = 0`. Every scalar distribution `T` with wave front set in `Γ` then has a pullback
`f^* T` (`TauCeti.BundleDistribution.pullback`), whose wave front set lies in the fixed cone

`f^* Γ = {(x, η ∘ D f(x)) | (f x, η) ∈ Γ}` (`ContMDiffMap.covectorPullback`, from
`TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Pullback`).

This file proves that the pullback is continuous for the normal topologies of Hörmander's spaces
on the manifolds, for distributions with values in a field `𝕜` between `ℝ` and `ℂ`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`):

`f^* : 𝓓'_Γ(Y) →L[𝕜] 𝓓'_{f^* Γ}(X)`.

This is the manifold version of the continuity of the pullback in the normal topology (Brouder,
Dang and Hélein, Proposition 5.1; `TauCeti.WaveFrontSpace.pullbackCLM` on open subsets of Euclidean
spaces), and the continuous form of Hörmander's Theorem 8.2.4 on a manifold.

## The argument

Continuity into `𝓓'_{f^* Γ}(X)` is checked near each point `z` of each preferred chart target
`c_α(dom c_α)`
(`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM`).
Let `x = c_α⁻¹ z` and `β = f x`. On a neighbourhood `B` of `z`, the reading of `f^* T` at `α` is
the Euclidean pullback `g^* T_β` of the reading of `T` at `β` along the coordinate expression
`g = c_β ∘ f ∘ c_α⁻¹`, up to the constant ratio of the Haar measures in which the preferred
frames of the density lines read densities
(`TauCeti.BundleDistribution.exists_restrictCLM_chartReading_pullback`). Indeed, near `z` the
reading at `α` is the pullback along the chart transition `σ = c_x ∘ c_α⁻¹` of the reading at
`x`, which near `c_x x` is the pullback `κ_x^* T_β` along `κ_x = c_β ∘ f ∘ c_x⁻¹`, and
`σ^* κ_x^* = (κ_x ∘ σ)^* = g^*` on `B`. The map `T ↦ g^* T_β` is the composite of the reading at
`β`, continuous by definition of the normal topology, and the Euclidean pullback along `g`,
continuous from `𝓓'_{Γ_β}` (`TauCeti.WaveFrontSpace.pullbackCLM`). The Euclidean pullback needs
the reading `Γ_β` of `Γ` to be a closed cone of nonzero vectors
(`TauCeti.BundleDistribution.isOpen_diff_chartCone`) avoiding the normal set of `g`, which is the
hypothesis on `f` read in charts, and it lands in the reading of `f^* Γ` by the chain rule
(`TauCeti.BundleDistribution.covectorPullback_chartCone_subset_chartCone_covectorPullback`).

## Main declarations

* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`: the pullback
  `𝓓'_Γ(Y) →L[𝕜] 𝓓'_{f^* Γ}(X)`, with
  `TauCeti.BundleDistribution.ScalarWaveFrontSpace.toFunctional_pullbackCLM`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 (the pullback, its wave front set and its sequential continuity
  on `𝓓'_Γ`) and §8.2 after it (the pullback on a manifold).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Proposition 5.1 (continuity of the pullback in the normal topology).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

namespace TauCeti.BundleDistribution.ScalarWaveFrontSpace

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  {f : C^∞⟮I, X; J, Y⟯} {Γ : Set (CotangentBundle J Y)}
  (hΓ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
  (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

include hN in
/-- The pullback of the elements of `𝓓'_Γ(Y)`, as a linear map into `𝓓'_{f^* Γ}(X)`. -/
private def pullbackₗ :
    ScalarWaveFrontSpace 𝕜 Γ →ₗ[𝕜] ScalarWaveFrontSpace 𝕜 (f.covectorPullback Γ) where
  toFun u := BundleTest.ChartWaveFrontSpace.mk
    (BundleDistribution.pullback u.toFunctional f fun p hp ↦
      hN p (u.waveFrontSet_toFunctional_subset hp))
    ((waveFrontSet_pullback_subset _).trans
      (ContMDiffMap.covectorPullback_mono u.waveFrontSet_toFunctional_subset))
  map_add' u v := BundleTest.ChartWaveFrontSpace.ext (by
    simp only [BundleTest.ChartWaveFrontSpace.toFunctional_add]
    exact pullback_add _ _)
  map_smul' a u := BundleTest.ChartWaveFrontSpace.ext (by
    simp only [BundleTest.ChartWaveFrontSpace.toFunctional_smul, RingHom.id_apply]
    exact pullback_smul a _)

include hΓ hcone hΓ0 hN in
/-- **Continuity of the pullback in the normal topology.** Let `Γ` be a cone of nonzero covectors
of `Y`, closed in the complement of the zero section, which does not meet the normal set of `f`.
Then the pullback `f^* T` (`TauCeti.BundleDistribution.pullback`) is a continuous `𝕜`-linear map
from `𝓓'_Γ(Y)` to `𝓓'_{f^* Γ}(X)`, for the normal topologies. -/
def pullbackCLM : ScalarWaveFrontSpace 𝕜 Γ →L[𝕜] ScalarWaveFrontSpace 𝕜 (f.covectorPullback Γ) :=
  ⟨pullbackₗ hN, BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM
    fun α z hz ↦ by
    obtain ⟨B, hzB, hB, hformula⟩ := exists_restrictCLM_chartReading_pullback (f := f) (𝕜 := 𝕜) α hz
    -- The Euclidean pullback along `g = c_β ∘ f ∘ c_α⁻¹` on `B`, for `β = f (c_α⁻¹ z)`.
    let P := TauCeti.WaveFrontSpace.pullbackCLM (Ω := B)
      (scalarDensityChart J (f ((scalarDensityChart I α).symm z)) ∘ f ∘
        (scalarDensityChart I α).symm)
      ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ α)
        (contMDiffOn_baseSetChart _ _)).mono hB)
      (f.mapsTo_chartPreimage.mono_left hB) (isOpen_diff_chartCone hΓ _)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone hp ht) (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ0 hp)
      fun w hw ↦ adjoint_fderiv_apply_ne_zero_of_mem_chartCone hN α _ w (hB hw)
    refine ⟨B, hzB, fun w hw ↦ (f.mem_chartPreimage.1 (hB hw)).1, ?_⟩
    -- The reading of `f^* u` near `z` is the scaled Euclidean pullback of the reading at `β`.
    refine ((TauCeti.WaveFrontSpace.smulLeftCLM (g := fun _ ↦
        (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
          Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) contDiff_const
          inter_subset_left ∘L
        TauCeti.WaveFrontSpace.inclusionCLM
          (covectorPullback_chartCone_subset_chartCone_covectorPullback α _ hB) ∘L
          P).restrictScalars ℝ ∘L
      BundleTest.ChartWaveFrontSpace.readingCLM _).continuous.congr fun u ↦
        TauCeti.WaveFrontSpace.ext ?_
    simp [P, pullbackₗ, hformula, Distribution.smulLeftCLM_const]⟩

include hΓ hcone hΓ0 hN in
@[simp]
theorem toFunctional_pullbackCLM (u : ScalarWaveFrontSpace 𝕜 Γ) :
    (pullbackCLM hΓ hcone hΓ0 hN u).toFunctional =
      BundleDistribution.pullback u.toFunctional f fun p hp ↦
        hN p (u.waveFrontSet_toFunctional_subset hp) :=
  (rfl)

end TauCeti.BundleDistribution.ScalarWaveFrontSpace
