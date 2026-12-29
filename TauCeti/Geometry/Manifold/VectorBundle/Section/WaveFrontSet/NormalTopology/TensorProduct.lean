/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.TensorProduct.Cone

/-!
# Continuity and hypocontinuity of the tensor product of scalar distributions on manifolds

Let `M` and `N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces `E` and `E'`, with `M × N` given the Euclidean product model `I.prodWithLp J`, and let `Γ₁`
and `Γ₂` be cones of nonzero covectors of `M` and `N`, closed in the complements of the zero
sections. For `u ∈ 𝓓'_{Γ₁}(M)` and `v ∈ 𝓓'_{Γ₂}(N)` with values in a field `𝕜` between `ℝ` and `ℂ`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace 𝕜`), the wave front set of the tensor product
`u ⊗ v` (`TauCeti.BundleDistribution.tensorProduct`) lies in the fixed cone `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.tensorCone`,
`TauCeti.BundleDistribution.waveFrontSet_tensorProduct_subset_tensorCone`), again closed in the
complement of the zero section (`TauCeti.BundleDistribution.isOpen_diff_tensorCone`). This file
proves that the tensor product is separately continuous for the normal topologies of Hörmander's
spaces on `M`, `N` and `M × N`: for fixed `v`, and for fixed `u`,

`· ⊗ v : 𝓓'_{Γ₁}(M) →L[𝕜] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`),
`u ⊗ · : 𝓓'_{Γ₂}(N) →L[𝕜] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM`).

The tensor product is moreover **hypocontinuous**: the maps `v ↦ (u ↦ u ⊗ v)`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductRightCLM`) and
`u ↦ (v ↦ u ⊗ v)`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductLeftCLM`) are continuous
into the spaces of continuous linear maps with the topology of uniform convergence on bounded sets.
As one factor tends to `0`, `u ⊗ v` tends to `0` uniformly for the other factor in a bounded set.
The tensor product is not jointly continuous in general, so this is the form of continuity in both
variables that holds.

This is the manifold version of `TauCeti.WaveFrontSpace.tensorProductRightCLM`,
`TauCeti.WaveFrontSpace.tensorProductLeftCLM` and their hypocontinuity
(`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`,
`TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM`) on open subsets of Euclidean spaces.

## The argument

The normal topology of `𝓓'_Γ(M × N)` is the coarsest topology making the readings in the
preferred charts continuous into the Euclidean spaces `𝓓'_{Γ_α}` of the chart targets
(`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_iff`). The reading of `u ⊗ v` in the
preferred chart at `α` is the Euclidean tensor product `u_{α.1} ⊗ v_{α.2}` of the readings of `u`
at `α.1` and of `v` at `α.2`, moved to `WithLp 2 (E × E')` and multiplied by a constant
(`TauCeti.BundleDistribution.chartReading_tensorProduct`). The readings of `Γ₁` and `Γ₂` are closed
cones of nonzero vectors (`TauCeti.BundleDistribution.isOpen_diff_chartCone`), and over the chart
target the Euclidean tensor cone of the readings is the reading of `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.chartCone_tensorCone`). So the reading of `· ⊗ v` at `α` is the
Euclidean map `· ⊗ v_{α.2} : 𝓓'_{(Γ₁)_{α.1}} →L[ℂ] 𝓓'_{(Γ₁)_{α.1} ⊠ (Γ₂)_{α.2}}` composed with the
reading of `u` at `α.1`, which is continuous; similarly for `u ⊗ ·`.

For hypocontinuity, the readings in all the preferred charts together induce the normal topology of
`𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`, so they also induce the topology of bounded convergence of `𝕜`-linear maps
into it (`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_clm_iff_restrictScalars`). The
composition of `· ⊗ v` with the reading at `α` is the Euclidean map `· ⊗ v_{α.2}`, which depends
continuously on `v_{α.2}` for the topology of bounded convergence by the Euclidean hypocontinuity,
followed by restriction of scalars to `ℝ` and precomposition with the reading at `α.1`; both are
continuous for bounded convergence.

The proof follows the one for the pointwise product of distributions on a manifold
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productRightCLM`, with its private
chart helpers `chartProductRightCLM` and `readingCLM_productRightₗ`, in
`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Product`), with the
Euclidean tensor product in place of the Euclidean product.

## Main declarations

* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`,
  `TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM`: the tensor product as a
  continuous linear map in each factor, with `toFunctional_tensorProductRightCLM`,
  `toFunctional_tensorProductLeftCLM` and `tensorProductLeftCLM_apply`.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductRightCLM`,
  `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductLeftCLM`:
  hypocontinuity of the tensor product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product) and §8.2 (the space
  `𝓓'_Γ` and its definition on a manifold through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §4, Theorem 4.6 (the tensor product in the normal topology, and its
  hypocontinuity).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution.ScalarWaveFrontSpace

open BundleTest.ChartWaveFrontSpace (readingCLM toDistribution_readingCLM)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}
  [T2Space M] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E']

/-- The tensor product `(u, v) ↦ u ⊗ v` from `𝓓'_{Γ₁}(M) × 𝓓'_{Γ₂}(N)` into
`𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`, as a bilinear map, before its separate continuity is proved. -/
private def tensorProductₗ :
    ScalarWaveFrontSpace 𝕜 Γ₁ →ₗ[𝕜] ScalarWaveFrontSpace 𝕜 Γ₂ →ₗ[𝕜]
      ScalarWaveFrontSpace 𝕜 (tensorCone Γ₁ Γ₂) :=
  LinearMap.mk₂ 𝕜 (fun u v ↦ BundleTest.ChartWaveFrontSpace.mk
      (tensorProduct u.toFunctional v.toFunctional)
      (waveFrontSet_tensorProduct_subset_tensorCone u.waveFrontSet_toFunctional_subset
        v.waveFrontSet_toFunctional_subset))
    (fun _ _ _ ↦ BundleTest.ChartWaveFrontSpace.ext (by simp))
    (fun _ _ _ ↦ BundleTest.ChartWaveFrontSpace.ext (by simp))
    (fun _ _ _ ↦ BundleTest.ChartWaveFrontSpace.ext (by simp))
    fun _ _ _ ↦ BundleTest.ChartWaveFrontSpace.ext (by simp)

private theorem toFunctional_tensorProductₗ (u : ScalarWaveFrontSpace 𝕜 Γ₁)
    (v : ScalarWaveFrontSpace 𝕜 Γ₂) :
    (tensorProductₗ u v).toFunctional = tensorProduct u.toFunctional v.toFunctional :=
  (rfl)

/-- The reading of `u ⊗ v` in the preferred chart at `α` is the Euclidean tensor product of the
readings of `u` at `α.1` and of `v` at `α.2`, moved to the Euclidean product and scaled by the
constant `TauCeti.BundleDistribution.tensorProductScale`. -/
private theorem toDistribution_readingCLM_tensorProductₗ (u : ScalarWaveFrontSpace 𝕜 Γ₁)
    (v : ScalarWaveFrontSpace 𝕜 Γ₂) (α : M × N) :
    (readingCLM α (tensorProductₗ u v)).toDistribution =
      (tensorProductScale E E' : ℂ) •
        Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
          (mapsTo_scalarDensityChart_prodWithLp_target α)
          ((readingCLM α.1 u).toDistribution.tensorProduct
            (readingCLM α.2 v).toDistribution (Opens.coe_prod _ _).subset) := by
  rw [toDistribution_readingCLM, scalarChartReadings_read, toFunctional_tensorProductₗ,
    chartReading_tensorProduct, toDistribution_readingCLM, toDistribution_readingCLM,
    scalarChartReadings_read, scalarChartReadings_read]
  ext φ
  simp [Complex.real_smul]

variable
  (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : N ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)

/-- The tensor product with the reading of `v` at `α.2` in the preferred chart at `α`: the
Euclidean map `· ⊗ c v_{α.2}`, for the constant `c` of
`TauCeti.BundleDistribution.chartReading_tensorProduct`, followed by the restriction of the
Euclidean tensor cone of the readings of `Γ₁` and `Γ₂` to the reading of `Γ₁ ⊠ Γ₂`. -/
private def chartTensorProductRightCLM (α : M × N) (v : ScalarWaveFrontSpace 𝕜 Γ₂) :
    TauCeti.WaveFrontSpace ⟨(scalarDensityChart I α.1).target,
        (scalarDensityChart I α.1).open_target⟩ (chartCone I Γ₁ α.1) →L[ℂ]
      TauCeti.WaveFrontSpace ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩
        (chartCone (I.prodWithLp J) (tensorCone Γ₁ Γ₂) α) :=
  TauCeti.WaveFrontSpace.restrictCLM (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset ∘L
    TauCeti.WaveFrontSpace.tensorProductRightCLM (Opens.coe_prod _ _)
      (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)
      ((tensorProductScale E E' : ℂ) • readingCLM α.2 v)

omit [T2Space M] in
/-- The tensor product in the preferred chart at `α` depends continuously on `v`, for the
topology of bounded convergence, by hypocontinuity of the Euclidean tensor product
(`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`). -/
private theorem continuous_chartTensorProductRightCLM (α : M × N) :
    Continuous (chartTensorProductRightCLM (𝕜 := 𝕜) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α) :=
  (ContinuousLinearMap.postcomp _ (TauCeti.WaveFrontSpace.restrictCLM
    (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset)).continuous.comp
    ((TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM (Opens.coe_prod _ _)
      (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)).comp
      ((continuous_const_smul _).comp (readingCLM α.2).continuous))

/-- The reading of `u ⊗ v` in the preferred chart at `α` is the tensor product of the reading of
`u` at `α.1` with the reading of `v` at `α.2`
(`TauCeti.BundleDistribution.chartReading_tensorProduct`). -/
private theorem readingCLM_tensorProductₗ_eq_right (α : M × N) (u : ScalarWaveFrontSpace 𝕜 Γ₁)
    (v : ScalarWaveFrontSpace 𝕜 Γ₂) :
    readingCLM α (tensorProductₗ u v) =
      chartTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α v (readingCLM α.1 u) :=
  TauCeti.WaveFrontSpace.ext (by
    rw [toDistribution_readingCLM_tensorProductₗ]
    simp only [chartTensorProductRightCLM, ContinuousLinearMap.comp_apply,
      WaveFrontSpace.toDistribution_restrictCLM, Distribution.restrictCLM_self,
      WaveFrontSpace.toDistribution_tensorProductRightCLM, Distribution.transportCLM_smul,
      Distribution.tensorProduct_smul, map_smul])

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Continuity of the tensor product in the normal topology.** Let `Γ₁` and `Γ₂` be cones of
nonzero covectors of `M` and `N`, closed in the complements of the zero sections. For a fixed
`v ∈ 𝓓'_{Γ₂}(N)`, the tensor product `u ↦ u ⊗ v` (`TauCeti.BundleDistribution.tensorProduct`) is a
continuous linear map from `𝓓'_{Γ₁}(M)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`, where `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.tensorCone`) consists of the nonzero covectors `ζ` at points
`(x, y)` with `ζ ∘ ι₁` either `0` or a covector of `Γ₁` at `x`, and `ζ ∘ ι₂` either `0` or a
covector of `Γ₂` at `y` (Brouder, Dang and Hélein, Theorem 4.6, on manifolds). -/
def tensorProductRightCLM (v : ScalarWaveFrontSpace 𝕜 Γ₂) :
    ScalarWaveFrontSpace 𝕜 Γ₁ →L[𝕜] ScalarWaveFrontSpace 𝕜 (tensorCone Γ₁ Γ₂) :=
  ⟨(tensorProductₗ (Γ₁ := Γ₁) (Γ₂ := Γ₂)).flip v,
    BundleTest.ChartWaveFrontSpace.continuous_iff.2 fun α ↦
    ((chartTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α v).restrictScalars ℝ ∘L
      readingCLM α.1).continuous.congr
      fun u ↦ (readingCLM_tensorProductₗ_eq_right hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u v).symm⟩

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toFunctional_tensorProductRightCLM (v : ScalarWaveFrontSpace 𝕜 Γ₂)
    (u : ScalarWaveFrontSpace 𝕜 Γ₁) :
    (tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u).toFunctional =
      tensorProduct u.toFunctional v.toFunctional :=
  toFunctional_tensorProductₗ u v

/-- The tensor product with the reading of `u` at `α.1` in the preferred chart at `α`: the
Euclidean map `c u_{α.1} ⊗ ·`, for the constant `c` of
`TauCeti.BundleDistribution.chartReading_tensorProduct`, followed by the restriction of the
Euclidean tensor cone of the readings of `Γ₁` and `Γ₂` to the reading of `Γ₁ ⊠ Γ₂`. -/
private def chartTensorProductLeftCLM (α : M × N) (u : ScalarWaveFrontSpace 𝕜 Γ₁) :
    TauCeti.WaveFrontSpace ⟨(scalarDensityChart J α.2).target,
        (scalarDensityChart J α.2).open_target⟩ (chartCone J Γ₂ α.2) →L[ℂ]
      TauCeti.WaveFrontSpace ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩
        (chartCone (I.prodWithLp J) (tensorCone Γ₁ Γ₂) α) :=
  TauCeti.WaveFrontSpace.restrictCLM (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset ∘L
    TauCeti.WaveFrontSpace.tensorProductLeftCLM (Opens.coe_prod _ _)
      (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)
      ((tensorProductScale E E' : ℂ) • readingCLM α.1 u)

omit [T2Space N] in
/-- The tensor product in the preferred chart at `α` depends continuously on `u`, for the
topology of bounded convergence, by hypocontinuity of the Euclidean tensor product
(`TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM`). -/
private theorem continuous_chartTensorProductLeftCLM (α : M × N) :
    Continuous (chartTensorProductLeftCLM (𝕜 := 𝕜) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α) :=
  (ContinuousLinearMap.postcomp _ (TauCeti.WaveFrontSpace.restrictCLM
    (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset)).continuous.comp
    ((TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM (Opens.coe_prod _ _)
      (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)).comp
      ((continuous_const_smul _).comp (readingCLM α.1).continuous))

/-- The reading of `u ⊗ v` in the preferred chart at `α` is the tensor product of the reading of
`u` at `α.1` with the reading of `v` at `α.2`, regarded as a function of the second factor. -/
private theorem readingCLM_tensorProductₗ_eq_left (α : M × N) (u : ScalarWaveFrontSpace 𝕜 Γ₁)
    (v : ScalarWaveFrontSpace 𝕜 Γ₂) :
    readingCLM α (tensorProductₗ u v) =
      chartTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u (readingCLM α.2 v) :=
  TauCeti.WaveFrontSpace.ext (by
    rw [toDistribution_readingCLM_tensorProductₗ]
    simp only [chartTensorProductLeftCLM, ContinuousLinearMap.comp_apply,
      WaveFrontSpace.toDistribution_restrictCLM, Distribution.restrictCLM_self,
      WaveFrontSpace.toDistribution_tensorProductLeftCLM, Distribution.transportCLM_smul,
      Distribution.smul_tensorProduct, map_smul])

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Continuity of the tensor product in the second factor.** Under the hypotheses of
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`, for a fixed
`u ∈ 𝓓'_{Γ₁}(M)` the tensor product `v ↦ u ⊗ v` (`TauCeti.BundleDistribution.tensorProduct`) is a
continuous linear map from `𝓓'_{Γ₂}(N)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`. Together with
`tensorProductRightCLM`, the tensor product is separately continuous
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM_apply`). -/
def tensorProductLeftCLM (u : ScalarWaveFrontSpace 𝕜 Γ₁) :
    ScalarWaveFrontSpace 𝕜 Γ₂ →L[𝕜] ScalarWaveFrontSpace 𝕜 (tensorCone Γ₁ Γ₂) :=
  ⟨tensorProductₗ u, BundleTest.ChartWaveFrontSpace.continuous_iff.2 fun α ↦
    ((chartTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u).restrictScalars ℝ ∘L
      readingCLM α.2).continuous.congr
      fun v ↦ (readingCLM_tensorProductₗ_eq_left hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u v).symm⟩

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toFunctional_tensorProductLeftCLM (u : ScalarWaveFrontSpace 𝕜 Γ₁)
    (v : ScalarWaveFrontSpace 𝕜 Γ₂) :
    (tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v).toFunctional =
      tensorProduct u.toFunctional v.toFunctional :=
  toFunctional_tensorProductₗ u v

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- The two partial maps of the tensor product agree: `tensorProductLeftCLM u v` and
`tensorProductRightCLM v u` are both `u ⊗ v`. -/
theorem tensorProductLeftCLM_apply (u : ScalarWaveFrontSpace 𝕜 Γ₁) (v : ScalarWaveFrontSpace 𝕜 Γ₂) :
    tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v =
      tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u :=
  BundleTest.ChartWaveFrontSpace.ext (by simp)

/-! ### Hypocontinuity -/

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Hypocontinuity of the tensor product in the normal topology, second factor.** Under the
hypotheses of `TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`, the map
`v ↦ (u ↦ u ⊗ v)` is continuous from `𝓓'_{Γ₂}(N)` to the continuous linear maps
`𝓓'_{Γ₁}(M) →L[𝕜] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N)` with the topology of uniform convergence on bounded sets:
as `v` tends to `0`, `u ⊗ v` tends to `0` uniformly for `u` in a bounded set of `𝓓'_{Γ₁}(M)`. In
each preferred chart it is the hypocontinuous Euclidean tensor product
(`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`) with the reading of `v`. -/
theorem continuous_tensorProductRightCLM :
    Continuous (tensorProductRightCLM (𝕜 := 𝕜) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) :=
  -- The topology of bounded convergence of maps into `𝓓'_{Γ₁ ⊠ Γ₂}(M × N)` is induced by
  -- composing with the readings in the preferred charts.
  BundleTest.ChartWaveFrontSpace.continuous_clm_iff_restrictScalars.2 fun α ↦
    ((ContinuousLinearMap.precomp _ (readingCLM α.1)).continuous.comp
      ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp
        (continuous_chartTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α))).congr
      fun v ↦ ContinuousLinearMap.ext fun u ↦
        (readingCLM_tensorProductₗ_eq_right hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Hypocontinuity of the tensor product in the normal topology, first factor.** Under the
hypotheses of `TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`, the map
`u ↦ (v ↦ u ⊗ v)` (`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM`) is
continuous from `𝓓'_{Γ₁}(M)` to the continuous linear maps
`𝓓'_{Γ₂}(N) →L[𝕜] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N)` with the topology of uniform convergence on bounded sets:
as `u` tends to `0`, `u ⊗ v` tends to `0` uniformly for `v` in a bounded set of `𝓓'_{Γ₂}(N)`.
Together with `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductRightCLM`,
the tensor product is hypocontinuous (Brouder, Dang and Hélein, Theorem 4.6). -/
theorem continuous_tensorProductLeftCLM :
    Continuous (tensorProductLeftCLM (𝕜 := 𝕜) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) :=
  BundleTest.ChartWaveFrontSpace.continuous_clm_iff_restrictScalars.2 fun α ↦
    ((ContinuousLinearMap.precomp _ (readingCLM α.2)).continuous.comp
      ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp
        (continuous_chartTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α))).congr
      fun u ↦ ContinuousLinearMap.ext fun v ↦
        (readingCLM_tensorProductₗ_eq_left hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u v).symm

end TauCeti.BundleDistribution.ScalarWaveFrontSpace
