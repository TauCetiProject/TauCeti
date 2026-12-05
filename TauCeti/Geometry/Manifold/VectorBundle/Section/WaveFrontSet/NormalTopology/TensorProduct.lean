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
# Continuity of the tensor product of scalar distributions on manifolds in the normal topology

Let `M` and `N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces `E` and `E'`, with `M × N` given the Euclidean product model `I.prodWithLp J`, and let `Γ₁`
and `Γ₂` be cones of nonzero covectors of `M` and `N`, closed in the complements of the zero
sections. For `u ∈ 𝓓'_{Γ₁}(M)` and `v ∈ 𝓓'_{Γ₂}(N)`, the wave front set of the tensor product
`u ⊗ v` (`TauCeti.BundleDistribution.tensorProduct`) lies in the fixed cone `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.tensorCone`,
`TauCeti.BundleDistribution.waveFrontSet_tensorProduct_subset_tensorCone`), again closed in the
complement of the zero section (`TauCeti.BundleDistribution.isOpen_diff_tensorCone`). This file
proves that the tensor product is separately continuous for the normal topologies of Hörmander's
spaces on `M`, `N` and `M × N`: for fixed `v`, and for fixed `u`,

`· ⊗ v : 𝓓'_{Γ₁}(M) →L[ℝ] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`),
`u ⊗ · : 𝓓'_{Γ₂}(N) →L[ℝ] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM`).

This is the manifold version of `TauCeti.WaveFrontSpace.tensorProductRightCLM` and
`TauCeti.WaveFrontSpace.tensorProductLeftCLM` on open subsets of Euclidean spaces. Their
hypocontinuity (`TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM`), the uniformity of these
maps over bounded sets of the fixed factor, is not carried to manifolds here.

## The argument

The normal topology of `𝓓'_Γ(M × N)` is the coarsest topology making the readings in the
preferred charts continuous into the Euclidean spaces `𝓓'_{Γ_α}` of the chart targets
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_iff`). The reading of `u ⊗ v` in the
preferred chart at `α` is the Euclidean tensor product `u_{α.1} ⊗ v_{α.2}` of the readings of `u`
at `α.1` and of `v` at `α.2`, moved to `WithLp 2 (E × E')` and multiplied by a constant
(`TauCeti.BundleDistribution.chartReading_tensorProduct`). The readings of `Γ₁` and `Γ₂` are closed
cones of nonzero vectors (`TauCeti.BundleDistribution.isOpen_diff_chartCone`), and over the chart
target the Euclidean tensor cone of the readings is the reading of `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.chartCone_tensorCone`). So the reading of `· ⊗ v` at `α` is the
Euclidean map `· ⊗ v_{α.2} : 𝓓'_{(Γ₁)_{α.1}} →L[ℂ] 𝓓'_{(Γ₁)_{α.1} ⊠ (Γ₂)_{α.2}}` composed with the
reading of `u` at `α.1`, which is continuous; similarly for `u ⊗ ·`.

## Main declarations

* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`,
  `TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM`: the tensor product as a
  continuous linear map in each factor, with `toBundleDistribution_tensorProductRightCLM`,
  `toBundleDistribution_tensorProductLeftCLM` and `tensorProductLeftCLM_apply`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product) and §8.2 (the space
  `𝓓'_Γ` and its definition on a manifold through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §4, Theorem 4.6 (the tensor product in the normal topology).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution.ScalarWaveFrontSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}
  [T2Space M] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E']

/-- The tensor product `(u, v) ↦ u ⊗ v` from `𝓓'_{Γ₁}(M) × 𝓓'_{Γ₂}(N)` into
`𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`, as a bilinear map, before its separate continuity is proved. -/
private def tensorProductₗ :
    ScalarWaveFrontSpace Γ₁ →ₗ[ℝ] ScalarWaveFrontSpace Γ₂ →ₗ[ℝ]
      ScalarWaveFrontSpace (tensorCone Γ₁ Γ₂) :=
  LinearMap.mk₂ ℝ (fun u v ↦ mk (u.toBundleDistribution.tensorProduct v.toBundleDistribution)
      (waveFrontSet_tensorProduct_subset_tensorCone u.waveFrontSet_toBundleDistribution_subset
        v.waveFrontSet_toBundleDistribution_subset))
    (fun _ _ _ ↦ ext (by simp)) (fun _ _ _ ↦ ext (by simp)) (fun _ _ _ ↦ ext (by simp))
    fun _ _ _ ↦ ext (by simp)

private theorem toBundleDistribution_tensorProductₗ (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) :
    (tensorProductₗ u v).toBundleDistribution =
      u.toBundleDistribution.tensorProduct v.toBundleDistribution :=
  toBundleDistribution_mk _ _

/-- The reading of `u ⊗ v` in the preferred chart at `α` is the Euclidean tensor product of the
readings of `u` at `α.1` and of `v` at `α.2`, moved to the Euclidean product and scaled by the
constant of `TauCeti.BundleDistribution.chartReading_tensorProduct`. -/
private theorem toDistribution_chartReadingCLM_tensorProductₗ (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) (α : M × N) :
    (chartReadingCLM α (tensorProductₗ u v)).toDistribution =
      (((MeasureTheory.Measure.addHaarScalarFactor
          (Module.finBasis ℝ (WithLp 2 (E × E'))).addHaar MeasureTheory.volume : ℝ) /
        (MeasureTheory.Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar
            MeasureTheory.volume *
          MeasureTheory.Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar
            MeasureTheory.volume) : ℝ) : ℂ) •
        Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
          (mapsTo_scalarDensityChart_prodWithLp_target α)
          ((chartReadingCLM α.1 u).toDistribution.tensorProduct
            (chartReadingCLM α.2 v).toDistribution (Opens.coe_prod _ _).subset) := by
  rw [toDistribution_chartReadingCLM, toBundleDistribution_tensorProductₗ,
    chartReading_tensorProduct, toDistribution_chartReadingCLM, toDistribution_chartReadingCLM]
  ext φ
  simp [Complex.real_smul]

variable
  (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : N ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Continuity of the tensor product in the normal topology.** Let `Γ₁` and `Γ₂` be cones of
nonzero covectors of `M` and `N`, closed in the complements of the zero sections. For a fixed
`v ∈ 𝓓'_{Γ₂}(N)`, the tensor product `u ↦ u ⊗ v` (`TauCeti.BundleDistribution.tensorProduct`) is a
continuous linear map from `𝓓'_{Γ₁}(M)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`, where `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.tensorCone`) consists of the nonzero covectors `ζ` at points
`(x, y)` with `ζ ∘ ι₁` either `0` or a covector of `Γ₁` at `x`, and `ζ ∘ ι₂` either `0` or a
covector of `Γ₂` at `y` (Brouder, Dang and Hélein, Theorem 4.6, on manifolds). -/
def tensorProductRightCLM (v : ScalarWaveFrontSpace Γ₂) :
    ScalarWaveFrontSpace Γ₁ →L[ℝ] ScalarWaveFrontSpace (tensorCone Γ₁ Γ₂) :=
  ⟨tensorProductₗ.flip v, continuous_iff.2 fun α ↦
    -- The reading at `α` is the Euclidean tensor product with the scaled reading of `v` at `α.2`.
    ((TauCeti.WaveFrontSpace.restrictCLM (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset ∘L
      TauCeti.WaveFrontSpace.tensorProductRightCLM (Opens.coe_prod _ _)
        (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
          (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
        (mapsTo_scalarDensityChart_prodWithLp_target α)
        (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
        (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
        (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
        (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)
        ((((MeasureTheory.Measure.addHaarScalarFactor
            (Module.finBasis ℝ (WithLp 2 (E × E'))).addHaar MeasureTheory.volume : ℝ) /
          (MeasureTheory.Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar
              MeasureTheory.volume *
            MeasureTheory.Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar
              MeasureTheory.volume) : ℝ) : ℂ) • chartReadingCLM α.2 v)).restrictScalars ℝ ∘L
          chartReadingCLM α.1).continuous.congr
      fun u ↦ TauCeti.WaveFrontSpace.ext (by
        rw [LinearMap.toFun_eq_coe, LinearMap.flip_apply,
          toDistribution_chartReadingCLM_tensorProductₗ]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          WaveFrontSpace.toDistribution_restrictCLM, Distribution.restrictCLM_self,
          WaveFrontSpace.toDistribution_tensorProductRightCLM, Distribution.transportCLM_smul,
          Distribution.tensorProduct_smul, map_smul])⟩

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toBundleDistribution_tensorProductRightCLM (v : ScalarWaveFrontSpace Γ₂)
    (u : ScalarWaveFrontSpace Γ₁) :
    (tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u).toBundleDistribution =
      u.toBundleDistribution.tensorProduct v.toBundleDistribution :=
  toBundleDistribution_tensorProductₗ u v

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Continuity of the tensor product in the second factor.** Under the hypotheses of
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`, for a fixed
`u ∈ 𝓓'_{Γ₁}(M)` the tensor product `v ↦ u ⊗ v` (`TauCeti.BundleDistribution.tensorProduct`) is a
continuous linear map from `𝓓'_{Γ₂}(N)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N)`. Together with
`tensorProductRightCLM`, the tensor product is separately continuous
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM_apply`). -/
def tensorProductLeftCLM (u : ScalarWaveFrontSpace Γ₁) :
    ScalarWaveFrontSpace Γ₂ →L[ℝ] ScalarWaveFrontSpace (tensorCone Γ₁ Γ₂) :=
  ⟨tensorProductₗ u, continuous_iff.2 fun α ↦
    -- The reading at `α` is the Euclidean tensor product of the scaled reading of `u` at `α.1`
    -- with the reading at `α.2`.
    ((TauCeti.WaveFrontSpace.restrictCLM (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset ∘L
      TauCeti.WaveFrontSpace.tensorProductLeftCLM (Opens.coe_prod _ _)
        (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
          (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
        (mapsTo_scalarDensityChart_prodWithLp_target α)
        (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
        (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
        (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
        (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)
        ((((MeasureTheory.Measure.addHaarScalarFactor
            (Module.finBasis ℝ (WithLp 2 (E × E'))).addHaar MeasureTheory.volume : ℝ) /
          (MeasureTheory.Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar
              MeasureTheory.volume *
            MeasureTheory.Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar
              MeasureTheory.volume) : ℝ) : ℂ) • chartReadingCLM α.1 u)).restrictScalars ℝ ∘L
          chartReadingCLM α.2).continuous.congr
      fun v ↦ TauCeti.WaveFrontSpace.ext (by
        rw [LinearMap.toFun_eq_coe, toDistribution_chartReadingCLM_tensorProductₗ]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          WaveFrontSpace.toDistribution_restrictCLM, Distribution.restrictCLM_self,
          WaveFrontSpace.toDistribution_tensorProductLeftCLM, Distribution.transportCLM_smul,
          Distribution.smul_tensorProduct, map_smul])⟩

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toBundleDistribution_tensorProductLeftCLM (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) :
    (tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v).toBundleDistribution =
      u.toBundleDistribution.tensorProduct v.toBundleDistribution :=
  toBundleDistribution_tensorProductₗ u v

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- The two partial maps of the tensor product agree: `tensorProductLeftCLM u v` and
`tensorProductRightCLM v u` are both `u ⊗ v`. -/
theorem tensorProductLeftCLM_apply (u : ScalarWaveFrontSpace Γ₁) (v : ScalarWaveFrontSpace Γ₂) :
    tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v =
      tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u :=
  ext (by simp)

end TauCeti.BundleDistribution.ScalarWaveFrontSpace
