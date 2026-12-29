/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# The Schwartz kernel theorem for densities

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, with density lines `|Λ|_M`, `|Λ|_N` and `|Λ|_{M × N}` (`TauCeti.DensityBundle`). The
*density tests* on `M` are the bundle tests of `|Λ|_M`, the compactly supported smooth densities;
their continuous linear functionals are the distributions on `M`, with no choice of measure.

Two density tests `μ` on `M` and `ν` on `N` have a product, the density test
`(μ ⊗ ν)(x, y) = μ x ⊗ ν y` on `M × N` (`TauCeti.BundleTest.densityProd`), whose value at
`(x, y)` is the product of densities `TauCeti.DensityBundle.prod`. It is the image of the external
tensor product `μ ⊠ ν`, a bundle test of `|Λ|_M ⊠ |Λ|_N`, under the identification of the density
tests of `|Λ|_M ⊠ |Λ|_N` with those of `|Λ|_{M × N}`
(`TauCeti.BundleTest.densityExternalTensorEquiv`). This identification is an isomorphism of
topological vector spaces: it is the native transport of bundle tests (`TauCeti.BundleTest.mapCLE`)
along the product of densities `|Λ|_M ⊠ |Λ|_N ≅ |Λ|_{M × N}`
(`TauCeti.DensityBundle.externalTensorEquiv`), which is a constant multiple of `a ⊗ b ↦ a b` in the
preferred frames (`TauCeti.DensityBundle.externalTensorEquiv_inFrame`).

Transported along it, the Schwartz kernel theorem with coefficients in vector bundles
(`LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous`) becomes **the Schwartz
kernel theorem for densities**: every real bilinear map `B` on the density tests on `M` and `N`,
with values in a real Banach space `G`, which is continuous in each variable has a unique kernel, a
continuous linear map `K` on the density tests on `M × N` with

`K (μ ⊗ ν) = B μ ν`

(`LinearMap.existsUnique_schwartzKernel_densityProd_of_continuous`). In operator form, every
continuous linear map `A` from the density tests on `N` to the distributions on `M` is given by a
unique distribution `K` on `M × N` with `K (μ ⊗ ν) = A ν μ`
(`ContinuousLinearMap.existsUnique_schwartzKernel_densityProd`). This is the form of the kernel
theorem that needs no measure on either factor: the kernel of an operator between densities is a
distribution on the product.

## Main declarations

* `TauCeti.BundleTest.densityExternalTensorEquiv`: the density tests of `|Λ|_M ⊠ |Λ|_N` and of
  `|Λ|_{M × N}` are isomorphic topological vector spaces, through the product of densities.
* `TauCeti.BundleTest.densityProd`: the product `μ ⊗ ν` of density tests, bilinear
  (`TauCeti.BundleTest.densityProdₗ`).
* `TauCeti.BundleTest.ext_densityProd`: continuous linear maps on the density tests on `M × N` that
  agree on products of density tests are equal.
* `LinearMap.existsUnique_schwartzKernel_densityProd_of_continuous`,
  `ContinuousLinearMap.existsUnique_schwartzKernel_densityProd`: the Schwartz kernel theorem for
  densities.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem) and §6.3 (density bundles and
  distributions on manifolds).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff CompactConvergenceCLM

namespace TauCeti.BundleTest

open DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- **Density tests on a product.** The bundle tests of the external tensor product
`|Λ|_M ⊠ |Λ|_N` of the density lines of `M` and `N` are the density tests on `M × N`, as topological
vector spaces: a test `s` goes to the density test `p ↦ externalTensorEquiv p (s p)`, through the
product of densities `TauCeti.DensityBundle.externalTensorEquiv`. In the preferred frames at each
point, the product of densities is a fixed multiple of `a ⊗ b ↦ a b`, so the transport of bundle
tests along it is continuous in both directions. -/
def densityExternalTensorEquiv :
    BundleTest (I.prod J) (ProjectiveTensor ℝ ℝ ℝ)
        (ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N)) ≃L[ℝ]
      BundleTest (I.prod J) ℝ (DensityBundle (I.prod J) (M × N)) :=
  BundleTest.mapCLE (I := I.prod J)
    (fun a ↦ trivializationAt _ (ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N)) a)
    (fun a ↦ trivializationAt ℝ (DensityBundle (I.prod J) (M × N)) a)
    (fun a ↦ ⟨(chartAt (ModelProd H H') a).source, (chartAt (ModelProd H H') a).open_source⟩)
    (fun a ↦ (baseSet_trivializationAt_externalTensor (I := I) (J := J) a).ge)
    (fun a ↦ (CharDensity.baseSet_trivializationAt (J := I.prod J) absHom a).ge)
    (fun p ↦ ⟨p, mem_chart_source _ p⟩)
    (fun p ↦ externalTensorEquiv p) contMDiff_externalTensorEquiv
    contMDiff_externalTensorEquiv_symm
    (fun _ ↦ ContMDiffMap.const (prodFrameConstant E E' •
      (ProjectiveTensor.lid ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap))
    (fun _ ↦ ContMDiffMap.const ((prodFrameConstant E E')⁻¹ •
      (ProjectiveTensor.lid ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap))
    -- The frame coordinates are the readings in the preferred trivializations at `a`, on the
    -- source of the chart at `a`.
    (fun a s x ↦ by
      simp only [Trivialization.frameCoordinates_apply, ContMDiffSection.mapEquiv_apply]
      exact (externalTensorEquiv_inFrame x.property _).trans (by simp))
    (fun a s x ↦ by
      simp only [Trivialization.frameCoordinates_apply, ContMDiffSection.mapEquiv_symm,
        ContMDiffSection.mapEquiv_apply]
      exact (externalTensorEquiv_symm_inFrame x.property _).trans (by simp))

/-- A bundle test of `|Λ|_M ⊠ |Λ|_N` goes to the product of densities of its values. -/
@[simp]
theorem densityExternalTensorEquiv_apply
    (s : BundleTest (I.prod J) (ProjectiveTensor ℝ ℝ ℝ)
      (ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N))) (p : M × N) :
    densityExternalTensorEquiv s p = externalTensorEquiv p (s p) :=
  BundleTest.mapCLE_apply ..

/-- A density test on `M × N` goes to the splitting of its values as tensors of densities. -/
@[simp]
theorem densityExternalTensorEquiv_symm_apply
    (s : BundleTest (I.prod J) ℝ (DensityBundle (I.prod J) (M × N))) (p : M × N) :
    densityExternalTensorEquiv.symm s p = (externalTensorEquiv p).symm (s p) :=
  BundleTest.mapCLE_symm_apply ..

/-- The **product** `(μ ⊗ ν)(x, y) = μ x ⊗ ν y` of a density test `μ` on `M` and a density test `ν`
on `N`, a density test on `M × N`. It is the image of the external tensor product `μ ⊠ ν` under
`TauCeti.BundleTest.densityExternalTensorEquiv`. -/
def densityProd (μ : BundleTest I ℝ (DensityBundle I M)) (ν : BundleTest J ℝ (DensityBundle J N)) :
    BundleTest (I.prod J) ℝ (DensityBundle (I.prod J) (M × N)) :=
  densityExternalTensorEquiv (μ.externalTensor ν)

/-- The product of density tests is the product of densities of their values. -/
@[simp]
theorem densityProd_apply (μ : BundleTest I ℝ (DensityBundle I M))
    (ν : BundleTest J ℝ (DensityBundle J N)) (p : M × N) :
    μ.densityProd ν p = DensityBundle.prod (μ p.1) (ν p.2) := by
  rw [densityProd, densityExternalTensorEquiv_apply, externalTensor_apply]
  exact externalTensorEquiv_tmul p (μ p.1) (ν p.2)

/-- The identification of density tests sends `μ ⊠ ν` to the product `μ ⊗ ν`. -/
@[simp]
theorem densityExternalTensorEquiv_externalTensor (μ : BundleTest I ℝ (DensityBundle I M))
    (ν : BundleTest J ℝ (DensityBundle J N)) :
    densityExternalTensorEquiv (μ.externalTensor ν) = μ.densityProd ν :=
  (rfl)

/-- The inverse identification of density tests sends the product `μ ⊗ ν` to `μ ⊠ ν`. -/
@[simp]
theorem densityExternalTensorEquiv_symm_densityProd (μ : BundleTest I ℝ (DensityBundle I M))
    (ν : BundleTest J ℝ (DensityBundle J N)) :
    densityExternalTensorEquiv.symm (μ.densityProd ν) = μ.externalTensor ν := by
  rw [ContinuousLinearEquiv.symm_apply_eq, densityExternalTensorEquiv_externalTensor]

/-- The product of density tests, as a bilinear map: the bilinear external tensor product
`TauCeti.BundleTest.externalTensorₗ` followed by `TauCeti.BundleTest.densityExternalTensorEquiv`. -/
def densityProdₗ :
    BundleTest I ℝ (DensityBundle I M) →ₗ[ℝ] BundleTest J ℝ (DensityBundle J N) →ₗ[ℝ]
      BundleTest (I.prod J) ℝ (DensityBundle (I.prod J) (M × N)) :=
  externalTensorₗ.compr₂ densityExternalTensorEquiv.toLinearMap

@[simp]
theorem densityProdₗ_apply (μ : BundleTest I ℝ (DensityBundle I M))
    (ν : BundleTest J ℝ (DensityBundle J N)) :
    densityProdₗ μ ν = μ.densityProd ν := by
  rw [densityProdₗ, LinearMap.compr₂_apply, externalTensorₗ_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, densityExternalTensorEquiv_externalTensor]

/-- The product of density tests with the zero test on the left vanishes. -/
@[simp]
theorem zero_densityProd (ν : BundleTest J ℝ (DensityBundle J N)) :
    (0 : BundleTest I ℝ (DensityBundle I M)).densityProd ν = 0 := by
  rw [← densityProdₗ_apply, LinearMap.map_zero₂]

/-- The product of density tests with the zero test on the right vanishes. -/
@[simp]
theorem densityProd_zero (μ : BundleTest I ℝ (DensityBundle I M)) :
    μ.densityProd (0 : BundleTest J ℝ (DensityBundle J N)) = 0 := by
  rw [← densityProdₗ_apply, map_zero]

/-- The product of density tests is additive in its first factor. -/
theorem add_densityProd (μ μ' : BundleTest I ℝ (DensityBundle I M))
    (ν : BundleTest J ℝ (DensityBundle J N)) :
    (μ + μ').densityProd ν = μ.densityProd ν + μ'.densityProd ν := by
  simp only [← densityProdₗ_apply, LinearMap.map_add₂]

/-- The product of density tests is additive in its second factor. -/
theorem densityProd_add (μ : BundleTest I ℝ (DensityBundle I M))
    (ν ν' : BundleTest J ℝ (DensityBundle J N)) :
    μ.densityProd (ν + ν') = μ.densityProd ν + μ.densityProd ν' := by
  simp only [← densityProdₗ_apply, map_add]

/-- The product of density tests is homogeneous in its first factor. -/
theorem smul_densityProd (a : ℝ) (μ : BundleTest I ℝ (DensityBundle I M))
    (ν : BundleTest J ℝ (DensityBundle J N)) :
    (a • μ).densityProd ν = a • μ.densityProd ν := by
  simp only [← densityProdₗ_apply, LinearMap.map_smul₂]

/-- The product of density tests is homogeneous in its second factor. -/
theorem densityProd_smul (a : ℝ) (μ : BundleTest I ℝ (DensityBundle I M))
    (ν : BundleTest J ℝ (DensityBundle J N)) :
    μ.densityProd (a • ν) = a • μ.densityProd ν := by
  simp only [← densityProdₗ_apply, map_smul]

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- **Distributions on a product are determined by their values on products of densities.** Two
continuous linear maps on the density tests on `M × N` agree once they agree on every product
`μ ⊗ ν` of a density test `μ` on `M` and a density test `ν` on `N`. -/
theorem ext_densityProd {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    {K K' : BundleTest (I.prod J) ℝ (DensityBundle (I.prod J) (M × N)) →L[ℝ] G}
    (h : ∀ (μ : BundleTest I ℝ (DensityBundle I M)) (ν : BundleTest J ℝ (DensityBundle J N)),
      K (μ.densityProd ν) = K' (μ.densityProd ν)) : K = K' := by
  have : K.comp densityExternalTensorEquiv.toContinuousLinearMap =
      K'.comp densityExternalTensorEquiv.toContinuousLinearMap :=
    ext_externalTensor fun μ ν ↦ h μ ν
  ext s
  simpa using DFunLike.congr_fun this (densityExternalTensorEquiv.symm s)

end TauCeti.BundleTest

open TauCeti TauCeti.BundleTest

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **The Schwartz kernel theorem for densities.** Let `B` be a real bilinear map on the density
tests on `M` and `N`, the compactly supported smooth densities with their test topologies, with
values in a real Banach space `G`, which is continuous in each variable. Then there is a unique
continuous linear map `K` on the density tests on `M × N`, the kernel of `B`, with
`K (μ ⊗ ν) = B μ ν` for all density tests `μ` on `M` and `ν` on `N`. -/
theorem LinearMap.existsUnique_schwartzKernel_densityProd_of_continuous
    (B : BundleTest I ℝ (DensityBundle I M) →ₗ[ℝ] BundleTest J ℝ (DensityBundle J N) →ₗ[ℝ] G)
    (h₁ : ∀ ν, Continuous fun μ ↦ B μ ν) (h₂ : ∀ μ, Continuous (B μ)) :
    ∃! K : BundleTest (I.prod J) ℝ (DensityBundle (I.prod J) (M × N)) →L[ℝ] G,
      ∀ μ ν, K (μ.densityProd ν) = B μ ν := by
  -- Transport the kernel on the tests of `|Λ|_M ⊠ |Λ|_N` to the density tests on `M × N`.
  obtain ⟨K, hK, -⟩ := LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous B h₁ h₂
  refine ⟨K.comp densityExternalTensorEquiv.symm.toContinuousLinearMap, fun μ ν ↦ ?_,
    fun K' hK' ↦ ext_densityProd fun μ ν ↦ (hK' μ ν).trans ?_⟩
  · simp [hK]
  · simp [hK]

/-- **The Schwartz kernel theorem for densities, operator form.** Every continuous linear map `A`
from the density tests on `N` to the `G`-valued continuous linear functionals on the density tests
on `M`, with the topology of compact convergence, has a unique kernel: a continuous linear map `K`
on the density tests on `M × N` with `K (μ ⊗ ν) = A ν μ` for all density tests `μ` on `M` and `ν`
on `N`. For `G = ℝ`, `A` is an operator from densities on `N` to distributions on `M`, and its
kernel `K` is a distribution on `M × N`. -/
theorem ContinuousLinearMap.existsUnique_schwartzKernel_densityProd
    (A : BundleTest J ℝ (DensityBundle J N) →L[ℝ]
      (BundleTest I ℝ (DensityBundle I M) →L_c[ℝ] G)) :
    ∃! K : BundleTest (I.prod J) ℝ (DensityBundle (I.prod J) (M × N)) →L[ℝ] G,
      ∀ μ ν, K (μ.densityProd ν) = A ν μ :=
  LinearMap.existsUnique_schwartzKernel_densityProd_of_continuous
    (LinearMap.mk₂ ℝ (fun μ ν ↦ A ν μ) (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (fun ν ↦ map_continuous (A ν))
    (fun μ ↦ (ContinuousEvalConst.continuous_eval_const μ).comp A.continuous)
