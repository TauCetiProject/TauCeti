/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.ExternalTensor

/-!
# Continuity of the external tensor product of distributional sections of complex bundles

Let `M` and `N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces, `V` over `M` and `W` over `N` smooth complex vector bundles of finite rank, and `Γ₁` and
`Γ₂` cones of nonzero covectors of `M` and `N`, closed in the complements of the zero sections. The
space `𝓓'_Γ(M; V)` of a complex bundle consists of the distributional sections `u` whose
complex-linear extension `u_ℂ` has wave front set in `Γ`
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace`). The external tensor product `S ⊠ T` of
`S ∈ 𝓓'_{Γ₁}(M; V)` and `T ∈ 𝓓'_{Γ₂}(N; W)`, a distributional section of the complex bundle
`V ⊠_ℂ W` over `M × N` (`TauCeti.BundleDistribution.externalTensorProductComplex`), lies in
`𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠_ℂ W)` for the cone `TauCeti.BundleDistribution.tensorCone Γ₁ Γ₂`.

This file proves that the external tensor product is a continuous complex-linear map in each factor
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.externalTensorProductRightCLM`,
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.externalTensorProductLeftCLM`) for the
normal topologies, and that it is **hypocontinuous**: the maps `T ↦ (S ↦ S ⊠ T)` and
`S ↦ (T ↦ S ⊠ T)` are continuous into the spaces of continuous linear maps with the topology of
uniform convergence on bounded sets.

## The argument

Let `q` be the quotient map from the real to the complex external tensor product. By
`TauCeti.BundleDistribution.extendComplexCLM_externalTensorProductComplex`,
`(S ⊠ T)_ℂ = ½ q (S_ℂ ⊠ T_ℂ)`, where `S_ℂ ⊠ T_ℂ` is the external tensor product of complex-valued
distributional sections of real bundles. That operation is hypocontinuous
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_externalTensorProductRightCLM`), the
bundle map `q` acts continuously, and the normal topology of a complex bundle is the one induced by
`u ↦ u_ℂ`.

## Main declarations

* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.externalTensorProductRightCLM`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.externalTensorProductLeftCLM`: the
  external tensor product as a continuous linear map in each factor, with the formulas
  `(u ⊠ v)_ℂ = ½ q (u_ℂ ⊠ v_ℂ)`
  (`ComplexBundleWaveFrontSpace.toBundleWaveFrontSpace_externalTensorProductRightCLM`,
  `ComplexBundleWaveFrontSpace.toBundleWaveFrontSpace_externalTensorProductLeftCLM`).
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_externalTensorProductRightCLM`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_externalTensorProductLeftCLM`:
  hypocontinuity of the external tensor product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in complex vector bundles), §8.2 (the space
  `𝓓'_Γ`) and Theorem 8.2.9 (the wave front set of a tensor product).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 4.6 (the tensor product in the normal topology).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace E] [BorelSpace E]
  {E' H' N : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N] [SigmaCompactSpace N]
  [MeasurableSpace E'] [BorelSpace E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : N → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W J]
  {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}

/-- Half of the action of the canonical bundle map `V ⊠_ℝ W → V ⊠_ℂ W` on Hörmander's spaces. -/
private def halfExternalTensorToComplexCLM (Γ : Set (CotangentBundle (I.prodWithLp J) (M × N))) :
    BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) ℂ Γ →L[ℂ]
      BundleWaveFrontSpace (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) ℂ Γ :=
  (2⁻¹ : ℂ) • BundleWaveFrontSpace.mapCLM contMDiff_externalTensorToComplexCLM

/-- The complex external tensor product of an element of `𝓓'_{Γ₁}(M; V)` and an element of
`𝓓'_{Γ₂}(N; W)`, as an element of `𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠_ℂ W)`. -/
private def externalTensorProductMk (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    ComplexBundleWaveFrontSpace (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W)
      (tensorCone Γ₁ Γ₂) :=
  mk (u.toBundleDistribution.externalTensorProductComplex v.toBundleDistribution)
    ((waveFrontSet_extendComplexCLM_externalTensorProductComplex_subset _ _).trans
      (tensorCone_mono u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset
        v.waveFrontSet_extendComplexCLM_toBundleDistribution_subset))

variable
  (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : N ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)

/-- The formula `(u ⊠ v)_ℂ = ½ q (u_ℂ ⊠ v_ℂ)` on Hörmander's spaces. -/
private theorem toBundleWaveFrontSpace_externalTensorProductMk
    (u : ComplexBundleWaveFrontSpace F V Γ₁) (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    (externalTensorProductMk u v).toBundleWaveFrontSpace =
      halfExternalTensorToComplexCLM _
        (BundleWaveFrontSpace.externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
          v.toBundleWaveFrontSpace u.toBundleWaveFrontSpace) := by
  refine BundleWaveFrontSpace.ext ?_
  rw [toBundleDistribution_toBundleWaveFrontSpace, externalTensorProductMk, toBundleDistribution_mk,
    extendComplexCLM_externalTensorProductComplex, halfExternalTensorToComplexCLM,
    _root_.smul_apply, BundleWaveFrontSpace.toBundleDistribution_smul,
    BundleWaveFrontSpace.toBundleDistribution_mapCLM,
    BundleWaveFrontSpace.toBundleDistribution_externalTensorProductRightCLM]
  rw [toBundleDistribution_toBundleWaveFrontSpace, toBundleDistribution_toBundleWaveFrontSpace]

/-- The formula `(u ⊠ v)_ℂ = ½ q (u_ℂ ⊠ v_ℂ)` on Hörmander's spaces, for `v ↦ u ⊠ v`. -/
private theorem toBundleWaveFrontSpace_externalTensorProductMk_eq_left
    (u : ComplexBundleWaveFrontSpace F V Γ₁) (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    (externalTensorProductMk u v).toBundleWaveFrontSpace =
      halfExternalTensorToComplexCLM _
        (BundleWaveFrontSpace.externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
          u.toBundleWaveFrontSpace v.toBundleWaveFrontSpace) := by
  rw [BundleWaveFrontSpace.externalTensorProductLeftCLM_apply]
  exact toBundleWaveFrontSpace_externalTensorProductMk hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v

/-- **Continuity of the external tensor product of distributional sections of complex bundles.** Let
`Γ₁` and `Γ₂` be cones of nonzero covectors of `M` and `N`, closed in the complements of the zero
sections. For a fixed `v ∈ 𝓓'_{Γ₂}(N; W)`, the external tensor product `u ↦ u ⊠ v`
(`TauCeti.BundleDistribution.externalTensorProductComplex`) is a continuous complex-linear map from
`𝓓'_{Γ₁}(M; V)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠_ℂ W)`, for the cone
`TauCeti.BundleDistribution.tensorCone Γ₁ Γ₂`. -/
def externalTensorProductRightCLM (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    ComplexBundleWaveFrontSpace F V Γ₁ →L[ℂ]
      ComplexBundleWaveFrontSpace (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W)
        (tensorCone Γ₁ Γ₂) :=
  clmOfToBundleWaveFrontSpaceEq (fun u ↦ externalTensorProductMk u v)
    (halfExternalTensorToComplexCLM _ ∘L
      BundleWaveFrontSpace.externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
        v.toBundleWaveFrontSpace ∘L toBundleWaveFrontSpace)
    fun u ↦ toBundleWaveFrontSpace_externalTensorProductMk hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v

private theorem externalTensorProductRightCLM_apply_eq (v : ComplexBundleWaveFrontSpace F' W Γ₂)
    (u : ComplexBundleWaveFrontSpace F V Γ₁) :
    externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u =
      externalTensorProductMk u v :=
  congrFun (coe_clmOfToBundleWaveFrontSpaceEq _ _ _) u

@[simp]
theorem toBundleDistribution_externalTensorProductRightCLM (v : ComplexBundleWaveFrontSpace F' W Γ₂)
    (u : ComplexBundleWaveFrontSpace F V Γ₁) :
    (externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u).toBundleDistribution =
      u.toBundleDistribution.externalTensorProductComplex v.toBundleDistribution := by
  rw [externalTensorProductRightCLM_apply_eq]
  exact toBundleDistribution_mk _ _

/-- The formula `(u ⊠ v)_ℂ = ½ q (u_ℂ ⊠ v_ℂ)` for `u ↦ u ⊠ v`, where `q` is the canonical bundle map
`V ⊠_ℝ W → V ⊠_ℂ W` and `u_ℂ ⊠ v_ℂ` the external tensor product of complex-valued distributional
sections of the underlying real bundles. -/
theorem toBundleWaveFrontSpace_externalTensorProductRightCLM
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) (u : ComplexBundleWaveFrontSpace F V Γ₁) :
    (externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u).toBundleWaveFrontSpace =
      (2⁻¹ : ℂ) • BundleWaveFrontSpace.mapCLM contMDiff_externalTensorToComplexCLM
        (BundleWaveFrontSpace.externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
          v.toBundleWaveFrontSpace u.toBundleWaveFrontSpace) := by
  rw [externalTensorProductRightCLM_apply_eq,
    toBundleWaveFrontSpace_externalTensorProductMk hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0,
    halfExternalTensorToComplexCLM, _root_.smul_apply]

/-- **Continuity of the external tensor product of distributional sections of complex bundles in the
second factor.** Under the hypotheses of
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.externalTensorProductRightCLM`, for a fixed
`u ∈ 𝓓'_{Γ₁}(M; V)` the external tensor product `v ↦ u ⊠ v` is a continuous complex-linear map from
`𝓓'_{Γ₂}(N; W)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠_ℂ W)`. -/
def externalTensorProductLeftCLM (u : ComplexBundleWaveFrontSpace F V Γ₁) :
    ComplexBundleWaveFrontSpace F' W Γ₂ →L[ℂ]
      ComplexBundleWaveFrontSpace (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W)
        (tensorCone Γ₁ Γ₂) :=
  clmOfToBundleWaveFrontSpaceEq (fun v ↦ externalTensorProductMk u v)
    (halfExternalTensorToComplexCLM _ ∘L
      BundleWaveFrontSpace.externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
        u.toBundleWaveFrontSpace ∘L toBundleWaveFrontSpace)
    fun v ↦
      toBundleWaveFrontSpace_externalTensorProductMk_eq_left hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v

private theorem externalTensorProductLeftCLM_apply_eq (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v =
      externalTensorProductMk u v :=
  congrFun (coe_clmOfToBundleWaveFrontSpaceEq _ _ _) v

@[simp]
theorem toBundleDistribution_externalTensorProductLeftCLM (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    (externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v).toBundleDistribution =
      u.toBundleDistribution.externalTensorProductComplex v.toBundleDistribution := by
  rw [externalTensorProductLeftCLM_apply_eq]
  exact toBundleDistribution_mk _ _

/-- The formula `(u ⊠ v)_ℂ = ½ q (u_ℂ ⊠ v_ℂ)` for `v ↦ u ⊠ v`, where `q` is the canonical bundle map
`V ⊠_ℝ W → V ⊠_ℂ W` and `u_ℂ ⊠ v_ℂ` the external tensor product of complex-valued distributional
sections of the underlying real bundles. -/
theorem toBundleWaveFrontSpace_externalTensorProductLeftCLM
    (u : ComplexBundleWaveFrontSpace F V Γ₁) (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    (externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v).toBundleWaveFrontSpace =
      (2⁻¹ : ℂ) • BundleWaveFrontSpace.mapCLM contMDiff_externalTensorToComplexCLM
        (BundleWaveFrontSpace.externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
          u.toBundleWaveFrontSpace v.toBundleWaveFrontSpace) := by
  rw [externalTensorProductLeftCLM_apply_eq,
    toBundleWaveFrontSpace_externalTensorProductMk_eq_left hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0,
    halfExternalTensorToComplexCLM, _root_.smul_apply]

/-- The two partial maps of the external tensor product agree:
`externalTensorProductLeftCLM u v` and `externalTensorProductRightCLM v u` are both `u ⊠ v`. -/
theorem externalTensorProductLeftCLM_apply (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v =
      externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u := by
  rw [externalTensorProductLeftCLM_apply_eq, externalTensorProductRightCLM_apply_eq]

/-! ### Hypocontinuity -/

/-- **Hypocontinuity of the external tensor product of distributional sections of complex bundles,
second factor.** Under the hypotheses of
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.externalTensorProductRightCLM`, the map
`v ↦ (u ↦ u ⊠ v)` is continuous from `𝓓'_{Γ₂}(N; W)` to the continuous linear maps
`𝓓'_{Γ₁}(M; V) →L[ℂ] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠_ℂ W)` with the topology of uniform convergence on
bounded sets: as `v` tends to `0`, `u ⊠ v` tends to `0` uniformly for `u` in a bounded set of
`𝓓'_{Γ₁}(M; V)`. -/
theorem continuous_externalTensorProductRightCLM :
    Continuous (externalTensorProductRightCLM (F := F) (V := V) (F' := F') (W := W)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) :=
  continuous_clm_of_toBundleWaveFrontSpace_eq
    ((BundleWaveFrontSpace.continuous_externalTensorProductRightCLM
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0).comp toBundleWaveFrontSpace.continuous)
    (halfExternalTensorToComplexCLM _) toBundleWaveFrontSpace fun v u ↦
      toBundleWaveFrontSpace_externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u

/-- **Hypocontinuity of the external tensor product of distributional sections of complex bundles,
first factor.** Under the hypotheses of
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.externalTensorProductRightCLM`, the map
`u ↦ (v ↦ u ⊠ v)` is continuous from `𝓓'_{Γ₁}(M; V)` to the continuous linear maps
`𝓓'_{Γ₂}(N; W) →L[ℂ] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠_ℂ W)` with the topology of uniform convergence on
bounded sets. Together with
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_externalTensorProductRightCLM`,
the external tensor product is hypocontinuous (Brouder, Dang and Hélein, Theorem 4.6, for complex
vector bundles). -/
theorem continuous_externalTensorProductLeftCLM :
    Continuous (externalTensorProductLeftCLM (F := F) (V := V) (F' := F') (W := W)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) :=
  continuous_clm_of_toBundleWaveFrontSpace_eq
    ((BundleWaveFrontSpace.continuous_externalTensorProductLeftCLM
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0).comp toBundleWaveFrontSpace.continuous)
    (halfExternalTensorToComplexCLM _) toBundleWaveFrontSpace fun u v ↦
      toBundleWaveFrontSpace_externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v

end TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace
