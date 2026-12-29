/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ExternalTensor.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.TensorProduct
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Continuity of the external tensor product of distributional sections in the normal topology

Let `M` and `N` be σ-compact manifolds without boundary modelled on finite-dimensional real inner
product spaces `E` and `E'`, with `M × N` given the Euclidean product model `I.prodWithLp J`, let
`V` over `M` and `W` over `N` be smooth real vector bundles of finite rank, and let `Γ₁` and `Γ₂` be
cones of nonzero covectors of `M` and `N`, closed in the complements of the zero sections. Any `S ∈
𝓓'_{Γ₁}(M; V)` and `T ∈ 𝓓'_{Γ₂}(N; W)` with values in a field `𝕜` between `ℝ` and `ℂ` have an
external tensor product `S ⊠ T` (`TauCeti.BundleDistribution.externalTensorProduct`), a
distributional section of `V ⊠ W` whose wave front set lies in the fixed cone `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.tensorCone`,
`TauCeti.BundleDistribution.waveFrontSet_externalTensorProduct_subset_tensorCone`). This file proves
that the external tensor product is separately continuous for the normal topologies of Hörmander's
spaces of distributional sections: for fixed `T`, and for fixed `S`,

`· ⊠ T : 𝓓'_{Γ₁}(M; V) →L[𝕜] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.externalTensorProductRightCLM`),
`S ⊠ · : 𝓓'_{Γ₂}(N; W) →L[𝕜] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.externalTensorProductLeftCLM`),

and that it is **hypocontinuous**: the maps `T ↦ (S ↦ S ⊠ T)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_externalTensorProductRightCLM`) and
`S ↦ (T ↦ S ⊠ T)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_externalTensorProductLeftCLM`) are
continuous into the spaces of continuous linear maps with the topology of uniform convergence on
bounded sets. This is the finite-rank bundle version of the scalar statements
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductRightCLM` and
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductLeftCLM`.

## The argument

The argument is that of the product of distributional sections over one manifold
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`), with the
scalar tensor product in place of the scalar product. The normal topology of
`𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)` is induced by the contractions with the smooth sections `γ` of
`(V ⊠ W)*` (`TauCeti.BundleDistribution.BundleWaveFrontSpace.isInducing_contractCLM`), and that of
the scalar space `𝓓'_{Γ₁ ⊠ Γ₂}(M × N)` is local on `M × N`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.isInducing_smulLeftCLM`), both for the
topologies themselves and for the topologies of bounded convergence of continuous linear maps into
them. Near a point `(x₀, y₀)`, take cut-off frames `eᵢ` of `V` near `x₀` and `fⱼ` of `W` near `y₀`
with dual frames `εⁱ` and `φʲ`, and a smooth function `ρ` on `M × N`, equal to `1` near
`(x₀, y₀)`, supported where both cutoffs are `1`. Then
(`TauCeti.BundleDistribution.smulLeftDualCLM_mapCLM_externalTensorProduct`)

`ρ ⟨S ⊠ T, γ⟩ = ∑ᵢⱼ ρ γ(eᵢ ⊠ fⱼ) (⟨S, εⁱ⟩ ⊗ ⟨T, φʲ⟩)`.

Each term is a contraction, continuous by definition of the normal topology, followed by the
scalar tensor product with a contraction of the other factor, separately continuous and
hypocontinuous by the scalar statements, and multiplication by a smooth function, continuous by
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.smulLeftCLM`.

## Main declarations

* `TauCeti.BundleDistribution.BundleWaveFrontSpace.externalTensorProductRightCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.externalTensorProductLeftCLM`: the external
  tensor product as a continuous linear map in each factor, with
  `toBundleDistribution_externalTensorProductRightCLM`,
  `toBundleDistribution_externalTensorProductLeftCLM` and `externalTensorProductLeftCLM_apply`.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_externalTensorProductRightCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_externalTensorProductLeftCLM`:
  hypocontinuity of the external tensor product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product) and §8.2 (the space
  `𝓓'_Γ` on a manifold and for vector bundles, through local coordinates and trivializations).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §4, Theorem 4.6 (the tensor product in the normal topology, and its
  hypocontinuity).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology TensorProduct

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W J]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}

omit [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W J]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [∀ x, Module ℝ (V x)]
  [∀ y, Module ℝ (W y)] [∀ x, AddCommGroup (V x)] [∀ y, AddCommGroup (W y)] in
/-- Near every point of `M × N` there are cut-off frames of `V` and `W` and a smooth function on
`M × N`, equal to `1` near the point, supported where both cutoffs are `1`. -/
private theorem exists_frameCutoff_prod_eventuallyEq_one (p₀ : M × N) :
    ∃ (d : FrameCutoff I F V × FrameCutoff J F' W) (ρ : C^∞⟮I.prodWithLp J, M × N; ℝ⟯),
      ρ =ᶠ[𝓝 p₀] 1 ∧ ∀ p, ρ p ≠ 0 → d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1 := by
  obtain ⟨d₁, hd₁⟩ := FrameCutoff.exists_mem_interior (I := I) F V p₀.1
  obtain ⟨d₂, hd₂⟩ := FrameCutoff.exists_mem_interior (I := J) F' W p₀.2
  obtain ⟨ρ, hρs, hρ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := I.prodWithLp J) (n := ∞) ((isOpen_interior.prod isOpen_interior).mem_nhds ⟨hd₁, hd₂⟩)
  exact ⟨(d₁, d₂), ρ, hρ1, fun p hp ↦ ⟨interior_subset (hρs (subset_tsupport _ hp)).1,
    interior_subset (hρs (subset_tsupport _ hp)).2⟩⟩

namespace BundleWaveFrontSpace

/-- The external tensor product of an element of `𝓓'_{Γ₁}(M; V)` and an element of
`𝓓'_{Γ₂}(N; W)`, as an element of `𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`. -/
private def externalTensorProductMk (u : BundleWaveFrontSpace F V 𝕜 Γ₁)
    (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) 𝕜 (tensorCone Γ₁ Γ₂) :=
  mk (u.toBundleDistribution.externalTensorProduct v.toBundleDistribution)
    (waveFrontSet_externalTensorProduct_subset_tensorCone
      u.waveFrontSet_toBundleDistribution_subset v.waveFrontSet_toBundleDistribution_subset)

variable
  (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : N ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **The external tensor product in a pair of cut-off frames**, on Hörmander's spaces: near every
point `p₀` of `M × N` there are cut-off frames `eᵢ`, `fⱼ` and a smooth function `ρ`, equal to `1`
near `p₀`, such that the contraction of `u ⊠ v` with `γ`, multiplied by `ρ`, is
`∑ᵢⱼ ρ γ(eᵢ ⊠ fⱼ) (⟨u, εⁱ⟩ ⊗ ⟨v, φʲ⟩)`. -/
private theorem exists_smulLeftCLM_contractCLM_externalTensorProduct
    {γ : ∀ p : M × N, ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p}
    (hγ : ContMDiff (I.prodWithLp J)
      ((I.prodWithLp J).prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p) p (γ p)))
    (p₀ : M × N) :
    ∃ (d : FrameCutoff I F V × FrameCutoff J F' W) (ρ : C^∞⟮I.prodWithLp J, M × N; ℝ⟯),
      ρ =ᶠ[𝓝 p₀] 1 ∧
      ∀ (u : BundleWaveFrontSpace F V 𝕜 Γ₁) (v : BundleWaveFrontSpace F' W 𝕜 Γ₂),
        ScalarWaveFrontSpace.smulLeftCLM ρ (contractCLM hγ (externalTensorProductMk u v)) =
          ∑ i, ∑ j, ScalarWaveFrontSpace.smulLeftCLM
            (ρ * contractSection hγ (FrameCutoff.externalTensorFrame d i j))
            (ScalarWaveFrontSpace.tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
              (contractCLM (d.2.contMDiff_dualFrame j) v)
              (contractCLM (d.1.contMDiff_dualFrame i) u)) := by
  obtain ⟨d, ρ, hρ1, hρ⟩ := exists_frameCutoff_prod_eventuallyEq_one (I := I) (F := F) (V := V)
    (J := J) (F' := F') (W := W) p₀
  refine ⟨d, ρ, hρ1, fun u v ↦ BundleTest.ChartWaveFrontSpace.ext ?_⟩
  simp only [BundleTest.ChartWaveFrontSpace.toFunctional_sum,
    ScalarWaveFrontSpace.toFunctional_smulLeftCLM, toFunctional_contractCLM,
    ScalarWaveFrontSpace.toFunctional_tensorProductRightCLM, externalTensorProductMk,
    toBundleDistribution_mk]
  exact smulLeftDualCLM_mapCLM_externalTensorProduct d hρ hγ

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Continuity of the external tensor product of distributional sections in the normal
topology.** Let `Γ₁` and `Γ₂` be cones of nonzero covectors of `M` and `N`, closed in the
complements of the zero sections. For a fixed `v ∈ 𝓓'_{Γ₂}(N; W)`, the external tensor product
`u ↦ u ⊠ v` (`TauCeti.BundleDistribution.externalTensorProduct`) is a continuous linear map from
`𝓓'_{Γ₁}(M; V)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`, where `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.tensorCone`) consists of the nonzero covectors `ζ` at points `(x, y)`
with `ζ ∘ ι₁` either `0` or a covector of `Γ₁` at `x`, and `ζ ∘ ι₂` either `0` or a covector of
`Γ₂` at `y`. -/
def externalTensorProductRightCLM (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    BundleWaveFrontSpace F V 𝕜 Γ₁ →L[𝕜]
      BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) 𝕜
        (tensorCone Γ₁ Γ₂) where
  toFun u := externalTensorProductMk u v
  map_add' u u' := ext (by
    simp only [externalTensorProductMk, toBundleDistribution_mk, map_add]
    exact add_externalTensorProduct _)
  map_smul' a u := ext (by
    simp only [externalTensorProductMk, toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact smul_externalTensorProduct a)
  cont := continuous_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM fun p₀ ↦ by
      obtain ⟨d, ρ, hρ1, hρ⟩ := exists_smulLeftCLM_contractCLM_externalTensorProduct
        (𝕜 := 𝕜) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hγ p₀
      refine ⟨ρ, hρ1, (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
        (ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (FrameCutoff.externalTensorFrame d i j)) ∘L
          ScalarWaveFrontSpace.tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
            (contractCLM (d.2.contMDiff_dualFrame j) v) ∘L
          contractCLM (d.1.contMDiff_dualFrame i)).continuous).congr fun u ↦ ?_⟩
      exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toBundleDistribution_externalTensorProductRightCLM (v : BundleWaveFrontSpace F' W 𝕜 Γ₂)
    (u : BundleWaveFrontSpace F V 𝕜 Γ₁) :
    (externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u).toBundleDistribution =
      u.toBundleDistribution.externalTensorProduct v.toBundleDistribution :=
  toBundleDistribution_mk _ _

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Continuity of the external tensor product of distributional sections in the second
factor.** Under the hypotheses of
`TauCeti.BundleDistribution.BundleWaveFrontSpace.externalTensorProductRightCLM`, for a fixed
`u ∈ 𝓓'_{Γ₁}(M; V)` the external tensor product `v ↦ u ⊠ v`
(`TauCeti.BundleDistribution.externalTensorProduct`) is a continuous linear map from
`𝓓'_{Γ₂}(N; W)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`. -/
def externalTensorProductLeftCLM (u : BundleWaveFrontSpace F V 𝕜 Γ₁) :
    BundleWaveFrontSpace F' W 𝕜 Γ₂ →L[𝕜]
      BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) 𝕜
        (tensorCone Γ₁ Γ₂) where
  toFun v := externalTensorProductMk u v
  map_add' v v' := ext (by
    simp only [externalTensorProductMk, toBundleDistribution_mk, map_add]
    exact externalTensorProduct_add _)
  map_smul' a v := ext (by
    simp only [externalTensorProductMk, toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact externalTensorProduct_smul a)
  cont := continuous_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM fun p₀ ↦ by
      obtain ⟨d, ρ, hρ1, hρ⟩ := exists_smulLeftCLM_contractCLM_externalTensorProduct
        (𝕜 := 𝕜) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hγ p₀
      refine ⟨ρ, hρ1, (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
        (ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (FrameCutoff.externalTensorFrame d i j)) ∘L
          ScalarWaveFrontSpace.tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
            (contractCLM (d.1.contMDiff_dualFrame i) u) ∘L
          contractCLM (d.2.contMDiff_dualFrame j)).continuous).congr fun v ↦ ?_⟩
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ScalarWaveFrontSpace.tensorProductLeftCLM_apply]
      exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toBundleDistribution_externalTensorProductLeftCLM (u : BundleWaveFrontSpace F V 𝕜 Γ₁)
    (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    (externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v).toBundleDistribution =
      u.toBundleDistribution.externalTensorProduct v.toBundleDistribution :=
  toBundleDistribution_mk _ _

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- The two partial maps of the external tensor product agree:
`externalTensorProductLeftCLM u v = externalTensorProductRightCLM v u`, both being `u ⊠ v`. -/
theorem externalTensorProductLeftCLM_apply (u : BundleWaveFrontSpace F V 𝕜 Γ₁)
    (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    externalTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v =
      externalTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u :=
  (rfl)

/-! ### Hypocontinuity -/

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Hypocontinuity of the external tensor product of distributional sections, second factor.**
Under the hypotheses of
`TauCeti.BundleDistribution.BundleWaveFrontSpace.externalTensorProductRightCLM`, the map
`v ↦ (u ↦ u ⊠ v)` is continuous from `𝓓'_{Γ₂}(N; W)` to the continuous linear maps
`𝓓'_{Γ₁}(M; V) →L[𝕜] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)` with the topology of uniform convergence on
bounded sets: as `v` tends to `0`, `u ⊠ v` tends to `0` uniformly for `u` in a bounded set of
`𝓓'_{Γ₁}(M; V)`. -/
theorem continuous_externalTensorProductRightCLM :
    Continuous (externalTensorProductRightCLM (F := F) (V := V) (F' := F') (W := W) (𝕜 := 𝕜)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) := by
  refine continuous_clm_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_clm_of_forall_continuous_smulLeftCLM fun p₀ ↦ ?_
  obtain ⟨d, ρ, hρ1, hρ⟩ := exists_smulLeftCLM_contractCLM_externalTensorProduct
    (𝕜 := 𝕜) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hγ p₀
  refine ⟨ρ, hρ1, ?_⟩
  -- Instance search for this instance on the scalar space over `M × N` times out, so it is given
  -- directly.
  have : ContinuousConstSMul 𝕜 (ScalarWaveFrontSpace 𝕜 (tensorCone Γ₁ Γ₂)) :=
    BundleTest.ChartWaveFrontSpace.instContinuousSMulValues.continuousConstSMul
  -- In the frames, `v ↦ ρ ⟨(· ⊠ v), γ⟩` is a finite sum of scalar tensor products with the
  -- contractions of `v`, which depend continuously on `v` by hypocontinuity of the scalar tensor
  -- product.
  have hterm i j : Continuous fun v : BundleWaveFrontSpace F' W 𝕜 Γ₂ ↦
      ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (FrameCutoff.externalTensorFrame d i j)) ∘L
        ScalarWaveFrontSpace.tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
          (contractCLM (d.2.contMDiff_dualFrame j) v) ∘L
        contractCLM (d.1.contMDiff_dualFrame i) :=
    (ContinuousLinearMap.postcomp _ _).continuous.comp
      ((ContinuousLinearMap.precomp _ _).continuous.comp
        ((ScalarWaveFrontSpace.continuous_tensorProductRightCLM
          hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0).comp
          (contractCLM (d.2.contMDiff_dualFrame j)).continuous))
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ hterm i j).congr fun v ↦ ?_
  ext1 u
  simp only [_root_.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Hypocontinuity of the external tensor product of distributional sections, first factor.**
Under the hypotheses of
`TauCeti.BundleDistribution.BundleWaveFrontSpace.externalTensorProductRightCLM`, the map
`u ↦ (v ↦ u ⊠ v)` (`TauCeti.BundleDistribution.BundleWaveFrontSpace.externalTensorProductLeftCLM`)
is continuous from `𝓓'_{Γ₁}(M; V)` to the continuous linear maps
`𝓓'_{Γ₂}(N; W) →L[𝕜] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)` with the topology of uniform convergence on
bounded sets: as `u` tends to `0`, `u ⊠ v` tends to `0` uniformly for `v` in a bounded set of
`𝓓'_{Γ₂}(N; W)`. Together with
`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_externalTensorProductRightCLM`, the
external tensor product is hypocontinuous (Brouder, Dang and Hélein, Theorem 4.6, for
distributional sections of vector bundles). -/
theorem continuous_externalTensorProductLeftCLM :
    Continuous (externalTensorProductLeftCLM (F := F) (V := V) (F' := F') (W := W) (𝕜 := 𝕜)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) := by
  refine continuous_clm_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_clm_of_forall_continuous_smulLeftCLM fun p₀ ↦ ?_
  obtain ⟨d, ρ, hρ1, hρ⟩ := exists_smulLeftCLM_contractCLM_externalTensorProduct
    (𝕜 := 𝕜) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hγ p₀
  refine ⟨ρ, hρ1, ?_⟩
  -- Instance search for this instance on the scalar space over `M × N` times out, so it is given
  -- directly.
  have : ContinuousConstSMul 𝕜 (ScalarWaveFrontSpace 𝕜 (tensorCone Γ₁ Γ₂)) :=
    BundleTest.ChartWaveFrontSpace.instContinuousSMulValues.continuousConstSMul
  -- In the frames, `u ↦ ρ ⟨(u ⊠ ·), γ⟩` is a finite sum of scalar tensor products with the
  -- contractions of `u`, which depend continuously on `u` by hypocontinuity of the scalar tensor
  -- product.
  have hterm i j : Continuous fun u : BundleWaveFrontSpace F V 𝕜 Γ₁ ↦
      ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (FrameCutoff.externalTensorFrame d i j)) ∘L
        ScalarWaveFrontSpace.tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
          (contractCLM (d.1.contMDiff_dualFrame i) u) ∘L
        contractCLM (d.2.contMDiff_dualFrame j) :=
    (ContinuousLinearMap.postcomp _ _).continuous.comp
      ((ContinuousLinearMap.precomp _ _).continuous.comp
        ((ScalarWaveFrontSpace.continuous_tensorProductLeftCLM
          hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0).comp
          (contractCLM (d.1.contMDiff_dualFrame i)).continuous))
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ hterm i j).congr fun u ↦ ?_
  ext1 v
  simp only [_root_.sum_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans (hρ u v).symm
  exact congrArg (ScalarWaveFrontSpace.smulLeftCLM _)
    (ScalarWaveFrontSpace.tensorProductLeftCLM_apply hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 _ _)

end BundleWaveFrontSpace

end TauCeti.BundleDistribution
