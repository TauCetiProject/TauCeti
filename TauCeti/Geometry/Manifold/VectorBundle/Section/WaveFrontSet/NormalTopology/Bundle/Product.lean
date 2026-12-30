/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Product
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Continuity of the product of distributional sections in the normal topology

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
`V` and `W` smooth real vector bundles of finite rank over `M`, and `Γ₁` and `Γ₂` cones of nonzero
covectors of `M`, closed in the complement of the zero section, such that no covector `(x, ξ)` of
`Γ₁` is opposite to a covector `(x, -ξ)` of `Γ₂`. Then any `S ∈ 𝓓'_{Γ₁}(M; V)` and `T ∈ 𝓓'_{Γ₂}(M;
W)` with values in a field `𝕜` between `ℝ` and `ℂ` have a product `S T`
(`TauCeti.BundleDistribution.bundleProduct`), a distributional section of `V ⊗ W` whose wave front
set lies in the fixed cone `Γ₁ + Γ₂` (`TauCeti.BundleDistribution.productCone`,
`TauCeti.BundleDistribution.waveFrontSet_bundleProduct_subset_productCone`). This file proves that
the product is separately continuous for the normal topologies of Hörmander's spaces of
distributional sections: for fixed `T`, and for fixed `S`,

`· T : 𝓓'_{Γ₁}(M; V) →L[𝕜] 𝓓'_{Γ₁ + Γ₂}(M; V ⊗ W)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`),
`S · : 𝓓'_{Γ₂}(M; W) →L[𝕜] 𝓓'_{Γ₁ + Γ₂}(M; V ⊗ W)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductLeftCLM`),

and that it is **hypocontinuous**: the maps `T ↦ (S ↦ S T)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`) and
`S ↦ (T ↦ S T)` (`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductLeftCLM`)
are continuous into the spaces of continuous linear maps with the topology of uniform convergence
on bounded sets. This is the bundle version of the scalar statements
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productRightCLM` and
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productLeftCLM`.

## The argument

The normal topology of `𝓓'_{Γ₁ + Γ₂}(M; V ⊗ W)` is induced by the contractions with the smooth
sections `γ` of `(V ⊗ W)*`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.isInducing_contractCLM`), and that of the scalar
space `𝓓'_{Γ₁ + Γ₂}(M)` is local on `M`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.isInducing_smulLeftCLM`), both for the
topologies themselves and for the topologies of bounded convergence of continuous linear maps into
them. Near a point `x₀`, take cut-off frames `eᵢ` of `V` and `fⱼ` of `W` with dual frames `εⁱ` and
`φʲ`, and a smooth function `ρ`, equal to `1` near `x₀`, supported where both cutoffs are `1`. Then
`ρ γ = ∑ᵢⱼ ρ γ(eᵢ ⊗ fⱼ) εⁱ ⊗ φʲ`, and since the contraction of `S T` with `εⁱ ⊗ φʲ` is the scalar
product `⟨S, εⁱ⟩ ⟨T, φʲ⟩` (`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleProduct`),

`ρ ⟨S T, γ⟩ = ∑ᵢⱼ ρ γ(eᵢ ⊗ fⱼ) ⟨S, εⁱ⟩ ⟨T, φʲ⟩`.

Each term is a contraction, continuous by definition of the normal topology, followed by the
scalar product with a contraction of the other factor, separately continuous and hypocontinuous by
the scalar statements, and multiplication by a smooth function, continuous by
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.smulLeftCLM`.

## Main declarations

* `TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductLeftCLM`: the product as a
  continuous linear map in each factor, with `toBundleDistribution_bundleProductRightCLM`,
  `toBundleDistribution_bundleProductLeftCLM` and `bundleProductLeftCLM_apply`.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductLeftCLM`:
  hypocontinuity of the product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set) and §8.2
  (the space `𝓓'_Γ` on a manifold and for vector bundles, through local coordinates and
  trivializations).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 6.1 (hypocontinuity of the product in the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology TensorProduct

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]
  [MeasurableSpace E] [BorelSpace E]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {Γ₁ Γ₂ : Set (CotangentBundle I M)}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [LindelofSpace M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]
  [∀ x, AddCommGroup (V x)] [∀ x, AddCommGroup (W x)]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I] in
/-- Near every point there are cut-off frames of `V` and `W` and a smooth function, equal to `1`
near the point, supported where both cutoffs are `1`. -/
private theorem exists_frameCutoff_eventuallyEq_one (x₀ : M) :
    ∃ (d : FrameCutoff I F V × FrameCutoff I F' W) (ρ : C^∞⟮I, M; ℝ⟯), ρ =ᶠ[𝓝 x₀] 1 ∧
      ∀ x, ρ x ≠ 0 → d.1.cutoff x = 1 ∧ d.2.cutoff x = 1 := by
  obtain ⟨d₁, hd₁⟩ := FrameCutoff.exists_mem_interior (I := I) F V x₀
  obtain ⟨d₂, hd₂⟩ := FrameCutoff.exists_mem_interior (I := I) F' W x₀
  obtain ⟨ρ, hρs, hρ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := I) (n := ∞)
    ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨hd₁, hd₂⟩)
  exact ⟨(d₁, d₂), ρ, hρ1, fun x hx ↦ ⟨interior_subset (hρs (subset_tsupport _ hx)).1,
    interior_subset (hρs (subset_tsupport _ hx)).2⟩⟩

namespace BundleWaveFrontSpace

omit [MeasurableSpace E] [BorelSpace E] [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)]
  [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)] [LindelofSpace M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- Cones without opposite covectors give distributional sections satisfying Hörmander's condition
for the product. -/
theorem noOppositeCovectors_toBundleDistribution
    (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂) (u : BundleWaveFrontSpace F V 𝕜 Γ₁)
    (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    NoOppositeCovectors u.toBundleDistribution v.toBundleDistribution :=
  noOppositeCovectors_iff.2 fun _ _ hu hv ↦ hopp _ (u.waveFrontSet_toBundleDistribution_subset hu)
    (v.waveFrontSet_toBundleDistribution_subset hv)

variable (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)
  (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂)

/-- The product of an element of `𝓓'_{Γ₁}(M; V)` and an element of `𝓓'_{Γ₂}(M; W)`, as an element
of `𝓓'_{Γ₁ + Γ₂}(M; V ⊗ W)`. -/
private def bundleProductMk (u : BundleWaveFrontSpace F V 𝕜 Γ₁)
    (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) 𝕜 (productCone Γ₁ Γ₂) :=
  mk (u.toBundleDistribution.bundleProduct v.toBundleDistribution
      (noOppositeCovectors_toBundleDistribution hopp u v))
    (waveFrontSet_bundleProduct_subset_productCone _ u.waveFrontSet_toBundleDistribution_subset
      v.waveFrontSet_toBundleDistribution_subset)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **The product in a pair of cut-off frames**, on Hörmander's spaces: near every point `x₀` there
are cut-off frames `eᵢ`, `fⱼ` and a smooth function `ρ`, equal to `1` near `x₀`, such that the
contraction of `u v` with `γ`, multiplied by `ρ`, is `∑ᵢⱼ ρ γ(eᵢ ⊗ fⱼ) ⟨u, εⁱ⟩ ⟨v, φʲ⟩`. -/
private theorem exists_smulLeftCLM_contractCLM_bundleProduct
    {γ : ∀ x, V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x}
    (hγ : ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun x ↦ V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x) x (γ x)))
    (x₀ : M) :
    ∃ (d : FrameCutoff I F V × FrameCutoff I F' W) (ρ : C^∞⟮I, M; ℝ⟯), ρ =ᶠ[𝓝 x₀] 1 ∧
      ∀ (u : BundleWaveFrontSpace F V 𝕜 Γ₁) (v : BundleWaveFrontSpace F' W 𝕜 Γ₂),
        ScalarWaveFrontSpace.smulLeftCLM ρ (contractCLM hγ (bundleProductMk hopp u v)) =
          ∑ i, ∑ j, ScalarWaveFrontSpace.smulLeftCLM
            (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j)))
            (ScalarWaveFrontSpace.productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
              (contractCLM (d.2.contMDiff_dualFrame j) v)
              (contractCLM (d.1.contMDiff_dualFrame i) u)) := by
  obtain ⟨d, ρ, hρ1, hρ⟩ := exists_frameCutoff_eventuallyEq_one (I := I) (F := F) (V := V)
    (F' := F') (W := W) x₀
  refine ⟨d, ρ, hρ1, fun u v ↦ BundleTest.ChartWaveFrontSpace.ext ?_⟩
  simp only [BundleTest.ChartWaveFrontSpace.toFunctional_sum,
    ScalarWaveFrontSpace.toFunctional_smulLeftCLM, toFunctional_contractCLM,
    ScalarWaveFrontSpace.toFunctional_productRightCLM, bundleProductMk, toBundleDistribution_mk]
  exact smulLeftDualCLM_mapCLM_bundleProduct _ d hρ hγ

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- **Continuity of the product of distributional sections in the normal topology.** Let `Γ₁` and
`Γ₂` be cones of nonzero covectors of `M`, closed in the complement of the zero section, with no
covector of `Γ₁` opposite to a covector of `Γ₂`. For a fixed `v ∈ 𝓓'_{Γ₂}(M; W)`, the product
`u ↦ u v` of distributional sections (`TauCeti.BundleDistribution.bundleProduct`) is a continuous
linear map from `𝓓'_{Γ₁}(M; V)` to `𝓓'_{Γ₁ + Γ₂}(M; V ⊗ W)`, where `Γ₁ + Γ₂`
(`TauCeti.BundleDistribution.productCone`) consists of the nonzero covectors `ξ + η` at points
`x`, with `ξ` either `0` or a covector of `Γ₁` at `x`, and `η` either `0` or a covector of `Γ₂` at
`x`. -/
def bundleProductRightCLM (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    BundleWaveFrontSpace F V 𝕜 Γ₁ →L[𝕜]
      BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) 𝕜
        (productCone Γ₁ Γ₂) where
  toFun u := bundleProductMk hopp u v
  map_add' u u' := ext (by
    simp only [bundleProductMk, toBundleDistribution_mk, map_add]
    exact bundleProduct_add_left _ _)
  map_smul' a u := ext (by
    simp only [bundleProductMk, toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact bundleProduct_smul_left _ a)
  cont := continuous_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM fun x₀ ↦ by
      obtain ⟨d, ρ, hρ1, hρ⟩ :=
        exists_smulLeftCLM_contractCLM_bundleProduct (𝕜 := 𝕜)
          hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp hγ x₀
      refine ⟨ρ, hρ1, (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
        (ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))) ∘L
          ScalarWaveFrontSpace.productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
            (contractCLM (d.2.contMDiff_dualFrame j) v) ∘L
          contractCLM (d.1.contMDiff_dualFrame i)).continuous).congr fun u ↦ ?_⟩
      exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
@[simp]
theorem toBundleDistribution_bundleProductRightCLM (v : BundleWaveFrontSpace F' W 𝕜 Γ₂)
    (u : BundleWaveFrontSpace F V 𝕜 Γ₁) :
    (bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u).toBundleDistribution =
      u.toBundleDistribution.bundleProduct v.toBundleDistribution
        (noOppositeCovectors_toBundleDistribution hopp u v) :=
  toBundleDistribution_mk _ _

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- **Continuity of the product of distributional sections in the second factor.** Under the
hypotheses of `TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`, for a fixed
`u ∈ 𝓓'_{Γ₁}(M; V)` the product `v ↦ u v` (`TauCeti.BundleDistribution.bundleProduct`) is a
continuous linear map from `𝓓'_{Γ₂}(M; W)` to `𝓓'_{Γ₁ + Γ₂}(M; V ⊗ W)`. -/
def bundleProductLeftCLM (u : BundleWaveFrontSpace F V 𝕜 Γ₁) :
    BundleWaveFrontSpace F' W 𝕜 Γ₂ →L[𝕜]
      BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) 𝕜
        (productCone Γ₁ Γ₂) where
  toFun v := bundleProductMk hopp u v
  map_add' v v' := ext (by
    simp only [bundleProductMk, toBundleDistribution_mk, map_add]
    exact bundleProduct_add_right _ _)
  map_smul' a v := ext (by
    simp only [bundleProductMk, toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact bundleProduct_smul_right _ a)
  cont := continuous_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM fun x₀ ↦ by
      obtain ⟨d, ρ, hρ1, hρ⟩ :=
        exists_smulLeftCLM_contractCLM_bundleProduct (𝕜 := 𝕜)
          hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp hγ x₀
      refine ⟨ρ, hρ1, (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
        (ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))) ∘L
          ScalarWaveFrontSpace.productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
            (contractCLM (d.1.contMDiff_dualFrame i) u) ∘L
          contractCLM (d.2.contMDiff_dualFrame j)).continuous).congr fun v ↦ ?_⟩
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ScalarWaveFrontSpace.productLeftCLM_apply]
      exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
@[simp]
theorem toBundleDistribution_bundleProductLeftCLM (u : BundleWaveFrontSpace F V 𝕜 Γ₁)
    (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    (bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v).toBundleDistribution =
      u.toBundleDistribution.bundleProduct v.toBundleDistribution
        (noOppositeCovectors_toBundleDistribution hopp u v) :=
  toBundleDistribution_mk _ _

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- The two partial maps of the product agree: `bundleProductLeftCLM u v = bundleProductRightCLM v
u`, both being the product `u v`. -/
theorem bundleProductLeftCLM_apply (u : BundleWaveFrontSpace F V 𝕜 Γ₁)
    (v : BundleWaveFrontSpace F' W 𝕜 Γ₂) :
    bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v =
      bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u :=
  (rfl)

/-! ### Hypocontinuity -/

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- **Hypocontinuity of the product of distributional sections, second factor.** Under the
hypotheses of `TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`, the map
`v ↦ (u ↦ u v)` is continuous from `𝓓'_{Γ₂}(M; W)` to the continuous linear maps
`𝓓'_{Γ₁}(M; V) →L[𝕜] 𝓓'_{Γ₁ + Γ₂}(M; V ⊗ W)` with the topology of uniform convergence on bounded
sets: as `v` tends to `0`, `u v` tends to `0` uniformly for `u` in a bounded set of
`𝓓'_{Γ₁}(M; V)`. -/
theorem continuous_bundleProductRightCLM :
    Continuous (bundleProductRightCLM (F := F) (V := V) (F' := F') (W := W) (𝕜 := 𝕜)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) := by
  refine continuous_clm_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_clm_of_forall_continuous_smulLeftCLM fun x₀ ↦ ?_
  obtain ⟨d, ρ, hρ1, hρ⟩ :=
    exists_smulLeftCLM_contractCLM_bundleProduct (𝕜 := 𝕜)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp hγ x₀
  refine ⟨ρ, hρ1, ?_⟩
  -- In the frames, `v ↦ ρ ⟨(· v), γ⟩` is a finite sum of scalar products with the contractions of
  -- `v`, which depend continuously on `v` by hypocontinuity of the scalar product.
  have hterm i j : Continuous fun v : BundleWaveFrontSpace F' W 𝕜 Γ₂ ↦
      ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))) ∘L
        ScalarWaveFrontSpace.productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
          (contractCLM (d.2.contMDiff_dualFrame j) v) ∘L
        contractCLM (d.1.contMDiff_dualFrame i) :=
    (ContinuousLinearMap.postcomp _ _).continuous.comp
      ((ContinuousLinearMap.precomp _ _).continuous.comp
        ((ScalarWaveFrontSpace.continuous_productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp).comp
          (contractCLM (d.2.contMDiff_dualFrame j)).continuous))
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ hterm i j).congr fun v ↦ ?_
  ext1 u
  simp only [_root_.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- **Hypocontinuity of the product of distributional sections, first factor.** Under the
hypotheses of `TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`, the map
`u ↦ (v ↦ u v)` (`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductLeftCLM`) is
continuous from `𝓓'_{Γ₁}(M; V)` to the continuous linear maps
`𝓓'_{Γ₂}(M; W) →L[𝕜] 𝓓'_{Γ₁ + Γ₂}(M; V ⊗ W)` with the topology of uniform convergence on bounded
sets: as `u` tends to `0`, `u v` tends to `0` uniformly for `v` in a bounded set of
`𝓓'_{Γ₂}(M; W)`. Together with
`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`, the product is
hypocontinuous (Brouder, Dang and Hélein, Theorem 6.1). -/
theorem continuous_bundleProductLeftCLM :
    Continuous (bundleProductLeftCLM (F := F) (V := V) (F' := F') (W := W) (𝕜 := 𝕜)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) := by
  refine continuous_clm_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_clm_of_forall_continuous_smulLeftCLM fun x₀ ↦ ?_
  obtain ⟨d, ρ, hρ1, hρ⟩ :=
    exists_smulLeftCLM_contractCLM_bundleProduct (𝕜 := 𝕜)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp hγ x₀
  refine ⟨ρ, hρ1, ?_⟩
  -- In the frames, `u ↦ ρ ⟨(u ·), γ⟩` is a finite sum of scalar products with the contractions of
  -- `u`, which depend continuously on `u` by hypocontinuity of the scalar product.
  have hterm i j : Continuous fun u : BundleWaveFrontSpace F V 𝕜 Γ₁ ↦
      ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))) ∘L
        ScalarWaveFrontSpace.productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
          (contractCLM (d.1.contMDiff_dualFrame i) u) ∘L
        contractCLM (d.2.contMDiff_dualFrame j) :=
    (ContinuousLinearMap.postcomp _ _).continuous.comp
      ((ContinuousLinearMap.precomp _ _).continuous.comp
        ((ScalarWaveFrontSpace.continuous_productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp).comp
          (contractCLM (d.1.contMDiff_dualFrame i)).continuous))
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ hterm i j).congr fun u ↦ ?_
  ext1 v
  simp only [_root_.sum_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans (hρ u v).symm
  exact congrArg (ScalarWaveFrontSpace.smulLeftCLM _)
    (ScalarWaveFrontSpace.productLeftCLM_apply hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp _ _)

end BundleWaveFrontSpace

end TauCeti.BundleDistribution
