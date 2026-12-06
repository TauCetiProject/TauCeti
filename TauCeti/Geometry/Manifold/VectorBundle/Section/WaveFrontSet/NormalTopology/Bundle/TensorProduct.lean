/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Bundle.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pullback

/-!
# Continuity of the external tensor product of distributional sections in the normal topology

Let `M` and `N` be boundaryless Hausdorff `σ`-compact manifolds modelled on finite-dimensional real
inner product spaces, with `M × N` given the Euclidean product model `I.prodWithLp J`, let `V → M`
and `W → N` be smooth real vector bundles of finite rank, and let `Γ₁` and `Γ₂` be cones of nonzero
covectors of `M` and `N`, closed in the complements of the zero sections. For `S ∈ 𝓓'_{Γ₁}(M; V)`
and `T ∈ 𝓓'_{Γ₂}(N; W)`, the wave front set of the external tensor product `S ⊠ T`
(`TauCeti.BundleDistribution.bundleTensorProduct`) lies in the fixed cone `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.tensorCone`,
`TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset_tensorCone`). This file proves
that the external tensor product is separately continuous for the normal topologies of Hörmander's
spaces of distributional sections: for fixed `T`, and for fixed `S`,

`· ⊠ T : 𝓓'_{Γ₁}(M; V) →L[ℝ] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleTensorProductRightCLM`),
`S ⊠ · : 𝓓'_{Γ₂}(N; W) →L[ℝ] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleTensorProductLeftCLM`),

and that it is **hypocontinuous**: the maps `T ↦ (S ↦ S ⊠ T)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleTensorProductRightCLM`) and
`S ↦ (T ↦ S ⊠ T)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleTensorProductLeftCLM`) are
continuous into the spaces of continuous linear maps with the topology of uniform convergence on
bounded sets.

## The argument

The external tensor product is the product `(S ⊗ 1) (1 ⊗ T)` of the pullbacks of `S` and `T`
along the two projections. The pullbacks are continuous for the normal topologies, with values in
the spaces of the pulled-back cones
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundlePullbackCLM`), which lie in the cones
`Γ₁ ⊠ ∅` and `∅ ⊠ Γ₂`
(`TauCeti.BundleDistribution.covectorPullback_fstWithLp_subset_tensorCone`,
`TauCeti.BundleDistribution.covectorPullback_sndWithLp_subset_tensorCone`). These are closed cones
of nonzero covectors (`TauCeti.BundleDistribution.isOpen_diff_tensorCone`) with no covector of the
first opposite to one of the second
(`TauCeti.BundleDistribution.neg_notMem_tensorCone_empty_left_of_mem_tensorCone_empty_right`),
so the product is separately continuous and hypocontinuous on them
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`,
`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductLeftCLM`), with values in
the space of the cone `(Γ₁ ⊠ ∅) + (∅ ⊠ Γ₂)`, which lies in `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.productCone_tensorCone_empty_right_tensorCone_empty_left_subset`).
Composing with continuous linear maps on either side preserves continuity for the topology of
bounded convergence.

## Main declarations

* `TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleTensorProductRightCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleTensorProductLeftCLM`: the external tensor
  product as a continuous linear map in each factor, with
  `toBundleDistribution_bundleTensorProductRightCLM`,
  `toBundleDistribution_bundleTensorProductLeftCLM` and `bundleTensorProductLeftCLM_apply`.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleTensorProductRightCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleTensorProductLeftCLM`:
  hypocontinuity of the external tensor product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product) and §8.2 (the space
  `𝓓'_Γ` on a manifold and for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 4.6 (hypocontinuity of the tensor product in the normal
  topology).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.BundleDistribution.BundleWaveFrontSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}

variable
  (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : N ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)

include hΓ₁ in
/-- The cone `Γ₁ ⊠ ∅` of the pullbacks along the first projection is closed in the complement of
the zero section. -/
private theorem isOpen_diff_tensorCone_empty_right :
    IsOpen (zeroSectionCompl (WithLp 2 (E × E') →L[ℝ] ℝ)
      (fun q : M × N ↦ TangentSpace (I.prodWithLp J) q →L[ℝ] ℝ) \
        tensorCone Γ₁ (∅ : Set (CotangentBundle J N))) :=
  isOpen_diff_tensorCone hΓ₁ (by rw [sdiff_empty]; exact isOpen_zeroSectionCompl _ _)

include hΓ₂ in
/-- The cone `∅ ⊠ Γ₂` of the pullbacks along the second projection is closed in the complement of
the zero section. -/
private theorem isOpen_diff_tensorCone_empty_left :
    IsOpen (zeroSectionCompl (WithLp 2 (E × E') →L[ℝ] ℝ)
      (fun q : M × N ↦ TangentSpace (I.prodWithLp J) q →L[ℝ] ℝ) \
        tensorCone (∅ : Set (CotangentBundle I M)) Γ₂) :=
  isOpen_diff_tensorCone (by rw [sdiff_empty]; exact isOpen_zeroSectionCompl _ _) hΓ₂

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J ∞ N] in
include hcone₁ in
/-- The cone `Γ₁ ⊠ ∅` is a cone. -/
private theorem smul_mem_tensorCone_empty_right :
    ∀ p ∈ tensorCone Γ₁ (∅ : Set (CotangentBundle J N)), ∀ t : ℝ, 0 < t →
      TotalSpace.mk p.proj (t • p.snd) ∈ tensorCone Γ₁ (∅ : Set (CotangentBundle J N)) :=
  fun _ hp _ ht ↦ smul_mem_tensorCone hcone₁ (fun _ h ↦ absurd h (notMem_empty _)) hp ht

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J ∞ N] in
include hcone₂ in
/-- The cone `∅ ⊠ Γ₂` is a cone. -/
private theorem smul_mem_tensorCone_empty_left :
    ∀ p ∈ tensorCone (∅ : Set (CotangentBundle I M)) Γ₂, ∀ t : ℝ, 0 < t →
      TotalSpace.mk p.proj (t • p.snd) ∈ tensorCone (∅ : Set (CotangentBundle I M)) Γ₂ :=
  fun _ hp _ ht ↦ smul_mem_tensorCone (fun _ h ↦ absurd h (notMem_empty _)) hcone₂ hp ht

variable [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

include hΓ₁ hcone₁ hΓ₁0 in
/-- The pullback `S ↦ S ⊗ 1` along the first projection, with values in the space of the cone
`Γ₁ ⊠ ∅`. -/
private def fstPullbackCLM :
    BundleWaveFrontSpace F V Γ₁ →L[ℝ]
      BundleWaveFrontSpace F (ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V)
        (tensorCone Γ₁ (∅ : Set (CotangentBundle J N))) :=
  inclusionCLM (covectorPullback_fstWithLp_subset_tensorCone hΓ₁0) ∘L
    bundlePullbackCLM (f := fstWithLp I M J N) hΓ₁ hcone₁ hΓ₁0
      (comp_mfderiv_fstWithLp_ne_zero hΓ₁0)

include hΓ₂ hcone₂ hΓ₂0 in
/-- The pullback `T ↦ 1 ⊗ T` along the second projection, with values in the space of the cone
`∅ ⊠ Γ₂`. -/
private def sndPullbackCLM :
    BundleWaveFrontSpace F' W Γ₂ →L[ℝ]
      BundleWaveFrontSpace F' (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W)
        (tensorCone (∅ : Set (CotangentBundle I M)) Γ₂) :=
  inclusionCLM (covectorPullback_sndWithLp_subset_tensorCone hΓ₂0) ∘L
    bundlePullbackCLM (f := sndWithLp I M J N) hΓ₂ hcone₂ hΓ₂0
      (comp_mfderiv_sndWithLp_ne_zero hΓ₂0)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Continuity of the external tensor product in the normal topology.** Let `Γ₁` and `Γ₂` be
cones of nonzero covectors of `M` and `N`, closed in the complements of the zero sections. For a
fixed `v ∈ 𝓓'_{Γ₂}(N; W)`, the external tensor product `u ↦ u ⊠ v` of distributional sections
(`TauCeti.BundleDistribution.bundleTensorProduct`) is a continuous linear map from `𝓓'_{Γ₁}(M; V)`
to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`, where `Γ₁ ⊠ Γ₂` (`TauCeti.BundleDistribution.tensorCone`)
consists of the nonzero covectors `ζ` at points `(x, y)` whose restriction to `T_x M` is `0` or a
covector of `Γ₁` at `x`, and whose restriction to `T_y N` is `0` or a covector of `Γ₂` at `y`
(Brouder, Dang and Hélein, Theorem 4.6, for distributional sections of vector bundles). -/
def bundleTensorProductRightCLM (v : BundleWaveFrontSpace F' W Γ₂) :
    BundleWaveFrontSpace F V Γ₁ →L[ℝ]
      BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) (tensorCone Γ₁ Γ₂) :=
  inclusionCLM productCone_tensorCone_empty_right_tensorCone_empty_left_subset ∘L
    bundleProductRightCLM (isOpen_diff_tensorCone_empty_right hΓ₁)
      (smul_mem_tensorCone_empty_right hcone₁) (fun _ hp ↦ ne_zero_of_mem_tensorCone hp)
      (isOpen_diff_tensorCone_empty_left hΓ₂) (smul_mem_tensorCone_empty_left hcone₂)
      (fun _ hp ↦ ne_zero_of_mem_tensorCone hp)
      (fun _ hp ↦ neg_notMem_tensorCone_empty_left_of_mem_tensorCone_empty_right hp)
      (sndPullbackCLM hΓ₂ hcone₂ hΓ₂0 v) ∘L
    fstPullbackCLM hΓ₁ hcone₁ hΓ₁0

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toBundleDistribution_bundleTensorProductRightCLM (v : BundleWaveFrontSpace F' W Γ₂)
    (u : BundleWaveFrontSpace F V Γ₁) :
    (bundleTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u).toBundleDistribution =
      u.toBundleDistribution.bundleTensorProduct v.toBundleDistribution := by
  rw [bundleTensorProductRightCLM, ContinuousLinearMap.comp_apply,
    toBundleDistribution_inclusionCLM]
  refine (toBundleDistribution_bundleProductRightCLM _ _ _ _ _ _ _ _ _).trans ?_
  -- `S ⊠ T` is by definition the product of the pullbacks along the projections.
  rw [bundleTensorProduct_def]
  congr 1
  · exact (toBundleDistribution_inclusionCLM _ _).trans
      (toBundleDistribution_bundlePullbackCLM (f := fstWithLp I M J N) hΓ₁ hcone₁ hΓ₁0 _ u)
  · exact (toBundleDistribution_inclusionCLM _ _).trans
      (toBundleDistribution_bundlePullbackCLM (f := sndWithLp I M J N) hΓ₂ hcone₂ hΓ₂0 _ v)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Continuity of the external tensor product in the second factor.** Under the hypotheses of
`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleTensorProductRightCLM`, for a fixed
`u ∈ 𝓓'_{Γ₁}(M; V)` the external tensor product `v ↦ u ⊠ v`
(`TauCeti.BundleDistribution.bundleTensorProduct`) is a continuous linear map from
`𝓓'_{Γ₂}(N; W)` to `𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)`. -/
def bundleTensorProductLeftCLM (u : BundleWaveFrontSpace F V Γ₁) :
    BundleWaveFrontSpace F' W Γ₂ →L[ℝ]
      BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) (tensorCone Γ₁ Γ₂) :=
  inclusionCLM productCone_tensorCone_empty_right_tensorCone_empty_left_subset ∘L
    bundleProductLeftCLM (isOpen_diff_tensorCone_empty_right hΓ₁)
      (smul_mem_tensorCone_empty_right hcone₁) (fun _ hp ↦ ne_zero_of_mem_tensorCone hp)
      (isOpen_diff_tensorCone_empty_left hΓ₂) (smul_mem_tensorCone_empty_left hcone₂)
      (fun _ hp ↦ ne_zero_of_mem_tensorCone hp)
      (fun _ hp ↦ neg_notMem_tensorCone_empty_left_of_mem_tensorCone_empty_right hp)
      (fstPullbackCLM hΓ₁ hcone₁ hΓ₁0 u) ∘L
    sndPullbackCLM hΓ₂ hcone₂ hΓ₂0

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toBundleDistribution_bundleTensorProductLeftCLM (u : BundleWaveFrontSpace F V Γ₁)
    (v : BundleWaveFrontSpace F' W Γ₂) :
    (bundleTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v).toBundleDistribution =
      u.toBundleDistribution.bundleTensorProduct v.toBundleDistribution := by
  rw [bundleTensorProductLeftCLM, ContinuousLinearMap.comp_apply,
    toBundleDistribution_inclusionCLM]
  refine (toBundleDistribution_bundleProductLeftCLM _ _ _ _ _ _ _ _ _).trans ?_
  -- `S ⊠ T` is by definition the product of the pullbacks along the projections.
  rw [bundleTensorProduct_def]
  congr 1
  · exact (toBundleDistribution_inclusionCLM _ _).trans
      (toBundleDistribution_bundlePullbackCLM (f := fstWithLp I M J N) hΓ₁ hcone₁ hΓ₁0 _ u)
  · exact (toBundleDistribution_inclusionCLM _ _).trans
      (toBundleDistribution_bundlePullbackCLM (f := sndWithLp I M J N) hΓ₂ hcone₂ hΓ₂0 _ v)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- The two partial maps of the external tensor product agree:
`bundleTensorProductLeftCLM u v = bundleTensorProductRightCLM v u`, both being `u ⊠ v`. -/
theorem bundleTensorProductLeftCLM_apply (u : BundleWaveFrontSpace F V Γ₁)
    (v : BundleWaveFrontSpace F' W Γ₂) :
    bundleTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v =
      bundleTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u :=
  ext (by simp)

/-! ### Hypocontinuity -/

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Hypocontinuity of the external tensor product, second factor.** Under the hypotheses of
`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleTensorProductRightCLM`, the map
`v ↦ (u ↦ u ⊠ v)` is continuous from `𝓓'_{Γ₂}(N; W)` to the continuous linear maps
`𝓓'_{Γ₁}(M; V) →L[ℝ] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)` with the topology of uniform convergence on
bounded sets: as `v` tends to `0`, `u ⊠ v` tends to `0` uniformly for `u` in a bounded set of
`𝓓'_{Γ₁}(M; V)`. -/
theorem continuous_bundleTensorProductRightCLM :
    Continuous (bundleTensorProductRightCLM (F := F) (V := V) (F' := F') (W := W)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) :=
  -- The map is `v ↦ ι ∘ ((1 ⊗ v) ·) ∘ π₁^*`, the hypocontinuous product with the continuous
  -- pullback of `v`, composed on both sides with fixed continuous linear maps.
  (ContinuousLinearMap.postcomp _
      (inclusionCLM
        productCone_tensorCone_empty_right_tensorCone_empty_left_subset)).continuous.comp
    ((ContinuousLinearMap.precomp _ (fstPullbackCLM hΓ₁ hcone₁ hΓ₁0)).continuous.comp
      ((continuous_bundleProductRightCLM (F := F) (F' := F')
          (V := ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V)
          (W := ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W)
          (isOpen_diff_tensorCone_empty_right hΓ₁) (smul_mem_tensorCone_empty_right hcone₁)
          (fun _ hp ↦ ne_zero_of_mem_tensorCone hp) (isOpen_diff_tensorCone_empty_left hΓ₂)
          (smul_mem_tensorCone_empty_left hcone₂) (fun _ hp ↦ ne_zero_of_mem_tensorCone hp)
          (fun _ hp ↦ neg_notMem_tensorCone_empty_left_of_mem_tensorCone_empty_right hp)).comp
        (sndPullbackCLM hΓ₂ hcone₂ hΓ₂0).continuous))

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- **Hypocontinuity of the external tensor product, first factor.** Under the hypotheses of
`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleTensorProductRightCLM`, the map
`u ↦ (v ↦ u ⊠ v)` (`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleTensorProductLeftCLM`)
is continuous from `𝓓'_{Γ₁}(M; V)` to the continuous linear maps
`𝓓'_{Γ₂}(N; W) →L[ℝ] 𝓓'_{Γ₁ ⊠ Γ₂}(M × N; V ⊠ W)` with the topology of uniform convergence on
bounded sets. Together with
`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleTensorProductRightCLM`, the
external tensor product is hypocontinuous (Brouder, Dang and Hélein, Theorem 4.6). -/
theorem continuous_bundleTensorProductLeftCLM :
    Continuous (bundleTensorProductLeftCLM (F := F) (V := V) (F' := F') (W := W)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) :=
  -- The map is `u ↦ ι ∘ ((u ⊗ 1) ·) ∘ π₂^*`, as for the second factor.
  (ContinuousLinearMap.postcomp _
      (inclusionCLM
        productCone_tensorCone_empty_right_tensorCone_empty_left_subset)).continuous.comp
    ((ContinuousLinearMap.precomp _ (sndPullbackCLM hΓ₂ hcone₂ hΓ₂0)).continuous.comp
      ((continuous_bundleProductLeftCLM (F := F) (F' := F')
          (V := ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V)
          (W := ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W)
          (isOpen_diff_tensorCone_empty_right hΓ₁) (smul_mem_tensorCone_empty_right hcone₁)
          (fun _ hp ↦ ne_zero_of_mem_tensorCone hp) (isOpen_diff_tensorCone_empty_left hΓ₂)
          (smul_mem_tensorCone_empty_left hcone₂) (fun _ hp ↦ ne_zero_of_mem_tensorCone hp)
          (fun _ hp ↦ neg_notMem_tensorCone_empty_left_of_mem_tensorCone_empty_right hp)).comp
        (fstPullbackCLM hΓ₁ hcone₁ hΓ₁0).continuous))

end TauCeti.BundleDistribution.BundleWaveFrontSpace
