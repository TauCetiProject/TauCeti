/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Diagonal
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundlePullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ExternalTensor.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.Diagonal

/-!
# The product of distributional sections as a pullback along the diagonal

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
and let `S` and `T` be distributional sections of smooth real vector bundles `V` and `W` of finite
rank over `M`, with no opposite covectors: if `(x, ξ) ∈ WF(S)` then `(x, -ξ) ∉ WF(T)`
(`TauCeti.BundleDistribution.NoOppositeCovectors`). Their product `S T`
(`TauCeti.BundleDistribution.bundleProduct`), a distributional section of `V ⊗ W`, is the pullback
along the diagonal `Δ : x ↦ (x, x)` (`TauCeti.diagonalWithLp`) of their external tensor product
`S ⊠ T` (`TauCeti.BundleDistribution.externalTensorProduct`), a distributional section of
`V ⊠ W` over `M × M`:

`S T = Δ^* (S ⊠ T)`

(`TauCeti.BundleDistribution.mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct`).
The pullback `Δ^* (S ⊠ T)` (`TauCeti.BundleDistribution.bundlePullback`) is a distributional section
of `Δ*(V ⊠ W)`, whose fibre over `x` is `V x ⊗ W x`, and it is read as a distributional section of
`V ⊗ W` through the identification of the fibres (`TauCeti.ExternalTensor.diagonalEquiv`). This is
how Hörmander defines the product of distributions (Hörmander I, Theorem 8.2.10), here for
distributional sections of vector bundles; the scalar case is
`TauCeti.BundleDistribution.pullback_diagonalWithLp_tensorProduct_eq_product`.

The pullback exists because the wave front set of `S ⊠ T` lies in the tensor cone of those of `S`
and `T` (`TauCeti.BundleDistribution.waveFrontSet_externalTensorProduct_subset`), which misses the
normal set of the diagonal when `S` and `T` have no opposite covectors
(`TauCeti.BundleDistribution.comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone`).

Both sides are distributional sections of `V ⊗ W`, so it suffices to compare their contractions with
the tensor products `α ⊗ β` of smooth covector fields of `V` and `W`
(`TauCeti.BundleDistribution.eq_bundleProduct_iff`). On `Δ^* (S ⊠ T)`, the contraction with
`α ⊗ β` is the contraction with the pullback of the covector field `α ⊠ β` of `V ⊠ W`, so it is the
scalar pullback `Δ^* ⟨S ⊠ T, α ⊠ β⟩ = Δ^* (⟨S, α⟩ ⊗ ⟨T, β⟩)`
(`TauCeti.BundleDistribution.mapCLM_bundlePullback`,
`TauCeti.BundleDistribution.mapCLM_externalTensorCovector_externalTensorProduct`). By the scalar
case this is the product `⟨S, α⟩ ⟨T, β⟩`, which is the contraction of `S T` with `α ⊗ β`.

## Main declarations

* `NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct`:
  the external tensor product of distributional sections with no opposite covectors can be pulled
  back along the diagonal.
* `TauCeti.BundleDistribution.mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct`:
  the product is the pullback of the external tensor product along the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions as a pullback of their tensor
  product) and §6.3 (distributions on manifolds, with values in vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 6.1.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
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
  [MeasurableSpace E] [BorelSpace E]
  {S : BundleDistribution I M F V} {T : BundleDistribution I M F' W}

/-- **The external tensor product can be pulled back along the diagonal.** If `S` and `T` have no
opposite covectors, then no covector `ζ` of the wave front set of `S ⊠ T` at a point `(x, x)` of the
diagonal satisfies `ζ ∘ D Δ(x) = 0`: the wave front set of `S ⊠ T` misses the normal set of the
diagonal `Δ`. -/
theorem NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct
    (h : NoOppositeCovectors S T) :
    ∀ p ∈ BundleTest.waveFrontSet (I.prodWithLp I) (S.externalTensorProduct T), ∀ x,
      diagonalWithLp I M x = p.proj →
        p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0 :=
  fun _ hp _ hx ↦ comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone
    (noOppositeCovectors_iff.1 h) (waveFrontSet_externalTensorProduct_subset S T hp) hx

variable [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]

/-- **The product is the pullback of the external tensor product along the diagonal**
(Hörmander I, Theorem 8.2.10, for distributional sections of vector bundles). If the distributional
sections `S` of `V` and `T` of `W` have no opposite covectors, then `S ⊠ T` has a pullback along the
diagonal `Δ : M → M × M`
(`NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct`),
and, read in `V ⊗ W` through the identification `Δ*(V ⊠ W) ≅ V ⊗ W`
(`TauCeti.ExternalTensor.diagonalEquiv`),

`Δ^* (S ⊠ T) = S T`. -/
theorem mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct
    (h : NoOppositeCovectors S T) :
    mapCLM ExternalTensor.contMDiff_diagonalEquiv
        ((S.externalTensorProduct T).bundlePullback (diagonalWithLp I M)
          h.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct) =
      S.bundleProduct T h := by
  refine (eq_bundleProduct_iff h).2 fun α β hα hβ ↦ ?_
  -- The contraction with `α ⊗ β` of the identification is the pullback of `α ⊠ β`.
  rw [mapCLM_comp]
  refine (mapCLM_congr
    (V := (ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor ℝ V W))
    (W := Trivial M ℝ) _ (Pullback.contMDiff_dual_comp (diagonalWithLp I M)
      (contMDiff_externalTensorCovector hα hβ)) (fun x ↦ ?_) _).trans ?_
  · -- Both covector fields send a pure tensor `v ⊗ w` to `α v * β w`.
    refine ContinuousLinearMap.coe_injective
      (TensorProduct.ext' (R := ℝ) (M := V x) (N := W x) fun v w ↦ ?_)
    exact (congrArg (bundleTensorCovector α β x)
      (ExternalTensor.diagonalEquiv_apply (I := I) x (v ⊗ₜ[ℝ] w))).trans
      ((bundleTensorCovector_tmul α β x v w).trans
        (externalTensorCovector_tmul α β (x, x) v w).symm)
  -- The contraction of `S ⊠ T` with `α ⊠ β` is `⟨S, α⟩ ⊗ ⟨T, β⟩`, whose pullback along the
  -- diagonal is the product of `⟨S, α⟩` and `⟨T, β⟩`.
  rw [mapCLM_bundlePullback (hε := contMDiff_externalTensorCovector hα hβ)]
  exact (pullback_congr (mapCLM_externalTensorCovector_externalTensorProduct hα hβ) _
    (h.mapCLM_mapCLM hα hβ).comp_mfderiv_diagonalWithLp_ne_zero).trans
    (pullback_diagonalWithLp_tensorProduct_eq_product (h.mapCLM_mapCLM hα hβ))

end TauCeti.BundleDistribution
