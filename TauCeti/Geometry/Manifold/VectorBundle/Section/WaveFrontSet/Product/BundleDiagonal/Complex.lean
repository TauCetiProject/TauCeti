/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.BundleDiagonal

/-!
# The product of distributional sections of complex bundles as a pullback along the diagonal

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
let `V` and `W` be smooth complex vector bundles of finite rank over `M`, and let `S` and `T` be
distributional sections of `V` and `W`. Let `S_ℂ` and `T_ℂ` be their complex-linear extensions
(`TauCeti.BundleDistribution.extendComplexCLM`), and suppose that they have no opposite covectors:
if `(x, ξ) ∈ WF(S_ℂ)` then `(x, -ξ) ∉ WF(T_ℂ)`. The product `S T`
(`TauCeti.BundleDistribution.bundleProductComplex`), a distributional section of `V ⊗_ℂ W`, is the
pullback of the complex external tensor product `S ⊠_ℂ T`
(`TauCeti.BundleDistribution.externalTensorProductComplex`), a distributional section over `M × M`
of the bundle with fibre `V x ⊗[ℂ] W y`, along the diagonal `Δ : x ↦ (x, x)`
(`TauCeti.diagonalWithLp`):

`Δ^* (S ⊠_ℂ T) = S T`.

The two sides are compared through the identification of the fibres
`(Δ*(V ⊠_ℂ W))_x = V x ⊗[ℂ] W x` (`TauCeti.ExternalTensor.diagonalEquiv`). For real bundles this
is `mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct`, of
`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.BundleDiagonal`.

**The pullback exists.** The hypothesis concerns the wave front sets of `S_ℂ` and `T_ℂ`, which are
in general smaller than those of `S` and `T`, so the tensor cone of `WF(S)` and `WF(T)` may meet
the normal set of the diagonal. The tensor cone of `WF(S_ℂ)` and `WF(T_ℂ)` does not, and it
contains the wave front set of `(S ⊠_ℂ T)_ℂ`
(`TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_externalTensorProductComplex_subset`).
The wave front set of `S ⊠_ℂ T` is the union of that set and its reflection under `ζ ↦ -ζ`
(`TauCeti.BundleDistribution.waveFrontSet_eq_waveFrontSet_extendComplexCLM_union`), and the normal
set of the diagonal is symmetric.

**The identity.** It is enough to compare complex-linear extensions. Pulling back along the
diagonal commutes with `u ↦ u_ℂ`, and for the quotient map `q : v ⊗ w ↦ v ⊗ w` from the real to the
complex tensor product, `(S ⊠_ℂ T)_ℂ = ½ q (S_ℂ ⊠ T_ℂ)`
(`TauCeti.BundleDistribution.extendComplexCLM_externalTensorProductComplex`) and
`(S T)_ℂ = ½ q (S_ℂ T_ℂ)` (`TauCeti.BundleDistribution.extendComplexCLM_bundleProductComplex`).
Hence

`(Δ^* (S ⊠_ℂ T))_ℂ = Δ^* (½ q (S_ℂ ⊠ T_ℂ)) = ½ q (Δ^* (S_ℂ ⊠ T_ℂ)) = ½ q (S_ℂ T_ℂ) = (S T)_ℂ`,

by the theorem for real bundles and the complex-valued distributional sections `S_ℂ` and `T_ℂ`.

## Main declarations

All in the namespace `TauCeti.BundleDistribution`.

* `NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProductComplex`: the
  complex external tensor product can be pulled back along the diagonal.
* `mapCLM_bundlePullback_diagonalWithLp_externalTensorProductComplex_eq_bundleProductComplex`: the
  product is the pullback of the complex external tensor product along the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions as a pullback of their tensor
  product) and §6.3 (distributions on manifolds, with values in complex vector bundles).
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
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W I]
  {S : BundleDistribution I M F V} {T : BundleDistribution I M F' W}

/-- **The complex external tensor product can be pulled back along the diagonal.** If the
complex-linear extensions of the distributional sections `S` of `V` and `T` of `W` have no opposite
covectors, then no covector `ζ` of the wave front set of `S ⊠_ℂ T` at a point `(x, x)` of the
diagonal satisfies `ζ ∘ D Δ(x) = 0`. -/
theorem NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProductComplex
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T)) :
    ∀ p ∈ BundleTest.waveFrontSet (I.prodWithLp I) (S.externalTensorProductComplex T), ∀ x,
      diagonalWithLp I M x = p.proj →
        p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0 := by
  -- `WF((S ⊠_ℂ T)_ℂ)` lies in the tensor cone of `WF(S_ℂ)` and `WF(T_ℂ)`.
  have key : ∀ p ∈ BundleTest.waveFrontSet (I.prodWithLp I)
      (extendComplexCLM (S.externalTensorProductComplex T)), ∀ x,
      diagonalWithLp I M x = p.proj →
        p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0 := fun p hp ↦
    comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone (noOppositeCovectors_iff.1 h) p
      (waveFrontSet_extendComplexCLM_externalTensorProductComplex_subset S T hp)
  -- `WF(S ⊠_ℂ T)` is its union with its reflection, and `ζ ∘ D Δ(x) = 0` when `-ζ ∘ D Δ(x) = 0`.
  intro p hp x hx
  rw [waveFrontSet_eq_waveFrontSet_extendComplexCLM_union] at hp
  obtain hp | hp := hp
  · exact key p hp x hx
  · exact fun h0 ↦ key _ hp x hx ((ContinuousLinearMap.neg_comp _ _).trans (neg_eq_zero.2 h0))

variable [∀ x, TopologicalSpace (V x ⊗[ℂ] W x)] [∀ x, IsModuleTopology ℂ (V x ⊗[ℂ] W x)]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] in
/-- Pulling back along the diagonal and reading the result in `V ⊗_ℂ W` commutes with the
complex-linear extension: `(Δ^* u)_ℂ = Δ^* (u_ℂ)`. -/
private theorem extendComplexCLM_mapCLM_bundlePullback_diagonalWithLp
    {u : BundleDistribution (I.prodWithLp I) (M × M) (ProjectiveTensor ℂ F F')
      (ExternalTensor ℂ V W)}
    (hu : ∀ p ∈ BundleTest.waveFrontSet (I.prodWithLp I) u, ∀ x,
      diagonalWithLp I M x = p.proj →
        p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0) :
    extendComplexCLM (mapCLM (ExternalTensor.contMDiff_diagonalEquiv (R := ℂ))
        (u.bundlePullback (diagonalWithLp I M) hu)) =
      mapCLM (ExternalTensor.contMDiff_diagonalEquiv (R := ℂ))
        (bundlePullback (diagonalWithLp I M) (extendComplexCLM u)
          fun p hp ↦ hu p (waveFrontSet_extendComplexCLM_subset u hp)) := by
  have hu' := fun p hp ↦ hu p ((BundleTest.waveFrontSet_algebraMap_postcomp (𝕜' := ℂ) u).subset hp)
  have hI := contMDiff_fiberSMulCLM (I := I.prodWithLp I) (n := ∞) (ProjectiveTensor ℂ F F')
    (ExternalTensor ℂ V W) Complex.I
  -- Expand `u_ℂ = u - i (i u)` and pull the outer `i`, acting on the values, and the inner `i`,
  -- acting on the fibres, out of the pullback.
  simp only [extendComplexCLM_eq_add_smul_mapCLM]
  rw [bundlePullback_add _ hu' fun p hp ↦ hu' p
      (waveFrontSet_mapCLM_subset hI _ (BundleTest.waveFrontSet_smul_subset _ _ hp)),
    bundlePullback_smul _ _ fun p hp ↦ hu' p (waveFrontSet_mapCLM_subset hI _ hp),
    bundlePullback_mapCLM _ hI hu', bundlePullback_algebraMap_postcomp _ hu,
    ← mapCLM_postcomp, map_add, mapCLM_smul]
  congr 2
  refine (mapCLM_comp _ _ _).trans <| (mapCLM_congr _ _ (fun x ↦ ?_) _).trans
    (mapCLM_comp _ _ _).symm
  refine ContinuousLinearMap.ext fun z ↦ ?_
  -- Both sides are `i z`, since the identification of the fibres keeps every vector.
  rw [ContinuousLinearMap.comp_apply, fiberSMulCLM_apply]
  -- The composite on the right passes through `(V ⊠_ℂ W) (Δ x)`, which is the fibre
  -- `Δ*(V ⊠_ℂ W) x` only by definition, so neither `ContinuousLinearMap.comp_apply` nor
  -- `ExternalTensor.diagonalEquiv_apply` can be rewritten there. Restate the goal with the
  -- composite applied, and use the second lemma as a term.
  change Complex.I • ExternalTensor.diagonalEquiv I ℂ V W x z =
    ExternalTensor.diagonalEquiv I ℂ V W x (fiberSMulCLM (ProjectiveTensor ℂ F F')
      (ExternalTensor ℂ V W) Complex.I (diagonalWithLp I M x) z)
  rw [ExternalTensor.diagonalEquiv_apply]
  exact ((ExternalTensor.diagonalEquiv_apply I ℂ V W x _).trans
    (fiberSMulCLM_apply (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) Complex.I
      (diagonalWithLp I M x) z)).symm

variable [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]

/-- **The product is the pullback of the complex external tensor product along the diagonal**
(Hörmander I, Theorem 8.2.10, for distributional sections of complex vector bundles). If the
complex-linear extensions of the distributional sections `S` of `V` and `T` of `W` have no opposite
covectors, then `S ⊠_ℂ T` has a pullback along the diagonal `Δ : M → M × M`, a distributional
section of `Δ*(V ⊠_ℂ W)`, and read in `V ⊗_ℂ W` through the identification
`(Δ*(V ⊠_ℂ W))_x = V x ⊗[ℂ] W x` (`TauCeti.ExternalTensor.diagonalEquiv`) it is the product:

`Δ^* (S ⊠_ℂ T) = S T`. -/
theorem mapCLM_bundlePullback_diagonalWithLp_externalTensorProductComplex_eq_bundleProductComplex
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T)) :
    mapCLM (ExternalTensor.contMDiff_diagonalEquiv (R := ℂ))
        ((S.externalTensorProductComplex T).bundlePullback (diagonalWithLp I M)
          h.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProductComplex) =
      S.bundleProductComplex T h := by
  have hu := h.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProductComplex
  have hST := h.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct
  refine extendComplexCLM_injective ?_
  rw [extendComplexCLM_bundleProductComplex,
    ← mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct h]
  refine (extendComplexCLM_mapCLM_bundlePullback_diagonalWithLp hu).trans ?_
  -- `(S ⊠_ℂ T)_ℂ = ½ q (S_ℂ ⊠ T_ℂ)`; pull `½` and the quotient map `q` out of the pullback.
  simp only [extendComplexCLM_externalTensorProductComplex]
  have hq := contMDiff_externalTensorToComplexCLM (I := I.prodWithLp I) (n := ∞) (F := F) (F' := F')
    (V := V) (W := W)
  rw [bundlePullback_smul (T := mapCLM hq _) (diagonalWithLp I M) (2⁻¹ : ℂ)
    (fun p hp ↦ hST p (waveFrontSet_mapCLM_subset hq _ hp)), mapCLM_smul,
    bundlePullback_mapCLM _ hq hST]
  congr 1
  refine (mapCLM_comp _ _ _).trans <| (mapCLM_congr _ _ (fun x ↦ ?_) _).trans
    (mapCLM_comp _ _ _).symm
  -- Both bundle maps send `v ⊗ w` over `ℝ` to `v ⊗ w` over `ℂ`. They are compared as linear maps,
  -- since their domains carry different (equal) module topology instances. The fibres of `V ⊠ W`
  -- over `Δ x = (x, x)` are the tensor products `V x ⊗ W x` by definition.
  have key : ((externalTensorToComplexCLM V W (diagonalWithLp I M x) :
        ExternalTensor ℝ V W (diagonalWithLp I M x) →L[ℝ] _) :
        ExternalTensor ℝ V W (diagonalWithLp I M x) →ₗ[ℝ]
          ExternalTensor ℂ V W (diagonalWithLp I M x)) =
      (tensorToComplexCLM (V x) (W x) : V x ⊗[ℝ] W x →ₗ[ℝ] V x ⊗[ℂ] W x) :=
    TensorProduct.ext' fun v w ↦ (externalTensorToComplexCLM_tmul (diagonalWithLp I M x) v w).trans
      (tensorToComplexCLM_tmul (A := V x) (B := W x) v w).symm
  refine ContinuousLinearMap.ext fun z ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  -- The composite on the left passes through `(V ⊠_ℂ W) (Δ x)`, which is the fibre
  -- `Δ*(V ⊠_ℂ W) x` only by definition, so it cannot be rewritten, as in
  -- `extendComplexCLM_mapCLM_bundlePullback_diagonalWithLp`. Restate the goal with it applied.
  change ExternalTensor.diagonalEquiv I ℂ V W x
      (externalTensorToComplexCLM V W (diagonalWithLp I M x) z) =
    tensorToComplexCLM (V x) (W x) (ExternalTensor.diagonalEquiv I ℝ V W x z)
  rw [ExternalTensor.diagonalEquiv_apply]
  exact (ExternalTensor.diagonalEquiv_apply I ℂ V W x _).trans (LinearMap.congr_fun key z)

end TauCeti.BundleDistribution
