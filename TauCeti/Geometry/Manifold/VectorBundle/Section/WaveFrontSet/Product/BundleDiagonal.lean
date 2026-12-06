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
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.Diagonal

/-!
# The product of distributional sections as a pullback along the diagonal

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
let `V` and `W` be smooth real vector bundles of finite rank over `M`, and let `S` and `T` be
distributional sections of `V` and `W` with no opposite covectors: if `(x, ξ) ∈ WF(S)` then
`(x, -ξ) ∉ WF(T)`. Their product `S T`
(`TauCeti.BundleDistribution.bundleProduct`), a distributional section of `V ⊗ W`, is the pullback
of their external tensor product `S ⊠ T` (`TauCeti.BundleDistribution.externalTensorProduct`), a
distributional section of `V ⊠ W` over `M × M`, along the diagonal `Δ : x ↦ (x, x)`
(`TauCeti.diagonalWithLp`):

`Δ^* (S ⊠ T) = S T`

(`BundleDistribution.mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct`).
Here `Δ^* (S ⊠ T)` (`TauCeti.BundleDistribution.bundlePullback`) is a distributional section of
`Δ*(V ⊠ W)`, read in `V ⊗ W` through the identification of the fibres
`(Δ*(V ⊠ W))_x = V x ⊗ W x` (`TauCeti.ExternalTensor.diagonalEquiv`). This is Hörmander's
definition of the product of distributions (Hörmander I, Theorem 8.2.10) for distributional
sections of vector bundles; the scalar case is
`TauCeti.BundleDistribution.pullback_diagonalWithLp_tensorProduct_eq_product`.

**The pullback exists.** The wave front set of `S ⊠ T` lies in the tensor cone `WF(S) ⊠ WF(T)`
(`TauCeti.BundleDistribution.waveFrontSet_externalTensorProduct_subset`), and the tensor cone of
two sets of covectors with no opposite covectors misses the normal set of the diagonal
(`TauCeti.BundleDistribution.comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone`): the
derivative of the diagonal is `v ↦ (v, v)` (`TauCeti.mfderiv_diagonalWithLp_apply`), so a
covector `ζ` at `(x, x)` with `ζ ∘ D Δ(x) = 0` has opposite restrictions `ζ ∘ ι₂ = -(ζ ∘ ι₁)` to
the two factors, both nonzero since `ζ` is.

**The identity.** The product is characterized by its contractions with the tensor products
`α ⊗ β` of smooth covector fields of `V` and `W`
(`TauCeti.BundleDistribution.eq_bundleProduct_iff`). Contracting `Δ^* (S ⊠ T)` with `α ⊗ β` is
contracting it with the pullback `Δ^* (α ⊠ β)` of their external tensor product, and contraction
commutes with pullback (`TauCeti.BundleDistribution.mapCLM_bundlePullback`) and with the external
tensor product (`TauCeti.BundleDistribution.mapCLM_externalTensorCovector_externalTensorProduct`):

`⟨Δ^* (S ⊠ T), α ⊗ β⟩ = Δ^* ⟨S ⊠ T, α ⊠ β⟩ = Δ^* (⟨S, α⟩ ⊗ ⟨T, β⟩) = ⟨S, α⟩ ⟨T, β⟩`,

the last step being the scalar theorem for the contractions, which again have no opposite
covectors.

## Main declarations

All in the namespace `TauCeti.BundleDistribution`.

* `comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone`: the tensor cone of two sets of
  covectors with no opposite covectors misses the normal set of the diagonal.
* `NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct`: the
  external tensor product of distributional sections with no opposite covectors can be pulled back
  along the diagonal.
* `mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct`: the product is
  the pullback of the external tensor product along the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions as a pullback of their tensor
  product) and §6.3 (distributions on manifolds, with values in vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 6.1.
-/

public section

noncomputable section

open Bundle Set WithLp
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

namespace BundleDistribution

/-! ### The tensor cone over the diagonal -/

section Cone

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Γ₁ Γ₂ : Set (CotangentBundle I M)}

/-- **The tensor cone meets the normal set of the diagonal only at opposite covectors.** Let
`Γ₁` and `Γ₂` be sets of covectors of `M` with no opposite covectors: if `(x, ξ) ∈ Γ₁` then
`(x, -ξ) ∉ Γ₂`. Then no covector `ζ` of the tensor cone `Γ₁ ⊠ Γ₂` at a point `(x, x)` of the
diagonal satisfies `ζ ∘ D Δ(x) = 0`. Indeed `ζ ∘ D Δ(x)` is the sum `ζ ∘ ι₁ + ζ ∘ ι₂` of the
restrictions of `ζ` to the two factors, so it vanishes only if `ζ ∘ ι₂ = -(ζ ∘ ι₁)`, and then both
restrictions are nonzero since `ζ` is. -/
theorem comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone
    (h : ∀ x (ξ : TangentSpace I x →L[ℝ] ℝ), TotalSpace.mk x ξ ∈ Γ₁ →
      TotalSpace.mk x (-ξ) ∉ Γ₂) :
    ∀ p ∈ tensorCone Γ₁ Γ₂, ∀ x, diagonalWithLp I M x = p.proj →
      p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0 := by
  rintro ⟨q, ζ⟩ hp x rfl hζ
  obtain ⟨hζ0, h₁, h₂⟩ := mem_tensorCone.1 hp
  -- `ζ` is a linear form on `WithLp 2 (E × E)`, the tangent space at `(x, x)` for the Euclidean
  -- product model; `ζ'` is `ζ` with this domain.
  let ζ' : WithLp 2 (E × E) →L[ℝ] ℝ := ζ
  have hsplit (a b : E) : ζ' (toLp 2 (a, b)) = ζ' (inlL2 ℝ E E a) + ζ' (inrL2 ℝ E E b) := by
    rw [inlL2_apply, inrL2_apply, ← map_add, ← toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  -- `ζ ∘ D Δ(x)` is the sum of the restrictions of `ζ` to the two factors.
  have hdiag (v : E) : ζ' (inlL2 ℝ E E v) + ζ' (inrL2 ℝ E E v) = 0 :=
    (hsplit v v).symm.trans ((congrArg ζ' (mfderiv_diagonalWithLp_apply (I := I) x v)).symm.trans
      (DFunLike.congr_fun hζ v))
  have hsum : ζ ∘L inrL2 ℝ E E = -(ζ ∘L inlL2 ℝ E E) :=
    ContinuousLinearMap.ext fun v ↦ eq_neg_of_add_eq_zero_right (hdiag v)
  -- Both restrictions are nonzero, since `ζ` is.
  have hl : ζ ∘L inlL2 ℝ E E ≠ 0 := by
    intro hl
    have h1 (a : E) : ζ' (inlL2 ℝ E E a) = 0 := DFunLike.congr_fun hl a
    have h2 (b : E) : ζ' (inrL2 ℝ E E b) = 0 := by
      have hb := hdiag b
      rwa [h1, zero_add] at hb
    refine hζ0 (ContinuousLinearMap.ext fun z ↦ ?_)
    have hz := hsplit (ofLp z).1 (ofLp z).2
    rw [Prod.mk.eta, h1, h2, add_zero] at hz
    exact hz
  have hr : ζ ∘L inrL2 ℝ E E ≠ 0 := by
    rw [hsum]
    exact neg_ne_zero.2 hl
  exact h x _ (h₁.resolve_left hl) (hsum ▸ h₂.resolve_left hr)

end Cone

/-! ### The bundle product as a pullback along the diagonal -/

section Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace E] [BorelSpace E]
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
  {S : BundleDistribution I M F V} {T : BundleDistribution I M F' W}

omit [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)] in
/-- **The external tensor product can be pulled back along the diagonal.** If the distributional
sections `S` of `V` and `T` of `W` have no opposite covectors, then no covector `ζ` of the wave
front set of `S ⊠ T` at a point `(x, x)` of the diagonal satisfies `ζ ∘ D Δ(x) = 0`: the wave
front set of `S ⊠ T` lies in the tensor cone `WF(S) ⊠ WF(T)`, which misses the normal set of the
diagonal. -/
theorem NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct
    (h : NoOppositeCovectors S T) :
    ∀ p ∈ BundleTest.waveFrontSet (I.prodWithLp I) (S.externalTensorProduct T), ∀ x,
      diagonalWithLp I M x = p.proj →
        p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0 :=
  fun p hp ↦ comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone (noOppositeCovectors_iff.1 h) p
    (waveFrontSet_externalTensorProduct_subset S T hp)

/-- **The product is the pullback of the external tensor product along the diagonal**
(Hörmander I, Theorem 8.2.10, for distributional sections of vector bundles). If the distributional
sections `S` of `V` and `T` of `W` have no opposite covectors, then `S ⊠ T` has a pullback along
the diagonal `Δ : M → M × M`, a distributional section of `Δ*(V ⊠ W)`, and read in `V ⊗ W`
through the identification `(Δ*(V ⊠ W))_x = V x ⊗ W x` (`TauCeti.ExternalTensor.diagonalEquiv`)
it is the product:

`Δ^* (S ⊠ T) = S T`. -/
theorem mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct
    (h : NoOppositeCovectors S T) :
    mapCLM ExternalTensor.contMDiff_diagonalEquiv
        ((S.externalTensorProduct T).bundlePullback (diagonalWithLp I M)
          h.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct) =
      S.bundleProduct T h := by
  refine (eq_bundleProduct_iff h).2 fun α β hα hβ ↦ ?_
  have hαβ := contMDiff_externalTensorCovector hα hβ
  have hε := Pullback.contMDiff_dual_comp (V := ExternalTensor ℝ V W) (diagonalWithLp I M) hαβ
  refine (mapCLM_comp _ _ _).trans ((mapCLM_congr
    (V := (ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor ℝ V W))
    (W := Trivial M ℝ) _ hε (fun x ↦ ?_) _).trans ?_)
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ExternalTensor.diagonalEquiv_apply]
    -- Both covector fields send `v ⊗ w ∈ V x ⊗ W x` to `α x v * β x w`. They are compared as
    -- linear maps, since their domains carry different (equal) module topology instances.
    have key : ((bundleTensorCovector α β x : V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x) :
        V x ⊗[ℝ] W x →ₗ[ℝ] ℝ) = (externalTensorCovector α β (diagonalWithLp I M x) :
          ExternalTensor ℝ V W (diagonalWithLp I M x) →ₗ[ℝ] ℝ) :=
      TensorProduct.ext' fun v w ↦ (bundleTensorCovector_tmul α β x v w).trans
        (externalTensorCovector_tmul α β (diagonalWithLp I M x) v w).symm
    exact LinearMap.congr_fun key z
  · -- `⟨Δ^* (S ⊠ T), Δ^* (α ⊠ β)⟩ = Δ^* ⟨S ⊠ T, α ⊠ β⟩ = Δ^* (⟨S, α⟩ ⊗ ⟨T, β⟩) = ⟨S, α⟩ ⟨T, β⟩`.
    rw [mapCLM_bundlePullback _ _ hαβ]
    exact (pullback_congr (mapCLM_externalTensorCovector_externalTensorProduct hα hβ) _
      (h.mapCLM_mapCLM hα hβ).comp_mfderiv_diagonalWithLp_ne_zero).trans
      (pullback_diagonalWithLp_tensorProduct_eq_product _)

end Bundle

end BundleDistribution

end TauCeti
