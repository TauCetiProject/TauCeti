/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SelfAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor.Density
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The rough Laplacian of an external tensor product is a tensor sum

Let `M` and `N` be closed manifolds with smooth Riemannian metrics, give `M × N` the product
metric, and let `∇¹` and `∇²` be smooth connections on vector bundles `V → M` and `W → N` with
smooth fibre metrics. The rough Laplacians `Δ_V`, `Δ_W` and `Δ_{V ⊠ W}` of `∇¹`, `∇²` and of the
external tensor product connection `∇¹ ⊠ ∇²` are self-adjoint operators on the `L²` spaces of
sections (`CovariantDerivative.SobolevH1.roughLaplacian`). On smooth sections
`∇*∇ (s ⊗ t) = (∇*∇ s) ⊗ t + s ⊗ (∇*∇ t)`
(`CovariantDerivative.roughLaplacian_externalTensor_tmul`).
This file proves the corresponding identity of self-adjoint operators,

`Δ_{V ⊠ W} = Δ_V ⊗ 1 + 1 ⊗ Δ_W`,

with its natural domain, the intersection of the domains of `Δ_V ⊗ 1` and `1 ⊗ Δ_W`.

* **The Leibniz rule.** If `f` lies in the domain of `Δ_V` and `g` in that of `Δ_W`, then the
  section `f ⊗ g : (x, y) ↦ f x ⊗ g y` of `V ⊠ W` lies in the domain of `Δ_{V ⊠ W}`, and
  `Δ_{V ⊠ W} (f ⊗ g) = Δ_V f ⊗ g + f ⊗ Δ_W g`
  (`CovariantDerivative.SobolevH1.mem_graph_roughLaplacian_externalTensor`). This is the weak
  Leibniz rule `CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_inner` for the energy
  forms.
* **The eigenbasis.** Let `b` and `b'` be Hilbert bases of `L²(V)` and `L²(W)` of eigenvectors of
  `Δ_V` and `Δ_W`, with eigenvalues `μ i` and `ν j`, as provided by
  `CovariantDerivative.SobolevH1.exists_hilbertBasis_roughLaplacian_apply_eq_smul` for metric
  connections. Through the unitary `U : L²(V) ⊗̂ L²(W) ≃ L²(V ⊠ W)` sending `s ⊗ t` to
  `(x, y) ↦ s x ⊗ t y` (`TauCeti.LpSection.completedTensorProdEquiv`, transported to the
  Riemannian volume of `M × N` along `TauCeti.riemannianVolume_prod`), they give the Hilbert basis
  `B = U ∘ (b ⊗ b')` of `L²(V ⊠ W)`. By the Leibniz rule `B (i, j)` is an eigenvector of
  `Δ_{V ⊠ W}` with eigenvalue `μ i + ν j`, and a self-adjoint operator with a Hilbert basis of
  eigenvectors is the diagonal operator of its eigenvalues (`IsSelfAdjoint.eq_diagonalPMap`), so
  `Δ_{V ⊠ W}` is the diagonal operator with coefficients `μ i + ν j` in `B`
  (`CovariantDerivative.SobolevH1.roughLaplacian_externalTensor_eq_diagonalPMap`).
* **The tensor sum.** As for `HilbertBasis.gradedTensorSum`, the amplifications `Δ_V ⊗ 1` and
  `1 ⊗ Δ_W` are represented by the diagonal operators with coefficients `μ i` and `ν j` in `B`.
  Since the eigenvalues are nonnegative, the domain of the diagonal operator with coefficients
  `μ i + ν j` is the intersection of their domains
  (`HilbertBasis.diagonalPMap_add_diagonalPMap_of_nonneg`), which gives
  `Δ_{V ⊠ W} = Δ_V ⊗ 1 + 1 ⊗ Δ_W` as partial linear maps, domains included
  (`roughLaplacian_externalTensor_eq_diagonalPMap_add_diagonalPMap` in the namespace
  `CovariantDerivative.SobolevH1`).

In particular the vectors `B (i, j)` are eigenvectors of the shifted Laplacian `L = 1 + ∇*∇` of
`V ⊠ W` with the eigenvalues `(μ i + 1) + (ν j + 1) - 1` of `L_V ⊗ 1 + 1 ⊗ L_W - 1`; the spectral
truncations of `CovariantDerivative.SobolevH1.hasFiniteRange_projection_setOf_add_add_one_le` are
the coordinate projections onto those with `μ i + ν j + 1 ≤ R²`. No metric compatibility of the
connections is needed.

## Main results

* `CovariantDerivative.SobolevH1.mem_graph_roughLaplacian_externalTensor`: the Leibniz rule
  `Δ (f ⊗ g) = Δ f ⊗ g + f ⊗ Δ g` for the `L²` realizations.
* `CovariantDerivative.SobolevH1.roughLaplacian_externalTensor_eq_diagonalPMap`: in the product of
  eigenbases of the factors, `Δ_{V ⊠ W}` is diagonal with eigenvalues `μ i + ν j`.
* `CovariantDerivative.SobolevH1.roughLaplacian_externalTensor_eq_diagonalPMap_add_diagonalPMap`:
  `Δ_{V ⊠ W} = Δ_V ⊗ 1 + 1 ⊗ Δ_W`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators and the operator
  `A ⊗ 1 + 1 ⊗ B`).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
-/

public section

open Bundle MeasureTheory TauCeti TauCeti.Manifold UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [J.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  {cov₁ : CovariantDerivative I F V} {cov₂ : CovariantDerivative J G W}

namespace SobolevH1

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [SecondCountableTopology N] [IsContMDiffRiemannianBundle J ∞ EN (fun y : N ↦ TangentSpace J y)]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [IsContinuousRiemannianBundle F V]
  [ContMDiffVectorBundle ∞ G W J] [IsContMDiffRiemannianBundle J ∞ G W]
  [IsContinuousRiemannianBundle G W]
  [IsContinuousRiemannianBundle (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)]
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- A smooth metric on the tangent bundle of `M` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTensorSumLeft :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := EM) (V := fun x : M ↦ TangentSpace I x)

/-- A smooth metric on the tangent bundle of `N` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTensorSumRight :
    IsContinuousRiemannianBundle EN (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
    (F := EN) (V := fun y : N ↦ TangentSpace J y)

/-- **The Leibniz rule for the rough Laplacian of an external tensor product.** If `Δ_V f = f'`
and `Δ_W g = g'` for the rough Laplacians of `∇¹` and `∇²`, then the section
`f ⊗ g : (x, y) ↦ f x ⊗ g y` of `V ⊠ W` lies in the domain of the rough Laplacian of `∇¹ ⊠ ∇²`,
with `Δ_{V ⊠ W} (f ⊗ g) = f' ⊗ g + f ⊗ g'`. -/
theorem mem_graph_roughLaplacian_externalTensor {f f' : LpSection ℝ F V 2 (riemannianVolume I M)}
    {g g' : LpSection ℝ G W 2 (riemannianVolume J N)} (hf : (f, f') ∈ (roughLaplacian cov₁).graph)
    (hg : (g, g') ∈ (roughLaplacian cov₂).graph) :
    (LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.prodTmul f g),
      LpSection.castₗᵢ riemannianVolume_prod.symm
        (LpSection.prodTmul f' g + LpSection.prodTmul f g')) ∈
      (roughLaplacian (cov₁.externalTensor cov₂)).graph := by
  obtain ⟨u, rfl, hu⟩ := mem_graph_roughLaplacian_iff.1 hf
  obtain ⟨v, rfl, hv⟩ := mem_graph_roughLaplacian_iff.1 hg
  exact mem_graph_roughLaplacian_iff.2 ⟨externalTensor cov₁ cov₂ u v,
    toLp_externalTensor cov₁ cov₂ u v, energyForm_externalTensor_eq_inner cov₁ cov₂ hu hv⟩

variable {ι κ : Type*} {b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
  {b' : HilbertBasis κ ℝ (LpSection ℝ G W 2 (riemannianVolume J N))} {μ : ι → ℝ} {ν : κ → ℝ}

/-- **The rough Laplacian of an external tensor product in a product eigenbasis.** Let `b` and `b'`
be Hilbert bases of `L²(V)` and `L²(W)` of eigenvectors of the rough Laplacians of `∇¹` and `∇²`,
with eigenvalues `μ i` and `ν j`. Then the rough Laplacian of `∇¹ ⊠ ∇²` is the diagonal operator
with coefficients `μ i + ν j` in the Hilbert basis `B = U ∘ (b ⊗ b')` of `L²(V ⊠ W)`, whose
vectors are the sections `(x, y) ↦ b i x ⊗ b' j y`. -/
theorem roughLaplacian_externalTensor_eq_diagonalPMap
    (hb : ∀ i, ∃ hi : b i ∈ (roughLaplacian cov₁).domain, roughLaplacian cov₁ ⟨b i, hi⟩ = μ i • b i)
    (hb' : ∀ j, ∃ hj : b' j ∈ (roughLaplacian cov₂).domain,
      roughLaplacian cov₂ ⟨b' j, hj⟩ = ν j • b' j) :
    roughLaplacian (cov₁.externalTensor cov₂) =
      ((b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
        (LpSection.castₗᵢ riemannianVolume_prod.symm))).diagonalPMap fun p ↦ μ p.1 + ν p.2 := by
  refine isSelfAdjoint_roughLaplacian.eq_diagonalPMap fun p ↦ ?_
  obtain ⟨hi, hbi⟩ := hb p.1
  obtain ⟨hj, hbj⟩ := hb' p.2
  have h := mem_graph_roughLaplacian_externalTensor (hbi ▸ (roughLaplacian cov₁).mem_graph ⟨_, hi⟩)
    (hbj ▸ (roughLaplacian cov₂).mem_graph ⟨_, hj⟩)
  -- The vector `B p` of the product basis is the section `(x, y) ↦ b p.1 x ⊗ b' p.2 y`.
  have hB : (b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
      (LpSection.castₗᵢ riemannianVolume_prod.symm)) p =
        LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.prodTmul (b p.1) (b' p.2)) := by
    simp [HilbertBasis.mapₗᵢ_apply, HilbertBasis.tensorProduct_apply',
      LpSection.completedTensorProdEquiv_coe_tmul]
  rw [LpSection.prodTmul_smul_left, LpSection.prodTmul_smul_right, ← add_smul, map_smul, ← hB]
    at h
  exact (LinearPMap.exists_apply_eq_iff_mem_graph _).2 h

/-- **The rough Laplacian of an external tensor product is a tensor sum:**
`Δ_{V ⊠ W} = Δ_V ⊗ 1 + 1 ⊗ Δ_W`. Let `b` and `b'` be Hilbert bases of `L²(V)` and `L²(W)` of
eigenvectors of the rough Laplacians of `∇¹` and `∇²`, with eigenvalues `μ i` and `ν j`. In the
Hilbert basis `B = U ∘ (b ⊗ b')` of `L²(V ⊠ W)`, represent the amplifications `Δ_V ⊗ 1` and
`1 ⊗ Δ_W` by the diagonal operators with coefficients `μ i` and `ν j`. Then the rough Laplacian of
`∇¹ ⊠ ∇²` is their sum, defined on the intersection of their domains. -/
theorem roughLaplacian_externalTensor_eq_diagonalPMap_add_diagonalPMap
    (hb : ∀ i, ∃ hi : b i ∈ (roughLaplacian cov₁).domain, roughLaplacian cov₁ ⟨b i, hi⟩ = μ i • b i)
    (hb' : ∀ j, ∃ hj : b' j ∈ (roughLaplacian cov₂).domain,
      roughLaplacian cov₂ ⟨b' j, hj⟩ = ν j • b' j) :
    roughLaplacian (cov₁.externalTensor cov₂) =
      ((b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
          (LpSection.castₗᵢ riemannianVolume_prod.symm))).diagonalPMap (fun p ↦ μ p.1) +
        ((b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
          (LpSection.castₗᵢ riemannianVolume_prod.symm))).diagonalPMap fun p ↦ ν p.2 := by
  -- The eigenvalues of the nonnegative operators `Δ_V` and `Δ_W` are nonnegative.
  have hμ (i : ι) : 0 ≤ μ i := by
    obtain ⟨hi, hbi⟩ := hb i
    simpa [hbi, real_inner_smul_left, b.orthonormal.1 i] using
      inner_roughLaplacian_self_nonneg ⟨b i, hi⟩
  have hν (j : κ) : 0 ≤ ν j := by
    obtain ⟨hj, hbj⟩ := hb' j
    simpa [hbj, real_inner_smul_left, b'.orthonormal.1 j] using
      inner_roughLaplacian_self_nonneg ⟨b' j, hj⟩
  exact (roughLaplacian_externalTensor_eq_diagonalPMap hb hb').trans
    (HilbertBasis.diagonalPMap_add_diagonalPMap_of_nonneg _ _ _ (fun p : ι × κ ↦ hμ p.1)
      fun p : ι × κ ↦ hν p.2).symm

end SobolevH1

end CovariantDerivative
