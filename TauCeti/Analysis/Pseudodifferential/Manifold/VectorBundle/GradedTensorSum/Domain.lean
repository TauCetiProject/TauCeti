/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.Amplification
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor
import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff
import TauCeti.Topology.Algebra.Module.Span

/-!
# The Sobolev space `H^r(M × N)` in the domain of the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q`

Let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be classical pseudodifferential operators of orders
`m ≥ 0` and `m₂ ≥ 0` between Hermitian bundles over compact manifolds `M` and `N`, with classical
formal adjoints `P'` and `Q'`. The even-to-odd block of the graded tensor sum
`D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations, read on the `L²` sections
of the external tensor products over `M × N`, is the unbounded operator

`K : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`

(`HilbertBasis.lpSectionExternalProductBlock`). On pairs of pointwise tensors of smooth sections it
is the block `[[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`
(`TauCeti.prodTmul_toLp_mem_graph_lpSectionExternalProductBlock`), and it is closed
(`HilbertBasis.isClosed_lpSectionExternalProductBlock`).

This file shows that `K` is defined on the whole Sobolev space of order `r ≥ max m m₂` of `M × N`,
read with product charts, and is bounded there: there is a continuous linear map

`T : H^r(M × N; E ⊠ E₂) × H^r(M × N; F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`

with `K (x, y) = T (x, y)` for the classes `(x, y)` in `L²` of every pair of Sobolev sections
(`TauCeti.exists_continuousLinearMap_toLp_mem_graph_lpSectionExternalProductBlock`). Its entries are
the amplifications `P ⊗ 1`, `1 ⊗ Q`, `1 ⊗ Q'` and `P' ⊗ 1` from `H^r(M × N)` to `L²(M × N)`
(`TauCeti.exists_continuousLinearMap_toLp_eq_apply_tmul`,
`TauCeti.exists_continuousLinearMap_toLp_eq_tmul_apply`). More generally, `K` acts on the image of
`H^r(M × N; E ⊠ E₂)` by any pair of continuous linear maps from `H^r` into `L²` that send every pure
tensor `u ⊠ u'` of smooth sections to `(P u ⊠ u', u ⊠ Q u')`
(`TauCeti.toLp_inl_mem_graph_lpSectionExternalProductBlock`), and likewise on the image of
`H^r(M × N; F ⊠ F₂)` (`TauCeti.toLp_inr_mem_graph_lpSectionExternalProductBlock`).

For operators of order `1` this is the inclusion of `H¹(M × N)` in the graph domain of the
even-to-odd block `D⁺` of Atiyah and Singer, with `D⁺` equal on `H¹(M × N)` to the bounded block of
amplifications. This is how `D⁺` is read as an operator `H¹(M × N) → L²(M × N)` that its classical
approximations `D_ε⁺` approach in norm.

## The argument

The pure tensors `u ⊠ u'` of smooth sections span a dense subspace of `H^r(M × N)`
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`), and the class in `L²` of
`u ⊠ u'` is the pointwise tensor of the classes of `u` and `u'`
(`ContMDiffSection.toLp_eq_prodTmul`).
On these the pairs `((x, 0), (A x, C x))` lie in the graph of `K`. The map
`x ↦ ((x, 0), (A x, C x))` is continuous and linear from `H^r` and the graph of `K` is a closed
subspace, so every `x` is sent into it.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators on `M × N`).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph UniformSpace
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap TensorProduct

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} {hm : 0 ≤ m}

variable {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν] {hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν}
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂]
  [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂]
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
  {e₂ : ι₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)}
  {t₂ : ι₂ → Trivialization V₂ (π V₂ E₂)} [∀ i, MemTrivializationAtlas (t₂ i)]
  {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet}
  {b₂ : Module.Basis κ₂ ℂ V₂}
  {hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1}
  {hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1}
  {ι₂' κ₂' : Type*} [Fintype ι₂'] [Fintype κ₂']
  {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
  {t₂' : ι₂' → Trivialization W₂ (π W₂ F₂)} [∀ j, MemTrivializationAtlas (t₂' j)]
  {χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet}
  {b₂' : Module.Basis κ₂' ℂ W₂}
  {hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1}
  {hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
  {m₂ : ℝ} {hm₂ : 0 ≤ m₂}

-- Hilbert bases `v` and `w` of eigenvectors of the Hermitian dilations `D_P` and `D_Q`, with real
-- eigenvalues `λ` and `μ`.
variable {ιv ιw : Type*}
  {v : HilbertBasis ιv ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))} {lam : ιv → ℝ}
  (hv : ∀ i, ∃ hi : v i ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ P hm).hermitianDilation.domain,
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation ⟨v i, hi⟩ = (lam i : ℂ) • v i)
  {w : HilbertBasis ιw ℂ (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))}
  {mu : ιw → ℝ}
  (hw : ∀ j, ∃ hj : w j ∈ (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂'
      φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂).hermitianDilation.domain,
    (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
      hχφ₂ Q hm₂).hermitianDilation ⟨w j, hj⟩ = (mu j : ℂ) • w j)

include hv hw

-- Chart and frame data of `M × N`, in its product charts, for `E ⊠ E₂` and for `F ⊠ F₂`.
variable {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V V₂)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ W W₂) (π _ (ExternalTensor ℂ F F₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ W W₂)}

/-- The density argument for the external product block `K` of `D_P ⊗ 1 + Γ ⊗ D_Q`: since `K` is
closed (`HilbertBasis.isClosed_lpSectionExternalProductBlock`), the pairs
`((J₁ x, J₂ x), (T₁ x, T₂ x))` lie in its graph for every `x`, given continuous linear maps `Jᵢ`
and `Tᵢ`, as soon as they do for `x` in a set with dense span. -/
private theorem toLp_mem_graph_lpSectionExternalProductBlock_of_dense_span
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (J₁ : X →L[ℂ] LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 (μ.prod ν))
    (J₂ : X →L[ℂ] LpSection ℂ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) 2 (μ.prod ν))
    (T₁ : X →L[ℂ] LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν))
    (T₂ : X →L[ℂ] LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν))
    {s : Set X} (hs : Dense (Submodule.span ℂ s : Set X))
    (h : ∀ x ∈ s, (WithLp.toLp 2 (J₁ x, J₂ x), WithLp.toLp 2 (T₁ x, T₂ x)) ∈
      (v.lpSectionExternalProductBlock w lam mu).graph) (x : X) :
    (WithLp.toLp 2 (J₁ x, J₂ x), WithLp.toLp 2 (T₁ x, T₂ x)) ∈
      (v.lpSectionExternalProductBlock w lam mu).graph :=
  (((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap ∘L J₁.prod J₂).prod
    ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap ∘L
      T₁.prod T₂)).continuous.apply_mem_of_dense_span hs
    (HilbertBasis.isClosed_lpSectionExternalProductBlock
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
          hχφ P hm) hv)
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
          χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hw)) h x

/-- The external product block on `(u ⊠ u', 0)`, for smooth sections `u` of `E` and `u'` of `E₂`:
it is `(P u ⊠ u', u ⊠ Q u')`. -/
private theorem prodTmul_toLp_inl_mem_graph_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
    (WithLp.toLp 2 (LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν u'),
        0),
      WithLp.toLp 2 (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u))
          (ContMDiffSection.toLp 2 ν u'),
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')))) ∈
      (v.lpSectionExternalProductBlock w lam mu).graph := by
  simpa using prodTmul_toLp_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ' u
    0 u' 0

/-- The external product block on `(0, u ⊠ u')`, for smooth sections `u` of `F` and `u'` of `F₂`:
it is `(-(u ⊠ Q' u'), P' u ⊠ u')`. -/
private theorem prodTmul_toLp_inr_mem_graph_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    (WithLp.toLp 2 (0,
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν u')),
      WithLp.toLp 2 (-LpSection.prodTmul (ContMDiffSection.toLp 2 μ u)
          (ContMDiffSection.toLp 2 ν (Q' u')),
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' u)) (ContMDiffSection.toLp 2 ν u'))) ∈
      (v.lpSectionExternalProductBlock w lam mu).graph := by
  simpa using prodTmul_toLp_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ' 0
    u 0 u'

/-- **`H^r(M × N; E ⊠ E₂)` lies in the domain of the external product block.** Let `P'` and `Q'` be
classical formal adjoints of the classical pseudodifferential operators `P : Γ(E) → Γ(F)` and
`Q : Γ(E₂) → Γ(F₂)`, of the same orders, and let `K` be the external product block of
`D_P ⊗ 1 + Γ ⊗ D_Q` on the `L²` sections over `M × N`. Read the sections of `E ⊠ E₂` with chart
and frame data of `M × N` whose cutoffs add up to `1` and whose frame cutoffs are `1` over them, and
let `r ≥ 0`. If continuous linear maps `A : H^r(M × N; E ⊠ E₂) → L²(F ⊠ E₂)` and
`C : H^r(M × N; E ⊠ E₂) → L²(E ⊠ F₂)` send every pure tensor `u ⊠ u'` of smooth sections to the
classes of `P u ⊠ u'` and `u ⊠ Q u'`, then for every `x` in `H^r(M × N; E ⊠ E₂)`, with class
`[x]` in `L²`, `K ([x], 0) = (A x, C x)`. -/
theorem toLp_inl_mem_graph_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) {r : ℝ} (hr : 0 ≤ r)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∀ (A : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν))
      (C : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
          (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E E₂ p)) →
        A (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') ∧
        C (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u'))) →
      ∀ x, (WithLp.toLp 2
          (sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀ hr x,
            0), WithLp.toLp 2 (A x, C x)) ∈ (v.lpSectionExternalProductBlock w lam mu).graph := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N) ∞
  intro A C hAC x
  -- By density it suffices to treat the pure tensors `u ⊠ u'` of smooth sections.
  refine toLp_mem_graph_lpSectionExternalProductBlock_of_dense_span hv hw
    (sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀ hr) 0 A C
    (dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r) ?_ x
  rintro _ ⟨σ, ⟨u, u', hσ⟩, rfl⟩
  obtain ⟨hA, hC⟩ := hAC σ u u' hσ
  rw [zero_apply, hA, hC, sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
    ContMDiffSection.toLp_eq_prodTmul u u' σ hσ]
  exact prodTmul_toLp_inl_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ' u u'

/-- **`H^r(M × N; F ⊠ F₂)` lies in the domain of the external product block.** In the setting of
`TauCeti.toLp_inl_mem_graph_lpSectionExternalProductBlock`, read the sections of `F ⊠ F₂` with chart
and frame data of `M × N` whose cutoffs add up to `1` and whose frame cutoffs are `1` over them, and
let `r ≥ 0`. If continuous linear maps `B : H^r(M × N; F ⊠ F₂) → L²(F ⊠ E₂)` and
`D : H^r(M × N; F ⊠ F₂) → L²(E ⊠ F₂)` send every pure tensor `u ⊠ u'` of smooth sections to the
classes of `u ⊠ Q' u'` and `P' u ⊠ u'`, then for every `y` in `H^r(M × N; F ⊠ F₂)`, with class
`[y]` in `L²`, `K (0, [y]) = (-B y, D y)`. -/
theorem toLp_inr_mem_graph_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) {r : ℝ} (hr : 0 ≤ r)
    (hψ₁ : ∀ p, ∑ k, (c₁ k).cutoffPullback (hc₁ k) (ψ₁ k) 1 p = 1)
    (hρψ₁ : ∀ k, ∀ z ∈ tsupport (ψ₁ k), ρ₁ k ((c₁ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∀ (B : sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν))
      (D : sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂,
          ExternalTensor ℂ F F₂⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
          (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ F F₂ p)) →
        B (toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r σ) =
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q' u')) ∧
        D (toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r σ) =
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' u)) (ContMDiffSection.toLp 2 ν u')) →
      ∀ y, (WithLp.toLp 2 (0,
          sectionChartSobolevToLpSection (μ.prod ν) hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (hμ.prod hν) hψ₁ hρψ₁ hr y),
          WithLp.toLp 2 (-B y, D y)) ∈ (v.lpSectionExternalProductBlock w lam mu).graph := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N) ∞
  intro B D hBD y
  -- By density it suffices to treat the pure tensors `u ⊠ u'` of smooth sections.
  refine toLp_mem_graph_lpSectionExternalProductBlock_of_dense_span hv hw 0
    (sectionChartSobolevToLpSection (μ.prod ν) hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (hμ.prod hν) hψ₁ hρψ₁ hr) (-B) D
    (dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r) ?_ y
  rintro _ ⟨σ, ⟨u, u', hσ⟩, rfl⟩
  obtain ⟨hB, hD⟩ := hBD σ u u' hσ
  rw [zero_apply, neg_apply, hB, hD, sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
    ContMDiffSection.toLp_eq_prodTmul u u' σ hσ]
  exact prodTmul_toLp_inr_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ' u u'

omit hv hw in
include hμ hν in
/-- The amplifications `P ⊗ 1` and `1 ⊗ Q` from `H^r(M × N; E ⊠ E₂)` to `L²`, on pure tensors. -/
private theorem exists_continuousLinearMap_eq_prodTmul_apply_and_eq_prodTmul_apply
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂) {r : ℝ} (hm₀ : 0 ≤ m) (hmr : m ≤ r)
    (hm₂₀ : 0 ≤ m₂) (hm₂r : m₂ ≤ r) (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ (A : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν))
      (C : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
          (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E E₂ p)) →
        A (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') ∧
        C (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N) ∞
  obtain ⟨A, hA⟩ := exists_continuousLinearMap_toLp_eq_apply_tmul (hc₀ := hc₀) (ψ₀ := ψ₀)
    (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (F₀ := E₂) hμ hν hm₀ hmr hP hψ₀ hρψ₀
  obtain ⟨C, hC⟩ := exists_continuousLinearMap_toLp_eq_tmul_apply (hc₀ := hc₀) (ψ₀ := ψ₀)
    (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (E₀ := E) hμ hν hm₂₀ hm₂r hQ hψ₀ hρψ₀
  refine ⟨A, C, fun σ u u' hσ ↦ ⟨?_, ?_⟩⟩
  · rw [hA σ ((P u).externalTensorComplex u').prodEuclideanChartedSpace u u' hσ fun _ ↦ by simp,
      ContMDiffSection.toLp_eq_prodTmul (P u) u' _ fun _ ↦ by simp]
  · rw [hC σ (u.externalTensorComplex (Q u')).prodEuclideanChartedSpace u u' hσ fun _ ↦ by simp,
      ContMDiffSection.toLp_eq_prodTmul u (Q u') _ fun _ ↦ by simp]

omit hv hw in
include hμ hν in
/-- The amplifications `1 ⊗ Q'` and `P' ⊗ 1` from `H^r(M × N; F ⊠ F₂)` to `L²`, on pure tensors. -/
private theorem exists_continuousLinearMap_eq_prodTmul_apply_and_eq_prodTmul_apply_snd
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂) {r : ℝ} (hm₀ : 0 ≤ m) (hmr : m ≤ r)
    (hm₂₀ : 0 ≤ m₂) (hm₂r : m₂ ≤ r) (hψ₁ : ∀ p, ∑ k, (c₁ k).cutoffPullback (hc₁ k) (ψ₁ k) 1 p = 1)
    (hρψ₁ : ∀ k, ∀ z ∈ tsupport (ψ₁ k), ρ₁ k ((c₁ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ (B : sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν))
      (D : sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂,
          ExternalTensor ℂ F F₂⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
          (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ F F₂ p)) →
        B (toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r σ) =
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q' u')) ∧
        D (toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r σ) =
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' u)) (ContMDiffSection.toLp 2 ν u') := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N) ∞
  obtain ⟨B, hB⟩ := exists_continuousLinearMap_toLp_eq_tmul_apply (hc₀ := hc₁) (ψ₀ := ψ₁)
    (T₀ := T₁) (ρ₀ := ρ₁) (hρ₀ := hρ₁) (b₀ := b₁) (E₀ := F) hμ hν hm₂₀ hm₂r hQ' hψ₁ hρψ₁
  obtain ⟨D, hD⟩ := exists_continuousLinearMap_toLp_eq_apply_tmul (hc₀ := hc₁) (ψ₀ := ψ₁)
    (T₀ := T₁) (ρ₀ := ρ₁) (hρ₀ := hρ₁) (b₀ := b₁) (F₀ := F₂) hμ hν hm₀ hmr hP' hψ₁ hρψ₁
  refine ⟨B, D, fun σ u u' hσ ↦ ⟨?_, ?_⟩⟩
  · rw [hB σ (u.externalTensorComplex (Q' u')).prodEuclideanChartedSpace u u' hσ fun _ ↦ by simp,
      ContMDiffSection.toLp_eq_prodTmul u (Q' u') _ fun _ ↦ by simp]
  · rw [hD σ ((P' u).externalTensorComplex u').prodEuclideanChartedSpace u u' hσ fun _ ↦ by simp,
      ContMDiffSection.toLp_eq_prodTmul (P' u) u' _ fun _ ↦ by simp]

/-- `H^r(M × N; E ⊠ E₂) × 0` lies in the domain of the external product block, on which it acts by a
continuous linear map. -/
private theorem exists_continuousLinearMap_toLp_inl_mem_graph_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) {r : ℝ} (hmr : m ≤ r)
    (hm₂r : m₂ ≤ r)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
      WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      ∀ x, (WithLp.toLp 2
          (sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
            (hm.trans hmr) x, 0), T x) ∈ (v.lpSectionExternalProductBlock w lam mu).graph := by
  obtain ⟨A, C, hAC⟩ := exists_continuousLinearMap_eq_prodTmul_apply_and_eq_prodTmul_apply
    (hμ := hμ) (hν := hν) (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) hP hQ hm hmr hm₂ hm₂r hψ₀ hρψ₀
  exact ⟨(WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap ∘L A.prod C,
    toLp_inl_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ' (hm.trans hmr)
      hψ₀ hρψ₀ A C hAC⟩

/-- `0 × H^r(M × N; F ⊠ F₂)` lies in the domain of the external product block, on which it acts by a
continuous linear map. -/
private theorem exists_continuousLinearMap_toLp_inr_mem_graph_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) {r : ℝ} (hmr : m ≤ r)
    (hm₂r : m₂ ≤ r)
    (hψ₁ : ∀ p, ∑ k, (c₁ k).cutoffPullback (hc₁ k) (ψ₁ k) 1 p = 1)
    (hρψ₁ : ∀ k, ∀ z ∈ tsupport (ψ₁ k), ρ₁ k ((c₁ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∃ T : sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r →L[ℂ]
      WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      ∀ y, (WithLp.toLp 2 (0,
          sectionChartSobolevToLpSection (μ.prod ν) hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (hμ.prod hν) hψ₁ hρψ₁
            (hm.trans hmr) y), T y) ∈ (v.lpSectionExternalProductBlock w lam mu).graph := by
  obtain ⟨B, D, hBD⟩ := exists_continuousLinearMap_eq_prodTmul_apply_and_eq_prodTmul_apply_snd
    (hμ := hμ) (hν := hν) (T₁ := T₁) (hρ₁ := hρ₁) (b₁ := b₁) hP' hQ' hm hmr hm₂ hm₂r hψ₁ hρψ₁
  exact ⟨(WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap ∘L (-B).prod D,
    toLp_inr_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ' (hm.trans hmr)
      hψ₁ hρψ₁ B D hBD⟩

/-- **The external product block of `D_P ⊗ 1 + Γ ⊗ D_Q` is bounded on `H^r(M × N)`.** Let `P'` and
`Q'` be classical formal adjoints of the classical pseudodifferential operators `P : Γ(E) → Γ(F)`
and `Q : Γ(E₂) → Γ(F₂)` of orders `m ≥ 0` and `m₂ ≥ 0`, and let `K` be the external product block
of `D_P ⊗ 1 + Γ ⊗ D_Q` on the `L²` sections over `M × N`. Read the sections of `E ⊠ E₂` and of
`F ⊠ F₂` with chart and frame data of `M × N` whose cutoffs add up to `1` and whose frame cutoffs
are `1` over them, and let `r ≥ m` and `r ≥ m₂`. Then there is a continuous linear map

`T : H^r(M × N; E ⊠ E₂) × H^r(M × N; F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`

such that for all `x` and `y`, with classes `[x]` and `[y]` in `L²`, the pair `([x], [y])` lies in
the domain of `K` and `K ([x], [y]) = T (x, y)`. On pure tensors of smooth sections `T` is
`[[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`. -/
theorem exists_continuousLinearMap_toLp_mem_graph_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) {r : ℝ} (hmr : m ≤ r)
    (hm₂r : m₂ ≤ r)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1)
    (hψ₁ : ∀ p, ∑ k, (c₁ k).cutoffPullback (hc₁ k) (ψ₁ k) 1 p = 1)
    (hρψ₁ : ∀ k, ∀ z ∈ tsupport (ψ₁ k), ρ₁ k ((c₁ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r ×
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ r →L[ℂ]
      WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      ∀ x y, (WithLp.toLp 2
          (sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
            (hm.trans hmr) x,
          sectionChartSobolevToLpSection (μ.prod ν) hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (hμ.prod hν) hψ₁ hρψ₁
            (hm.trans hmr) y), T (x, y)) ∈ (v.lpSectionExternalProductBlock w lam mu).graph := by
  obtain ⟨L₀, hL₀⟩ := exists_continuousLinearMap_toLp_inl_mem_graph_lpSectionExternalProductBlock hv
    hw hP hP' hPP' hQ hQ' hQQ' hmr hm₂r hψ₀ hρψ₀ (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀)
  obtain ⟨L₁, hL₁⟩ := exists_continuousLinearMap_toLp_inr_mem_graph_lpSectionExternalProductBlock hv
    hw hP hP' hPP' hQ hQ' hQQ' hmr hm₂r hψ₁ hρψ₁ (T₁ := T₁) (hρ₁ := hρ₁) (b₁ := b₁)
  refine ⟨L₀ ∘L .fst _ _ _ + L₁ ∘L .snd _ _ _, fun x y ↦ ?_⟩
  have h := (v.lpSectionExternalProductBlock w lam mu).graph.add_mem (hL₀ x) (hL₁ y)
  rwa [Prod.mk_add_mk, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add] at h

end TauCeti
