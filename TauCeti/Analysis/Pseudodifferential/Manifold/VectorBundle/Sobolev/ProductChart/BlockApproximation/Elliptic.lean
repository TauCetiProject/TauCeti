/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Uncut
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.BlockApproximation
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint.FormalAdjoint

/-!
# Classical approximants of the external product block of two elliptic operators

Let `M` and `N` be compact manifolds with measures `μ` and `ν` of smooth positive density, let `E₀`,
`E₁` be bundles over `M` and `F₀`, `F₁` bundles over `N`, with smooth Hermitian metrics, and let
`P : Γ(E₀) → Γ(E₁)` and `Q : Γ(F₀) → Γ(F₁)` be elliptic classical pseudodifferential operators of
the same order `m > 0`, with formal adjoints `P'` and `Q'`. The entries `P ⊗ 1`, `1 ⊗ Q'`, `1 ⊗ Q`
and `P' ⊗ 1` of the even-to-odd block

`D⁺ = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]] : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`

of `D_P ⊗ 1 + Γ ⊗ D_Q` are in general not pseudodifferential on `M × N`.
`TauCeti.exists_blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_norm_sub_lt`
approximates bounded extensions `H^m → H⁰` of these entries by the entries of a classical operator
with principal symbol positive relative to the uncut external product of the symbols, starting from
decompositions of `P`, `P'`, `Q` and `Q'` into chart quantizations. This file supplies these
decompositions: a classical operator and its formal adjoint are sums of chart quantizations over
the same charts with the same weights, modulo operators of order `-∞`, with principal symbols
`θᵢ σ_m(P)` and `θᵢ σ_m(P)†`. So the approximation holds for every pair of elliptic operators, with
the uncut external product `A(σ_P, σ_P†, σ_Q, σ_Q†)`
(`TauCeti.sectionUncutExternalProductCotangentSymbol`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_blockLinearMap_norm_sub_lt_and_re_inner_uncut_pos`:
  classical approximants of the entries of `D⁺`, with principal symbol positive relative to
  `A(σ_P, σ_P†, σ_Q, σ_Q†)`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product and their approximation by
  pseudodifferential operators).
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set
open scoped ContDiff Manifold TensorProduct Distributions InnerProductSpace

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

/-! ### Chart decompositions of an operator and its formal adjoint -/

section Decomposition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

/-- **Chart decompositions of an operator and its formal adjoint over the same charts.** On a
compact manifold, a classical operator `P` of order `m` between bundles with smooth Hermitian
metrics and a formal adjoint `P'` of `P` are, modulo operators of order `-∞`, sums of chart
quantizations over the same finite family of charts, with principal symbols `θᵢ σ_m(P)` and
`θᵢ σ_m(P)†` for the same weights `θᵢ ≥ 0` adding up to `1`. -/
private theorem exists_sub_sum_sectionChartQuantization_mem_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    ∃ (s : Finset M) (e : s → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE : ∀ i, (e i).source ⊆ (trivializationAt V E (i : M)).baseSet)
      (hF : ∀ i, (e i).source ⊆ (trivializationAt W F (i : M)).baseSet)
      (φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
      (a : s → ClassicalSymbol n V W m) (a' : s → ClassicalSymbol n W V m),
      (∀ i x, 0 ≤ (e i).cutoffPullback (he i) (θ i) 1 x) ∧
      (∀ x, ∑ i, (e i).cutoffPullback (he i) (θ i) 1 x = 1) ∧
      (∀ i, EqOn (φ i) 1 (support (θ i))) ∧
      P - ∑ i, (e i).sectionChartQuantization (he i) (trivializationAt V E (i : M))
          (trivializationAt W F (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators ∧
      P' - ∑ i, (e i).sectionChartQuantization (he i) (trivializationAt W F (i : M))
          (trivializationAt V E (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hF i)) (a' i) ∈
        sectionSmoothingPseudodifferentialOperators ∧
      (∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i)
          (trivializationAt V E (i : M)) (trivializationAt W F (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) ∧
      ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i)
          (trivializationAt W F (i : M)) (trivializationAt V E (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hF i)) (a' i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) •
          sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol m P) x ξ := by
  obtain ⟨s, e, he, hE', hF', φ, ψ, θ, hθ₀, hθ, hφθ, hdP, hdP'⟩ :=
    exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
      (n := n) (M := M) (V := V) (E := E) (W := W) (F := F)
  obtain ⟨a, haP, ha⟩ := hdP m P hP
  obtain ⟨a', haP', ha'⟩ := hdP' m P'
    (mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF hP hPP')
  rw [← Finset.sum_coe_sort] at haP haP'
  exact ⟨s, fun i ↦ e i, fun i ↦ he i, fun i ↦ hE' i, fun i ↦ hF' i, fun i ↦ φ i, fun i ↦ ψ i,
    fun i ↦ θ i, fun i ↦ a i, fun i ↦ a' i, fun i ↦ hθ₀ i, fun x ↦
      (Finset.sum_coe_sort s fun i ↦ (e i).cutoffPullback (he i) (θ i) 1 x).trans (hθ x),
    fun i z hz ↦ hφθ i z (subset_tsupport _ hz), haP, haP', fun i ↦ ha i, fun i x ξ ↦
      (ha' i x ξ).trans (congrArg _
        (sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq hμ hE
          hF hP hPP' x ξ))⟩

end Decomposition

section Entries

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] [CompactSpace N]
  [SecondCountableTopology N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℝ W₀ F₀] [VectorBundle ℂ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℝ W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm W₁ F₁]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  -- chart and frame data of `E₀ ⊠ F₀`
  {κ₀₀ ι₀₀ : Type*} [Fintype κ₀₀] [Fintype ι₀₀]
  {c₀₀ : κ₀₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀₀ : ∀ k, c₀₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀₀ : ∀ k, 𝓓(⟨(c₀₀ k).target, (c₀₀ k).open_target⟩, ℝ)}
  {t₀₀ : κ₀₀ → Trivialization (ProjectiveTensor ℂ V₀ W₀) (π _ (ExternalTensor ℂ E₀ F₀))}
  [∀ k, MemTrivializationAtlas (t₀₀ k)]
  {ρ₀₀ : κ₀₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀₀ : ∀ k, tsupport (ρ₀₀ k) ⊆ (t₀₀ k).baseSet}
  {β₀₀ : Module.Basis ι₀₀ ℂ (ProjectiveTensor ℂ V₀ W₀)}
  -- chart and frame data of `E₁ ⊠ F₁`
  {κ₁₁ ι₁₁ : Type*} [Fintype κ₁₁] [Fintype ι₁₁]
  {c₁₁ : κ₁₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁₁ : ∀ k, c₁₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁₁ : ∀ k, 𝓓(⟨(c₁₁ k).target, (c₁₁ k).open_target⟩, ℝ)}
  {t₁₁ : κ₁₁ → Trivialization (ProjectiveTensor ℂ V₁ W₁) (π _ (ExternalTensor ℂ E₁ F₁))}
  [∀ k, MemTrivializationAtlas (t₁₁ k)]
  {ρ₁₁ : κ₁₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁₁ : ∀ k, tsupport (ρ₁₁ k) ⊆ (t₁₁ k).baseSet}
  {β₁₁ : Module.Basis ι₁₁ ℂ (ProjectiveTensor ℂ V₁ W₁)}
  -- chart and frame data of `E₁ ⊠ F₀`
  {κ₁₀ ι₁₀ : Type*} [Fintype κ₁₀] [Fintype ι₁₀]
  {c₁₀ : κ₁₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁₀ : ∀ k, c₁₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁₀ : ∀ k, 𝓓(⟨(c₁₀ k).target, (c₁₀ k).open_target⟩, ℝ)}
  {t₁₀ : κ₁₀ → Trivialization (ProjectiveTensor ℂ V₁ W₀) (π _ (ExternalTensor ℂ E₁ F₀))}
  [∀ k, MemTrivializationAtlas (t₁₀ k)]
  {ρ₁₀ : κ₁₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁₀ : ∀ k, tsupport (ρ₁₀ k) ⊆ (t₁₀ k).baseSet}
  {β₁₀ : Module.Basis ι₁₀ ℂ (ProjectiveTensor ℂ V₁ W₀)}
  -- chart and frame data of `E₀ ⊠ F₁`
  {κ₀₁ ι₀₁ : Type*} [Fintype κ₀₁] [Fintype ι₀₁]
  {c₀₁ : κ₀₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀₁ : ∀ k, c₀₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀₁ : ∀ k, 𝓓(⟨(c₀₁ k).target, (c₀₁ k).open_target⟩, ℝ)}
  {t₀₁ : κ₀₁ → Trivialization (ProjectiveTensor ℂ V₀ W₁) (π _ (ExternalTensor ℂ E₀ F₁))}
  [∀ k, MemTrivializationAtlas (t₀₁ k)]
  {ρ₀₁ : κ₀₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀₁ : ∀ k, tsupport (ρ₀₁ k) ⊆ (t₀₁ k).baseSet}
  {β₀₁ : Module.Basis ι₀₁ ℂ (ProjectiveTensor ℂ V₀ W₁)}

/-- **Classical approximants of the external product block of two elliptic operators.** On compact
`M` and `N`, let `P : Γ(E₀) → Γ(E₁)` and `Q : Γ(F₀) → Γ(F₁)` be elliptic classical
pseudodifferential operators of order `m > 0` between bundles with smooth Hermitian metrics, with
formal adjoints `P'` and `Q'` for measures with smooth positive densities, and let the real
structures of the fibres of the external products be the restriction of scalars. Read the sections
of the four external products with chart and frame data of `M × N`, those of `E₀ ⊠ F₀` and
`E₁ ⊠ F₁` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them.

Let `A₁₁`, `A₁₂`, `A₂₁` and `A₂₂` be bounded operators from `H^m` to `H⁰` which act on pure tensors
of smooth sections as `P ⊗ 1`, `-(1 ⊗ Q')`, `1 ⊗ Q` and `P' ⊗ 1`. Then for every `δ > 0` there are
operators `X₁₁`, `X₁₂`, `X₂₁` and `X₂₂` on `M × N`, whose extensions from `H^m` to `H⁰` lie within
`δ` of `A₁₁`, `A₁₂`, `A₂₁` and `A₂₂`, such that `X = [[X₁₁, X₁₂], [X₂₁, X₂₂]]` is a classical
pseudodifferential operator of order `m` whose principal symbol is positive relative to the uncut
external product `A = A(σ_P, σ_P†, σ_Q, σ_Q†)`: `0 < re ⟪A(p, ζ) w, σ_m(X)(p, ζ) w⟫` for every
nonzero covector `ζ` and every `w ≠ 0`, for the orthogonal sums of the Hermitian metrics. -/
theorem IsSectionClassicalElliptic.exists_blockLinearMap_norm_sub_lt_and_re_inner_uncut_pos
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [MeasurableSpace N] [BorelSpace N] {ν : Measure N} [IsFiniteMeasure ν]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν)
    (hgE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hgE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₁ E₁)
    (hgF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ W₀ F₀)
    (hgF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ W₁ F₁)
    (hr₀₀ : (‹_› : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p)) = fun _ ↦ Module.complexToReal _)
    (hr₁₁ : (‹_› : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p)) = fun _ ↦ Module.complexToReal _)
    (hr₁₀ : (‹_› : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p)) = fun _ ↦ Module.complexToReal _)
    (hr₀₁ : (‹_› : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p)) = fun _ ↦ Module.complexToReal _)
    {m : ℝ} (hm : 0 < m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯}
    {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯}
    (hPe : IsSectionClassicalElliptic m P) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hψ₀₀ : ∀ p, ∑ k, (c₀₀ k).cutoffPullback (hc₀₀ k) (ψ₀₀ k) 1 p = 1)
    (hρψ₀₀ : ∀ k, ∀ z ∈ tsupport (ψ₀₀ k), ρ₀₀ k ((c₀₀ k).symm z) = 1)
    (hψ₁₁ : ∀ p, ∑ k, (c₁₁ k).cutoffPullback (hc₁₁ k) (ψ₁₁ k) 1 p = 1)
    (hρψ₁₁ : ∀ k, ∀ z ∈ tsupport (ψ₁₁ k), ρ₁₁ k ((c₁₁ k).symm z) = 1) :
    ∀ (A₁₁ : sectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m →L[ℂ]
          sectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0)
      (A₁₂ : sectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m →L[ℂ]
          sectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0)
      (A₂₁ : sectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m →L[ℂ]
          sectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0)
      (A₂₂ : sectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m →L[ℂ]
          sectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0),
      (∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, w' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        A₁₁ (toSectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m w) =
          toSectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0 w') →
      (∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
          ExternalTensor ℂ E₁ F₁⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₁ p)) →
        (∀ p, w' p = (s p.1 ⊗ₜ[ℂ] Q' u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        A₁₂ (toSectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m w) =
          -toSectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0 w') →
      (∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, w' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        A₂₁ (toSectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m w) =
          toSectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0 w') →
      (∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
          ExternalTensor ℂ E₁ F₁⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₁ p)) →
        (∀ p, w' p = (P' s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        A₂₂ (toSectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m w) =
          toSectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0 w') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ (X₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
              ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀,
              ExternalTensor ℂ E₁ F₀⟯)
          (X₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
              ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀,
              ExternalTensor ℂ E₁ F₀⟯)
          (X₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
              ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁,
              ExternalTensor ℂ E₀ F₁⟯)
          (X₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
              ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁,
              ExternalTensor ℂ E₀ F₁⟯),
          ‖A₁₁ - sectionChartSobolevExtension hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀
            X₁₁ m 0‖ < δ ∧
          ‖A₁₂ - sectionChartSobolevExtension hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀
            X₁₂ m 0‖ < δ ∧
          ‖A₂₁ - sectionChartSobolevExtension hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁
            X₂₁ m 0‖ < δ ∧
          ‖A₂₂ - sectionChartSobolevExtension hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁
            X₂₂ m 0‖ < δ ∧
          ContMDiffSection.blockLinearMap X₁₁ X₁₂ X₂₁ X₂₂ ∈
            sectionClassicalPseudodifferentialOperators m ∧
          ∀ (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ), ζ ≠ 0 →
            ∀ w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p, w ≠ 0 →
            0 < RCLike.re ⟪(HermitianSum.toProd p).symm
              (sectionUncutExternalProductCotangentSymbol (sectionClassicalPrincipalSymbol m P)
                (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol m P))
                (sectionClassicalPrincipalSymbol m Q)
                (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol m Q)) p ζ
                (HermitianSum.toProd p w)),
              (HermitianSum.toProd (𝕜 := ℂ) p).symm (sectionClassicalPrincipalSymbol m
                (ContMDiffSection.blockLinearMap X₁₁ X₁₂ X₂₁ X₂₂) p ζ
                (HermitianSum.toProd p w))⟫_ℂ := by
  -- Finite chart decompositions of `P` and `P'` on `M` and of `Q` and `Q'` on `N`.
  choose s e he hE₀ hE₁ φ ψ θ a a' hθ₀ hθ hφθ haP haP' ha ha' using
    exists_sub_sum_sectionChartQuantization_mem_of_forall_integral_inner_eq hμ hgE₀ hgE₁ hP hPP'
  choose s' e' he' hF₀ hF₁ φ' ψ' ϑ b b' hϑ₀ hϑ hφϑ hbQ hbQ' hb hb' using
    exists_sub_sum_sectionChartQuantization_mem_of_forall_integral_inner_eq hν hgF₀ hgF₁ hQ hQQ'
  intro A₁₁ A₁₂ A₂₁ A₂₂ hA₁₁ hA₁₂ hA₂₁ hA₂₂ δ hδ
  -- Apply the approximation of the unsigned entries to `-A₁₂`, and negate the approximant `X₁₂`.
  -- (`choose` is used since destructuring with `obtain` exceeds the heartbeat budget.)
  choose X₁₁ X₁₂ X₂₁ X₂₂ h₁₁ h₁₂ h₂₁ h₂₂ hX hpos using
    exists_blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_norm_sub_lt
      hgE₀ hgE₁ hgF₀ hgF₁ hr₀₀ hr₁₁ hr₁₀ hr₀₁ hm he he' hE₀ hE₁ hF₀ hF₁ φ ψ φ' ψ' hθ₀ hθ hφθ hϑ₀ hϑ
      hφϑ a a' b b' haP haP' hbQ hbQ'
      (fun x ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x))
      (fun y ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hQe y)) ha ha'
      hb hb' hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ A₁₁ (-A₁₂) A₂₁ A₂₂ hA₁₁
      (fun w w' s u hw hw' ↦ neg_eq_iff_eq_neg.2 (hA₁₂ w w' s u hw hw')) hA₂₁ hA₂₂ hδ
  refine ⟨X₁₁, -X₁₂, X₂₁, X₂₂, h₁₁, ?_, h₂₁, h₂₂, hX, fun p ζ hζ w hw ↦ ?_⟩
  · -- `-X₁₂` is an entry of a classical operator of order `m`, so `X₁₂` is classical too.
    have hX₁₂ := neg_mem_iff.1
      (blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff.1 hX).2.1
    rw [sectionChartSobolevExtension_neg_of_mem hX₁₂ hψ₁₁ hρψ₁₁ (sub_self m).ge]
    refine (congrArg norm ?_).trans_lt ((ContinuousLinearMap.opNorm_neg _).trans_lt h₁₂)
    abel
  · -- Read the positivity at the vector `HermitianSum.toProd p w` of the direct sum.
    rw [HermitianSum.inner_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      sectionUncutExternalProductCotangentSymbol_apply, sub_eq_add_neg]
    exact hpos p ζ hζ (HermitianSum.toProd p w) ((HermitianSum.toProd p).map_ne_zero_iff.2 hw)

end Entries

end TauCeti
