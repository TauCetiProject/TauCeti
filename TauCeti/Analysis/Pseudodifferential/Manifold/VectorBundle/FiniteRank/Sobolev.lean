/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff
import TauCeti.Analysis.Normed.Operator.Compact.Compression

/-!
# Operators of order `-∞` approximating bounded operators from `H^r` to `L²`

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure with a smooth positive
density, `E` and `F` smooth complex vector bundles over `M` with Hermitian fibres, that of `E`
smooth, and `T : L²(E, μ) → L²(F, μ)` a bounded operator. Suppose that a dense subspace `D` of
`L²(E, μ)` consists of classes of smooth sections which `T` sends to classes of smooth sections.
Then for every `r > 0`, `T` read on `H^r(M; E)` is an operator-norm limit of operators of order
`-∞`: for every `ε > 0` there is an operator `Q` of order `-∞` with

`‖Q - T‖_{H^r(M; E) → L²(F, μ)} < ε`

(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt`). Here `Q` acts on
`H^r(M; E)` through its extension to the Sobolev scale, read in `L²(F, μ)` through
`H⁰(M; F) ≃ L²(F, μ)`, and `T` through the inclusion `H^r(M; E) ⊆ L²(E, μ)`.

The operator `T` itself need not be pseudodifferential, and no compactness of `T` is assumed. On a
product `M × N` of compact manifolds the hypothesis on `D` holds as soon as `T` sends the classes
`[u] ⊠ [v]` of pointwise tensors of smooth sections to classes of smooth sections
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_prodTmul`), since
these span a dense subspace (`ContMDiffSection.dense_span_prodTmul_toLp`). This covers the tensor
products `L ⊗ L₂` of bounded operators on the factors which preserve smooth sections
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_mapLCompletion_lt`),
such as the amplifications `S ⊗ 1` and `1 ⊗ S'` of operators of order `-∞` on `M` or `N`, and
`Γ ⊗ S'` for a bundle map `Γ`. These are not pseudodifferential on `M × N`: the kernel of `S ⊗ 1`
is singular along the diagonal of `N`. They are the bounded remainder terms of the external
product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators, and their approximations of order `-∞`
from `H¹(M × N)` are what is added to classical approximations of its chart terms to approximate
the whole operator by classical operators on `M × N`.

## The argument

The inclusion `ι : H^r(M; E) → L²(E, μ)` is compact for `r > 0` (Rellich). So for every `δ > 0`
there is a finite-dimensional subspace `K ⊆ D` with `‖ι - Π_K ι‖ ≤ δ`, for the orthogonal
projection `Π_K` onto `K`
(`IsCompactOperator.exists_finset_subset_norm_sub_starProjection_span_comp_le`). Since `K` and
`T K` consist of classes of smooth sections, `T Π_K` is given on smooth sections by an operator `Q`
of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_starProjection`).
On `H^r(M; E)` the difference of `Q` and `T` is `T (Π_K ι - ι)`, as both sides are continuous and
agree on the dense smooth sections, and its norm is at most `‖T‖ δ`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (the product of two elliptic operators, and the approximation of its remainder terms by
  finite-rank operators built from smooth sections).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct Distributions

namespace TauCeti

/-! ### Approximation on one compact manifold -/

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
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
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}

/-- **Bounded operators from `H^r` to `L²` are limits of operators of order `-∞`.** On a compact
manifold, let `μ` have a smooth positive density, let the Hermitian metric of `E` be smooth, and
read `H^r(M; E)` and `H⁰(M; F)` with chart and frame data whose cutoffs add up to `1`. Let
`T : L²(E, μ) → L²(F, μ)` be bounded, and let `D` be a dense subspace of `L²(E, μ)` consisting of
classes of smooth sections which `T` sends to classes of smooth sections. Then for every `r > 0`
and `ε > 0` there is an operator `Q : Γ(E) → Γ(F)` of order `-∞` whose extension
`H^r(M; E) → H⁰(M; F) ≃ L²(F, μ)` lies within `ε` of `T` restricted to `H^r(M; E) ⊆ L²(E, μ)` in
operator norm. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (T : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ) {D : Submodule ℂ (LpSection ℂ V E 2 μ)}
    (hD : Dense (D : Set (LpSection ℂ V E 2 μ)))
    (hDs : ∀ f ∈ D, ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f)
    (hTD : ∀ f ∈ D, ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, T f = ContMDiffSection.toLp 2 μ w)
    {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
              sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
            sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q r 0 -
          T ∘L sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr.le‖ < ε := by
  set J := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr.le
  -- Compress the compact inclusion `J` to the span `K ⊆ D` of finitely many points of `D`.
  have hδ : 0 < ε / (2 * (‖T‖ + 1)) := by positivity
  obtain ⟨s, hsD, hs⟩ := (isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ
    hr).exists_finset_subset_norm_sub_starProjection_span_comp_le hD hδ
  set K := Submodule.span ℂ (s : Set (LpSection ℂ V E 2 μ))
  have hKD : K ≤ D := Submodule.span_le.2 hsD
  obtain ⟨Q, hQ, hQs⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_starProjection hμ hE K
      (fun f hf ↦ hDs f (hKD hf)) T.toLinearMap fun f hf ↦ hTD f (hKD hf)
  refine ⟨Q, hQ, ?_⟩
  -- On `H^r(M; E)` the difference is `T (Π_K J - J)`, since both agree on smooth sections.
  have heq : (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
        sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q r 0 - T ∘L J =
      -(T ∘L (J - K.starProjection ∘L J)) := by
    refine DFunLike.coe_injective (ext_toSectionChartSobolevSpace (by fun_prop) (by fun_prop)
      fun u ↦ ?_)
    have hQr :=
      sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
        r hQ
    simp [J, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQr hψ hρψ
      (sub_self r).ge, hQs]
  rw [heq, ContinuousLinearMap.opNorm_neg]
  calc ‖T ∘L (J - K.starProjection ∘L J)‖ ≤ ‖T‖ * ‖J - K.starProjection ∘L J‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T‖ * (ε / (2 * (‖T‖ + 1))) := by gcongr
    _ ≤ (‖T‖ + 1) * (ε / (2 * (‖T‖ + 1))) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end General

/-! ### Approximation on a product `M × N` -/

section Product

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]

attribute [local instance] prodEuclideanChartedSpace

variable [IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V V₂)}

/-- **Bounded operators on `L²(E ⊠ E₂)` preserving smooth pure tensors are limits of operators of
order `-∞` from `H^r(M × N)`.** Let `μ` and `ν` have smooth positive densities, let the Hermitian
metrics of `E` and `E₂` be smooth, and chart `M × N` by `TauCeti.prodEuclideanChartedSpace`. Read
`H^r(M × N; E ⊠ E₂)` and `H⁰(M × N; F')` with chart and frame data whose cutoffs add up to `1`. Let
`T : L²(E ⊠ E₂, μ ⊗ ν) → L²(F', μ ⊗ ν)` be a bounded operator sending the class `[u] ⊠ [v]` of the
pointwise tensor of smooth sections `u` of `E` and `v` of `E₂` to the class of a smooth section of
`F'`. Then for every `r > 0` and `ε > 0` there is an operator `Q : Γ(E ⊠ E₂) → Γ(F')` of order
`-∞` on `M × N` whose extension `H^r(M × N; E ⊠ E₂) → H⁰(M × N; F') ≃ L²(F', μ ⊗ ν)` lies within
`ε` of `T` restricted to `H^r(M × N; E ⊠ E₂) ⊆ L²(E ⊠ E₂, μ ⊗ ν)` in operator norm. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_prodTmul
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
    {F' : M × N → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ p, NormedAddCommGroup (F' p)]
    [∀ p, InnerProductSpace ℂ (F' p)] [FiberBundle W' F'] [VectorBundle ℝ W' F']
    [VectorBundle ℂ W' F'] [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace (n + n₂))]
    [ContinuousFiberNorm W' F']
    {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
    {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
    {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
    {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
    {T₁ : κ₁ → Trivialization W' (π W' F')} [∀ k, MemTrivializationAtlas (T₁ k)]
    {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
    {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ W'}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1)
    (hψ₁ : ∀ p, ∑ k, (c₁ k).cutoffPullback (hc₁ k) (ψ₁ k) 1 p = 1)
    (hρψ₁ : ∀ k, ∀ z ∈ tsupport (ψ₁ k), ρ₁ k ((c₁ k).symm z) = 1)
    (T : LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 (μ.prod ν) →L[ℂ]
      LpSection ℂ W' F' 2 (μ.prod ν))
    (hT : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯,
        T (LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν v)) =
          ContMDiffSection.toLp 2 (μ.prod ν) w)
    {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖(sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (hμ.prod hν)
              hψ₁ hρψ₁ : sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ 0 →L[ℂ]
                LpSection ℂ W' F' 2 (μ.prod ν)) ∘L
            sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ Q r 0 -
          T ∘L sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
            hr.le‖ < ε := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- The classes `[u] ⊠ [v]` span a dense subspace `D`, which consists of classes of smooth
  -- sections that `T` sends to classes of smooth sections.
  set D := Submodule.span ℂ (Set.range fun p : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ×
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ ↦
    LpSection.prodTmul (ContMDiffSection.toLp 2 μ p.1) (ContMDiffSection.toLp 2 ν p.2))
  set S := LinearMap.range (ContMDiffSection.toLp 2 (μ.prod ν) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ] _)
  set S' := LinearMap.range (ContMDiffSection.toLp 2 (μ.prod ν) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯ →ₗ[ℂ] _)
  have hD : D ≤ S ⊓ S'.comap T.toLinearMap := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun p ↦ ⟨⟨_,
      (ContMDiffSection.toLp_eq_prodTmul p.1 p.2
        ((p.1.externalTensorComplex p.2).prodEuclideanChartedSpace) fun _ ↦ by simp)⟩, ?_⟩)
    obtain ⟨w, hw⟩ := hT p.1 p.2
    exact ⟨w, hw.symm⟩
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt (hμ.prod hν)
    (IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace hE hE₂)
    hψ₀ hρψ₀ hψ₁ hρψ₁ T ContMDiffSection.dense_span_prodTmul_toLp
    (fun f hf ↦ (hD hf).1) (fun f hf ↦ (hD hf).2.imp fun _ h ↦ h.symm) hr hε

/-- **Tensor products of operators preserving smooth sections are limits of operators of order
`-∞` from `H^r(M × N)`.** Let `μ` and `ν` have smooth positive densities, let the Hermitian
metrics of `E` and `E₂` be smooth, and chart `M × N` by `TauCeti.prodEuclideanChartedSpace`. Read
`H^r(M × N; E ⊠ E₂)` and `H⁰(M × N; F ⊠ F₂)` with chart and frame data whose cutoffs add up to
`1`. Let `L : L²(E, μ) → L²(F, μ)` and `L₂ : L²(E₂, ν) → L²(F₂, ν)` be bounded operators sending
classes of smooth sections to classes of smooth sections, and read `L ⊗ L₂` on
`L²(E ⊠ E₂, μ ⊗ ν)` through the unitary `U` of `TauCeti.LpSection.completedTensorProdEquiv`. Then
for every `r > 0` and `ε > 0` there is an operator `Q : Γ(E ⊠ E₂) → Γ(F ⊠ F₂)` of order `-∞` on
`M × N` whose extension `H^r(M × N; E ⊠ E₂) → H⁰(M × N; F ⊠ F₂) ≃ L²(F ⊠ F₂, μ ⊗ ν)` lies within
`ε` of `U (L ⊗ L₂) U⁻¹` restricted to `H^r(M × N; E ⊠ E₂)` in operator norm.

With `L₂ = 1` this is the amplification `S ⊗ 1`
(`ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion`) of the extension `S` to `L²` of an
operator of order `-∞` on `M`, and with `L = 1` the amplification `1 ⊗ S'`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_mapLCompletion_lt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
    [∀ x, InnerProductSpace ℂ (F x)] [∀ x, FiniteDimensional ℂ (F x)] [FiberBundle W F]
    [VectorBundle ℝ W F] [VectorBundle ℂ W F]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
    {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ y, NormedAddCommGroup (F₂ y)]
    [∀ y, InnerProductSpace ℂ (F₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)] [FiberBundle W₂ F₂]
    [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
    [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂]
    {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
    {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
    {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
    {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ W W₂) (π _ (ExternalTensor ℂ F F₂))}
    [∀ k, MemTrivializationAtlas (T₁ k)]
    {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
    {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ W W₂)}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1)
    (hψ₁ : ∀ p, ∑ k, (c₁ k).cutoffPullback (hc₁ k) (ψ₁ k) 1 p = 1)
    (hρψ₁ : ∀ k, ∀ z ∈ tsupport (ψ₁ k), ρ₁ k ((c₁ k).symm z) = 1)
    (L : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ)
    (L₂ : LpSection ℂ V₂ E₂ 2 ν →L[ℂ] LpSection ℂ W₂ F₂ 2 ν)
    (hL : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        L (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ w)
    (hL₂ : ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯,
      ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯,
        L₂ (ContMDiffSection.toLp 2 ν v) = ContMDiffSection.toLp 2 ν w)
    {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖(sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (hμ.prod hν)
              hψ₁ hρψ₁ : sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ 0 →L[ℂ]
                LpSection ℂ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) 2 (μ.prod ν)) ∘L
            sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ Q r 0 -
          ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := W) (V := F) (G := W₂) (W := F₂)
              (μ := μ) (ν := ν)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
            TensorProduct.mapLCompletion L L₂ ∘L
              (LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V) (V := E) (G := V₂) (W := E₂)
                (μ := μ) (ν := ν)).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
            sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
              hr.le‖ < ε := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- `U (L ⊗ L₂) U⁻¹` sends `[u] ⊠ [v]` to `[w] ⊠ [w']`, the class of the smooth section `w ⊠ w'`.
  refine exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_prodTmul hμ hν hE
    hE₂ hψ₀ hρψ₀ hψ₁ hρψ₁ _ (fun u v ↦ ?_) hr hε
  obtain ⟨w, hw⟩ := hL u
  obtain ⟨w', hw'⟩ := hL₂ v
  refine ⟨(w.externalTensorComplex w').prodEuclideanChartedSpace, ?_⟩
  rw [ContMDiffSection.toLp_eq_prodTmul w w' _ fun _ ↦ by simp]
  simp [LpSection.completedTensorProdEquiv_symm_prodTmul, hw, hw']

end Product

end TauCeti
