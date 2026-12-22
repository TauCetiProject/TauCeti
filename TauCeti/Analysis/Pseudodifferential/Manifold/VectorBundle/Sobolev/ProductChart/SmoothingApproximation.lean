/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank.Approximation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.Amplification
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor

/-!
# Amplified operators of order `0` are norm limits of operators of order `-∞` from `H^r(M × N)`

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ²`, charted together on `ℝⁿ⁺ⁿ²` by
the product charts (`TauCeti.prodEuclideanChartedSpace`), and let `E`, `F` be Hermitian bundles over
`M` and `E₂`, `F₂` Hermitian bundles over `N`, the metrics of `E` and `E₂` smooth. For classical
pseudodifferential operators `A : Γ(E) → Γ(F)` and `A₂ : Γ(E₂) → Γ(F₂)` of order `0`, such as an
operator of order `-∞` and the identity, the tensor product

`A ⊗ A₂ : H^r(M × N; E ⊠ E₂) → H^q(M × N; F ⊠ F₂)`, `r ≥ 0 ≥ q`,

sending `u ⊠ v` to `A u ⊠ A₂ v`
(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero`), need not be
a pseudodifferential operator on `M × N`, for instance when `A` is a nonzero operator of order `-∞`
and `A₂` the identity: its symbol does not decay in the frequency of the second factor. This file
shows that for `r > 0` it is nevertheless a limit in operator norm of the extensions to these
Sobolev spaces of operators of order `-∞` on `M × N`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul`).

For an elliptic `P : Γ(E₀) → Γ(E₁)` of order `1` on `M`, the chart decomposition
`P = ∑ᵢ Op_{eᵢ}(aᵢ) + S` leaves a remainder `S` of order `-∞`
(`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`).
Amplified to `M × N`, the chart terms are approximated from `H¹(M × N)` by classical operators of
order `1` on `M × N` (`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le`),
and the remainder `S ⊗ 1`, from `H¹(M × N)` to `L²(M × N)`, by the operators of order `-∞` of this
file. These are the two parts of an approximation of the entries `P ⊗ 1` and `1 ⊗ Q` of the
even-to-odd block of the external product `D_P ⊗ 1 + Γ ⊗ D_Q` by classical operators of order `1` on
`M × N`; this file does not combine them. Such approximations are the input of the comparison of
the equivariant index of that block with that of a quantization of the cut-off external product,
`TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`.

## The argument

The same tensor product of order `0` acts from `H⁰(M × N; E ⊠ E₂)`, and `H⁰` is `L²(E ⊠ E₂, μ)`
for any finite measure `μ` with a smooth positive density
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`), which exists on a compact manifold
(`TauCeti.exists_hasSmoothPositiveDensity`). So `A ⊗ A₂` on `H^r` is a bounded operator
`B : L²(E ⊠ E₂, μ) → H^q(M × N; F ⊠ F₂)` composed with the inclusion `H^r ⊆ L²`, as both agree on
the pure tensors `u ⊠ v`, which span a dense subspace of `H^r`
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`). The general approximation
theorem `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_comp_lt` applies
to `B`. The measure is only an auxiliary choice and does not appear in the statement.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product, and the approximation of their
  bounded terms by finite-rank operators).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct Distributions

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [∀ x, FiniteDimensional ℂ (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ y, NormedAddCommGroup (F₂ y)]
  [∀ y, InnerProductSpace ℂ (F₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)] [FiberBundle W₂ F₂]
  [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V V₂)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ W W₂) (π _ (ExternalTensor ℂ F F₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ W W₂)}

section Measure

variable [IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)] [MeasurableSpace (M × N)]
  [BorelSpace (M × N)] {μ : Measure (M × N)} [IsFiniteMeasure μ]

omit [Fintype ι₀] in
include T₀ hρ₀ b₀ in
/-- The tensor product `A ⊗ A₂` of operators of order `0` acts from `L²(E ⊠ E₂, μ)`, through
`H⁰(M × N; E ⊠ E₂) = L²(E ⊠ E₂, μ)`. -/
private theorem exists_continuousLinearMap_lpSection_toLp_eq_tmul_of_mem_zero [Finite ι₀]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace (n + n₂)) μ)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {A₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hA : A ∈ sectionClassicalPseudodifferentialOperators 0)
    (hA₂ : A₂ ∈ sectionClassicalPseudodifferentialOperators 0)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {q : ℝ} (hq : q ≤ 0) :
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
    ∃ B : LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 μ →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂,
          ExternalTensor ℂ F F₂⟯)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (A u p.1 ⊗ₜ[ℂ] A₂ v p.2 : ExternalTensor ℂ F F₂ p)) →
        B (ContMDiffSection.toLp 2 μ σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ' := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := Fintype.ofFinite ι₀
  obtain ⟨T', hT'⟩ :=
    TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) A A₂ hA hA₂ hψ₀ hρψ₀ le_rfl hq
  refine ⟨T' ∘L ((sectionChartSobolevSpaceZeroEquivLpSection μ hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hμ hψ₀
    hρψ₀).symm : _ →L[ℂ] _), fun σ σ' u v hσ hσ' ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp, hT' σ σ' u v hσ hσ']

/-- The conclusion of
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul`
for a fixed measure `μ` and a fixed action `B` of `A ⊗ A₂` from `L²(E ⊠ E₂, μ)`. -/
private theorem exists_mem_sectionSmoothingPseudodifferentialOperators_of_lpSection
    (hμ : HasSmoothPositiveDensity (CoordinateSpace (n + n₂)) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {A₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 0 < r) :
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
    ∀ (B : LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 μ →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q)
      (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂,
          ExternalTensor ℂ F F₂⟯)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (A u p.1 ⊗ₜ[ℂ] A₂ v p.2 : ExternalTensor ℂ F F₂ p)) →
        B (ContMDiffSection.toLp 2 μ σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂,
          ExternalTensor ℂ F F₂⟯)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (A u p.1 ⊗ₜ[ℂ] A₂ v p.2 : ExternalTensor ℂ F F₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯,
          Q ∈ sectionSmoothingPseudodifferentialOperators ∧
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ Q r q - T‖ <
              δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro B T hB hT δ hδ
  have hσ' (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
      (p : M × N) : ((A u).externalTensorComplex (A₂ v)).prodEuclideanChartedSpace p =
        (A u p.1 ⊗ₜ[ℂ] A₂ v p.2 : ExternalTensor ℂ F F₂ p) := by
    simp
  -- `T = B ι`: both agree on pure tensors.
  have hTB : T = B ∘L sectionChartSobolevToLpSection μ hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hμ hψ₀ hρψ₀ hr.le := by
    refine ContinuousLinearMap.ext_on
      (dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r) ?_
    rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩
    rw [hT σ _ u v hσ (hσ' u v), ContinuousLinearMap.comp_apply,
      sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hB σ _ u v hσ (hσ' u v)]
  obtain ⟨Q, hQ, hQT⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_comp_lt
      (t := T₀) (hρ := hρ₀) (b := b₀) (t' := T₁) (hχ := hρ₁) (b' := b₁) hμ
      (IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace hE hE₂)
      hψ₀ hρψ₀ hr B hδ
  exact ⟨Q, hQ, hTB ▸ hQT⟩

end Measure

/-- **Amplified operators of order `0` are norm limits of operators of order `-∞` from positive
Sobolev order.** On compact `M` and `N`, let `A : Γ(E) → Γ(F)` and `A₂ : Γ(E₂) → Γ(F₂)` be classical
pseudodifferential operators of order `0` between Hermitian bundles, the metrics of `E` and `E₂`
smooth, for instance an operator `S` of order `-∞` and the identity. Read the sections of `E ⊠ E₂`
and of `F ⊠ F₂` over `M × N` with chart and frame data of `M × N`, those of `E ⊠ E₂` with cutoffs
adding up to `1` and frame cutoffs equal to `1` over them. Let `r > 0`, `q ≤ 0` and let
`T : H^r(M × N; E ⊠ E₂) → H^q(M × N; F ⊠ F₂)` be a continuous linear map sending every pure tensor
`u ⊠ v` to `A u ⊠ A₂ v`, such as the tensor product of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero`. Then for every
`δ > 0` there is an operator `Q` of order `-∞` from `E ⊠ E₂` to `F ⊠ F₂` whose extension
`H^r → H^q` lies within `δ` of `T` in operator norm.

For `A = S` and `A₂ = 1` this approximates the amplification `S ⊗ 1` of the smoothing remainder of
a factor of the external product `D_P ⊗ 1 + Γ ⊗ D_Q` from `H¹(M × N)` to `L²(M × N)`, and for
`A = 1` and `A₂ = S` the amplification `1 ⊗ S`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {A₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hA : A ∈ sectionClassicalPseudodifferentialOperators 0)
    (hA₂ : A₂ ∈ sectionClassicalPseudodifferentialOperators 0)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 0 < r)
    (hq : q ≤ 0) :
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
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂,
          ExternalTensor ℂ F F₂⟯)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (A u p.1 ⊗ₜ[ℂ] A₂ v p.2 : ExternalTensor ℂ F F₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯,
          Q ∈ sectionSmoothingPseudodifferentialOperators ∧
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ Q r q - T‖ <
              δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T hT δ hδ
  -- A finite measure on `M × N` with a smooth positive density.
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N) ∞
  let : MeasurableSpace (M × N) := borel (M × N)
  have : BorelSpace (M × N) := ⟨rfl⟩
  obtain ⟨μ, hμ, _⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace (n + n₂))
    (M := M × N)
  -- `A ⊗ A₂` acts from `L²(E ⊠ E₂, μ)`.
  obtain ⟨B, hB⟩ := exists_continuousLinearMap_lpSection_toLp_eq_tmul_of_mem_zero (T₀ := T₀)
    (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hμ
    hA hA₂ hψ₀ hρψ₀ hq
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_of_lpSection hμ hE hE₂ hψ₀ hρψ₀ hr B
    T hB hT hδ

end TauCeti
