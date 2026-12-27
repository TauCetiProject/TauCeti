/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.ClassicalApproximation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ProductChart.Block

/-!
# Classical approximants of the even-to-odd block of an external product

Let `M` and `N` be compact manifolds, charted together on `ℝⁿ⁺ⁿ'` by the product charts
(`TauCeti.prodEuclideanChartedSpace`), let `E₀`, `E₁` be Hermitian bundles over `M` and `F₀`, `F₁`
Hermitian bundles over `N`, with smooth metrics. For operators `P : Γ(E₀) → Γ(E₁)` and
`Q : Γ(F₀) → Γ(F₁)` with formal adjoints `P†` and `Q†`, the even-to-odd block of the external
product `D_P ⊗ 1 + Γ ⊗ D_Q` is

`D⁺ = [[P ⊗ 1, -(1 ⊗ Q†)], [1 ⊗ Q, P† ⊗ 1]] : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`.

Its entries are not pseudodifferential operators on `M × N`. This file assembles, from the
approximations of the entries `P ⊗ 1` and `1 ⊗ Q` in operator norm from `H^m` to `H⁰`
(`TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt`
and its analogue for `1 ⊗ Q`), a block of classical operators of order `m` on `M × N` whose
entries approximate those of `D⁺` and whose principal symbol is positive relative to the uncut
block
`A = [[σ_P ⊗ 1, -(1 ⊗ σ_Q†)], [1 ⊗ σ_Q, σ_P† ⊗ 1]]`
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem`). These
are the classical approximants `D_ε⁺` of `D⁺` in the proof of the multiplicativity of the
equivariant index under external products.

## Main results

* `TauCeti.exists_blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_norm_sub_lt`: for
  every `δ > 0`, operators `X₁₁`, `X₁₂`, `X₂₁`, `X₂₂` on `M × N`, within `δ` of the entries
  `P ⊗ 1`, `1 ⊗ Q†`, `1 ⊗ Q`, `P† ⊗ 1` from `H^m` to `H⁰`, such that
  `[[X₁₁, -X₁₂], [X₂₁, X₂₂]]` is classical of order `m` with principal symbol positive relative
  to `A`.

## Implementation notes

As in `TauCeti.blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_of_sub_sum_sum_mem`,
the real structures of the fibres of the external products are instance arguments. The norm
approximations of the entries are proved for the restriction of scalars (`NormedSpace.toModule`,
definitionally `Module.complexToReal`), so the main theorem assumes that the real structures are
`Module.complexToReal`; for the standard instances these hypotheses hold by `rfl`. A hypothesis
`∀ p, IsScalarTower ℝ ℂ (ExternalTensor ℂ E₀ F₀ p)` could not replace them: its real scalar action
elaborates to `TensorProduct.leftHasSMul`, through the real structures of the factors, and not to
the instance argument.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

open Bundle Set Function
open scoped ContDiff Manifold TensorProduct Distributions InnerProductSpace

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

/-! ### The entries `P ⊗ 1` and `1 ⊗ Q` from `H^m` to `H⁰` -/

section Entries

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
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}

section Fst

variable {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ W V₂) (π _ (ExternalTensor ℂ F E₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ W V₂)}

/-- The case `r = m`, `q = 0` of
`TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt`,
for any real structures on the fibres of `E ⊠ E₂` and `F ⊠ E₂` equal to the restriction of
scalars. -/
private theorem norm_sub_sectionChartSobolevExtension_conicLift_rTensor_add_lt_zero
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {m : ℝ} (hm : 0 < m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V W m)
    (hP : P - ∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    {τ : ι' → Trivialization V₂ (π V₂ E₂)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1)
    [instE : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p)]
    [instF : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p)]
    (hinstE : instE = fun _ ↦ Module.complexToReal _)
    (hinstF : instF = fun _ ↦ Module.complexToReal _)
    [VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)]
    [VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)]
    [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂))]
    [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂))] :
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ m →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ 0),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
          ExternalTensor ℂ F E₂⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ F E₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ m σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ 0 σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
            ExternalTensor ℂ F E₂⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n₂))) {ε R : ℝ}
          (hε : 0 < ε) (hR₁ : 1 ≤ R), ε ≤ ε₀ → ε⁻¹ ≤ R →
            ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ ((∑ i, ∑ j,
              ((e i).prodEuclidean (e' j)).sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
                ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
                ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
                ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
                ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i)
                    (hτ j)))
                ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i)
                    (hτ j)))
                (((a i).rTensor V₂).conicLift ((WithLp.fstL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) + S)
              m 0‖ < δ := by
  subst hinstE hinstF
  intro T hT δ hδ
  obtain ⟨S, hS, ε₀, hε₀, key⟩ :=
    exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
    (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁)
    hE hE₂ hm hm le_rfl (sub_self m).ge he hE₀ hE₁ φ ψ a hP he' hτ hθ hθθ' hψ₀ hρψ₀ T hT hδ
  refine ⟨S, hS, ε₀, hε₀, fun χ f ε R hε hR₁ hεε₀ hR ↦ ?_⟩
  exact (norm_sub_rev T _).trans_lt (key χ f hε hR₁ hεε₀ hR)

end Fst

section Snd

variable {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V W₂) (π _ (ExternalTensor ℂ E F₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V W₂)}

/-- The case `r = m`, `q = 0` of
`TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_lTensor_add_sub_lt`,
for any real structures on the fibres of `E ⊠ E₂` and `E ⊠ F₂` equal to the restriction of
scalars. -/
private theorem norm_sub_sectionChartSobolevExtension_conicLift_lTensor_add_lt_zero
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {m : ℝ} (hm : 0 < m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    {τ₀ : ι → Trivialization V₂ (π V₂ E₂)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization W₂ (π W₂ F₂)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n₂ V₂ W₂ m)
    (hP : P - ∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i) (φ i) (ψ i)
      (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
      (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hEt : ∀ j, (e j).source ⊆ (t j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1)
    [instE : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p)]
    [instF : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p)]
    (hinstE : instE = fun _ ↦ Module.complexToReal _)
    (hinstF : instF = fun _ ↦ Module.complexToReal _)
    [VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)]
    [VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)]
    [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂))]
    [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂))] :
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ m →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ 0),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
          ExternalTensor ℂ E F₂⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] P u p.2 : ExternalTensor ℂ E F₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ m σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ 0 σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
            ExternalTensor ℂ E F₂⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n₂))) {ε R : ℝ}
          (hε : 0 < ε) (hR₁ : 1 ≤ R), ε ≤ ε₀ → ε⁻¹ ≤ R →
            ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ ((∑ i, ∑ j,
              ((e j).prodEuclidean (e' i)).sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
                ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
                ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
                ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
                ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hEt j)
                    (hτ₁ i)))
                ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hEt j)
                    (hτ₀ i)))
                (((b i).lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) + S)
              m 0‖ < δ := by
  subst hinstE hinstF
  intro T hT δ hδ
  obtain ⟨S, hS, ε₀, hε₀, key⟩ :=
    exists_norm_sectionChartSobolevExtension_conicLift_lTensor_add_sub_lt
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
    (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁)
    hE hE₂ hm hm le_rfl (sub_self m).ge he' hτ₀ hτ₁ φ ψ b hP he hEt hθ hθθ' hψ₀ hρψ₀ T hT hδ
  refine ⟨S, hS, ε₀, hε₀, fun χ f ε R hε hR₁ hεε₀ hR ↦ ?_⟩
  exact (norm_sub_rev T _).trans_lt (key χ f hε hR₁ hεε₀ hR)

end Snd

end Entries

/-! ### The block `D_ε⁺` -/

section Block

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

omit [CompactSpace M] [SecondCountableTopology M] [CompactSpace N] [SecondCountableTopology N]
  [ContinuousFiberNorm V₀ E₀] [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm W₀ F₀]
  [ContinuousFiberNorm W₁ F₁] in
/-- **The block of the approximations of the entries.** If `X₁₁`, `X₁₂`, `X₂₁` and `X₂₂` differ by
operators of order `-∞` from the sums of the product-chart quantizations which approximate
`P ⊗ 1`, `1 ⊗ Q†`, `1 ⊗ Q` and `P† ⊗ 1`, for `0 < ε ≤ 1`, then `[[X₁₁, -X₁₂], [X₂₁, X₂₂]]` is
classical of order `m` and its principal symbol is positive relative to the uncut block. -/
private theorem blockLinearMap_mem_and_re_inner_pos_of_eq_add
    {m : ℝ}
    -- chart decompositions of `P`, `P†` on `M` and of `Q`, `Q†` on `N`
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    {τ₀ : κ → Trivialization W₀ (π W₀ F₀)} [∀ j, MemTrivializationAtlas (τ₀ j)]
    {τ₁ : κ → Trivialization W₁ (π W₁ F₁)} [∀ j, MemTrivializationAtlas (τ₁ j)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (hF₀ : ∀ j, (e' j).source ⊆ (τ₀ j).baseSet) (hF₁ : ∀ j, (e' j).source ⊆ (τ₁ j).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (φ' ψ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
    {θ θ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {ϑ ϑ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ₀ : ∀ i x, 0 ≤ (e i).cutoffPullback (he i) (θ i) 1 x)
    (hθ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (θ i) 1 x = 1)
    (hθθ' : ∀ i, EqOn (θ' i) 1 (support (θ i)))
    (hϑ₀ : ∀ j y, 0 ≤ (e' j).cutoffPullback (he' j) (ϑ j) 1 y)
    (hϑ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (ϑ j) 1 y = 1)
    (hϑϑ' : ∀ j, EqOn (ϑ' j) 1 (support (ϑ j)))
    (a : ι → ClassicalSymbol n V₀ V₁ m) (a' : ι → ClassicalSymbol n V₁ V₀ m)
    (b : κ → ClassicalSymbol n' W₀ W₁ m) (b' : κ → ClassicalSymbol n' W₁ W₀ m)
    -- the principal symbols of the chart terms
    {σ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {ς : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (hσ : ∀ x ξ, ξ ≠ 0 → Bijective (σ x ξ)) (hς : ∀ y η, η ≠ 0 → Bijective (ς y η))
    (ha : ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i) (t₀ i)
      (t₁ i) (φ i) (ψ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) • σ x ξ)
    (ha' : ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i) (t₁ i)
      (t₀ i) (φ i) (ψ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₁ i)) (a' i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) • sectionSymbolAdjoint V₀ V₁ σ x ξ)
    (hb : ∀ j y η, sectionClassicalPrincipalSymbol m ((e' j).sectionChartQuantization (he' j)
      (τ₀ j) (τ₁ j) (φ' j) (ψ' j) (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₁ j))
      (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₀ j)) (b j)) y η =
        ((e' j).cutoffPullback (he' j) (ϑ j) 1 y : ℂ) • ς y η)
    (hb' : ∀ j y η, sectionClassicalPrincipalSymbol m ((e' j).sectionChartQuantization (he' j)
      (τ₁ j) (τ₀ j) (φ' j) (ψ' j) (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₀ j))
      (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₁ j)) (b' j)) y η =
        ((e' j).cutoffPullback (he' j) (ϑ j) 1 y : ℂ) • sectionSymbolAdjoint W₀ W₁ ς y η)
    (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hR : 1 ≤ R)
    {X₁₁ S₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
        ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀, ExternalTensor ℂ E₁ F₀⟯}
    {X₁₂ S₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
        ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀, ExternalTensor ℂ E₁ F₀⟯}
    {X₂₁ S₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
        ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁, ExternalTensor ℂ E₀ F₁⟯}
    {X₂₂ S₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
        ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁, ExternalTensor ℂ E₀ F₁⟯}
    (hX₁₁ : X₁₁ = (∑ i, ∑ j,
        ((e i).prodEuclidean (e' j)).sectionChartQuantization
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
          ((t₀ i).externalTensor ℂ (τ₀ j)) ((t₁ i).externalTensor ℂ (τ₀ j))
          ((e i).prodEuclideanCutoff (e' j) (φ i) (ϑ j))
          ((e i).prodEuclideanCutoff (e' j) (ψ i) (ϑ' j))
          ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
            (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i)
              (hF₀ j)))
          ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
            (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i)
              (hF₀ j)))
          (((a i).rTensor W₀).conicLift ((WithLp.fstL 2 ℝ _ _).comp
            (EuclideanSpace.finAddLinearIsometryEquivProd
              (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR)) + S₁₁)
    (hS₁₁ : S₁₁ ∈ sectionSmoothingPseudodifferentialOperators)
    (hX₁₂ : X₁₂ = (∑ i, ∑ j,
        ((e j).prodEuclidean (e' i)).sectionChartQuantization
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
          ((t₁ j).externalTensor ℂ (τ₁ i)) ((t₁ j).externalTensor ℂ (τ₀ i))
          ((e j).prodEuclideanCutoff (e' i) (θ j) (φ' i))
          ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ' i))
          ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
            (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ j)
              (hF₀ i)))
          ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
            (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ j)
              (hF₁ i)))
          (((b' i).lTensor V₁).conicLift ((WithLp.sndL 2 ℝ _ _).comp
            (EuclideanSpace.finAddLinearIsometryEquivProd
              (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR)) + S₁₂)
    (hS₁₂ : S₁₂ ∈ sectionSmoothingPseudodifferentialOperators)
    (hX₂₁ : X₂₁ = (∑ i, ∑ j,
        ((e j).prodEuclidean (e' i)).sectionChartQuantization
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
          ((t₀ j).externalTensor ℂ (τ₀ i)) ((t₀ j).externalTensor ℂ (τ₁ i))
          ((e j).prodEuclideanCutoff (e' i) (θ j) (φ' i))
          ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ' i))
          ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
            (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ j)
              (hF₁ i)))
          ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
            (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ j)
              (hF₀ i)))
          (((b i).lTensor V₀).conicLift ((WithLp.sndL 2 ℝ _ _).comp
            (EuclideanSpace.finAddLinearIsometryEquivProd
              (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR)) + S₂₁)
    (hS₂₁ : S₂₁ ∈ sectionSmoothingPseudodifferentialOperators)
    (hX₂₂ : X₂₂ = (∑ i, ∑ j,
        ((e i).prodEuclidean (e' j)).sectionChartQuantization
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
          ((t₁ i).externalTensor ℂ (τ₁ j)) ((t₀ i).externalTensor ℂ (τ₁ j))
          ((e i).prodEuclideanCutoff (e' j) (φ i) (ϑ j))
          ((e i).prodEuclideanCutoff (e' j) (ψ i) (ϑ' j))
          ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
            (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i)
              (hF₁ j)))
          ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
            (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i)
              (hF₁ j)))
          (((a' i).rTensor W₁).conicLift ((WithLp.fstL 2 ℝ _ _).comp
            (EuclideanSpace.finAddLinearIsometryEquivProd
              (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR)) + S₂₂)
    (hS₂₂ : S₂₂ ∈ sectionSmoothingPseudodifferentialOperators) :
    ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂ ∈
        sectionClassicalPseudodifferentialOperators m ∧
      ∀ (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ), ζ ≠ 0 →
        ∀ w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p, w ≠ 0 →
        0 < RCLike.re
          (⟪((((sectionLiftFstCotangentSymbol F₀ σ p ζ).coprod
                (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ ς) p ζ)).prod
              ((sectionLiftSndCotangentSymbol E₀ ς p ζ).coprod
                (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ σ) p ζ)) w).1 :
                E₁ p.1 ⊗[ℂ] F₀ p.2),
            (sectionClassicalPrincipalSymbol m
              (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂) p ζ w).1⟫_ℂ +
          ⟪((((sectionLiftFstCotangentSymbol F₀ σ p ζ).coprod
                (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ ς) p ζ)).prod
              ((sectionLiftSndCotangentSymbol E₀ ς p ζ).coprod
                (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ σ) p ζ)) w).2 :
                E₀ p.1 ⊗[ℂ] F₁ p.2),
            (sectionClassicalPrincipalSymbol m
              (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂) p ζ w).2⟫_ℂ) := by
  -- The entries differ from the sums by operators of order `-∞`, hence of order `m - 1`.
  have h₁₁ :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (m - 1) hS₁₁
  rw [← sub_eq_of_eq_add' hX₁₁] at h₁₁
  have h₂₂ :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (m - 1) hS₂₂
  rw [← sub_eq_of_eq_add' hX₂₂] at h₂₂
  -- The `1 ⊗ Q` sums run over the charts `(j, i)` of `N` and `M`; the block lemmas take them in
  -- the order `(i, j)`.
  have h₂₁ :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (m - 1) hS₂₁
  rw [← sub_eq_of_eq_add' hX₂₁, Finset.sum_comm] at h₂₁
  have h₁₂ := neg_mem <|
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (m - 1) hS₁₂
  rw [← sub_eq_of_eq_add' hX₁₂, neg_sub, ← neg_add_eq_sub X₁₂, Finset.sum_comm] at h₁₂
  exact ⟨blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_of_sub_sum_sum_mem he he'
      hE₀ hE₁ hF₀ hF₁ (φ := φ) (ψ := ψ) (θ := θ) (θ' := θ') (φ' := φ') (ψ' := ψ') (ϑ := ϑ)
      (ϑ' := ϑ') (a := a) (a' := a') (b := b) (b' := b') (χ := χ) (f := f) hε.ne' hR h₁₁ h₁₂ h₂₁
      h₂₂,
    fun p ζ hζ w hw ↦ re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem
      he he' hE₀ hE₁ hF₀ hF₁ (χ := χ) (f := f) hε.ne' hR hσ hς hθ₀ hθ hθθ' hϑ₀ hϑ hϑϑ' ha ha' hb hb'
      ((abs_of_pos hε).trans_le hε₁) h₁₁ h₁₂ h₂₁ h₂₂ hζ hw⟩

/-- **Classical approximants of the even-to-odd block of an external product.** On compact `M`
and `N`, let the Hermitian metrics of `E₀`, `E₁`, `F₀` and `F₁` be smooth, and let the real
structures of the fibres of the external products be the restriction of scalars. Let
`P : Γ(E₀) → Γ(E₁)` and `P' : Γ(E₁) → Γ(E₀)` differ by operators of order `-∞` from sums
`∑ᵢ Op_{eᵢ}(aᵢ)` and `∑ᵢ Op_{eᵢ}(a'ᵢ)` of chart quantizations of classical symbols of order
`m > 0` in common charts `eᵢ` of `M`, with principal symbols `θᵢ σ` and `θᵢ σ†` for weights
`θᵢ ≥ 0` adding up to `1` and `σ` bijective at nonzero covectors, as for an elliptic operator and
its formal adjoint; let `Q`, `Q'`, `bⱼ`, `b'ⱼ`, `ϑⱼ` and `ς` be the same data on `N`. Read the
sections of the four external products with chart and frame data of `M × N`, those of
`E₀ ⊠ F₀` and `E₁ ⊠ F₁` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them.

Let `A₁₁`, `A₁₂`, `A₂₁` and `A₂₂` be bounded operators from `H^m` to `H⁰` which act on pure
tensors as the entries `P ⊗ 1`, `1 ⊗ Q'`, `1 ⊗ Q` and `P' ⊗ 1` of
`D⁺ = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`. Then for every `δ > 0` there are operators
`X₁₁`, `X₁₂`, `X₂₁` and `X₂₂` on `M × N`, whose extensions from `H^m` to `H⁰` lie within `δ` of
`A₁₁`, `A₁₂`, `A₂₁` and `A₂₂`, such that `[[X₁₁, -X₁₂], [X₂₁, X₂₂]]` is a classical
pseudodifferential operator of order `m` whose principal symbol is positive relative to the uncut
block `A = [[σ ⊗ 1, -(1 ⊗ ς†)], [1 ⊗ ς, σ† ⊗ 1]]` at every nonzero covector `ζ`: for every
`w ≠ 0`, the orthogonal sum of the inner products of the components of `A w` and of
`σ_m(p, ζ) w` has positive real part. -/
theorem exists_blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_norm_sub_lt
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
    -- chart decompositions of `P`, `P†` on `M` and of `Q`, `Q†` on `N`
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    {τ₀ : κ → Trivialization W₀ (π W₀ F₀)} [∀ j, MemTrivializationAtlas (τ₀ j)]
    {τ₁ : κ → Trivialization W₁ (π W₁ F₁)} [∀ j, MemTrivializationAtlas (τ₁ j)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (hF₀ : ∀ j, (e' j).source ⊆ (τ₀ j).baseSet) (hF₁ : ∀ j, (e' j).source ⊆ (τ₁ j).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (φ' ψ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
    {θ θ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {ϑ ϑ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ₀ : ∀ i x, 0 ≤ (e i).cutoffPullback (he i) (θ i) 1 x)
    (hθ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (θ i) 1 x = 1)
    (hθθ' : ∀ i, EqOn (θ' i) 1 (support (θ i)))
    (hϑ₀ : ∀ j y, 0 ≤ (e' j).cutoffPullback (he' j) (ϑ j) 1 y)
    (hϑ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (ϑ j) 1 y = 1)
    (hϑϑ' : ∀ j, EqOn (ϑ' j) 1 (support (ϑ j)))
    (a : ι → ClassicalSymbol n V₀ V₁ m) (a' : ι → ClassicalSymbol n V₁ V₀ m)
    (b : κ → ClassicalSymbol n' W₀ W₁ m) (b' : κ → ClassicalSymbol n' W₁ W₀ m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯}
    {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯}
    (hP : P - ∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators)
    (hP' : P' - ∑ i, (e i).sectionChartQuantization (he i) (t₁ i) (t₀ i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₁ i)) (a' i) ∈
        sectionSmoothingPseudodifferentialOperators)
    (hQ : Q - ∑ j, (e' j).sectionChartQuantization (he' j) (τ₀ j) (τ₁ j) (φ' j) (ψ' j)
      (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₁ j))
      (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₀ j)) (b j) ∈
        sectionSmoothingPseudodifferentialOperators)
    (hQ' : Q' - ∑ j, (e' j).sectionChartQuantization (he' j) (τ₁ j) (τ₀ j) (φ' j) (ψ' j)
      (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₀ j))
      (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₁ j)) (b' j) ∈
        sectionSmoothingPseudodifferentialOperators)
    -- the principal symbols of the chart terms
    {σ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {ς : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (hσ : ∀ x ξ, ξ ≠ 0 → Bijective (σ x ξ)) (hς : ∀ y η, η ≠ 0 → Bijective (ς y η))
    (ha : ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i) (t₀ i)
      (t₁ i) (φ i) (ψ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) • σ x ξ)
    (ha' : ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i) (t₁ i)
      (t₀ i) (φ i) (ψ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₁ i)) (a' i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) • sectionSymbolAdjoint V₀ V₁ σ x ξ)
    (hb : ∀ j y η, sectionClassicalPrincipalSymbol m ((e' j).sectionChartQuantization (he' j)
      (τ₀ j) (τ₁ j) (φ' j) (ψ' j) (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₁ j))
      (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₀ j)) (b j)) y η =
        ((e' j).cutoffPullback (he' j) (ϑ j) 1 y : ℂ) • ς y η)
    (hb' : ∀ j y η, sectionClassicalPrincipalSymbol m ((e' j).sectionChartQuantization (he' j)
      (τ₁ j) (τ₀ j) (φ' j) (ψ' j) (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₀ j))
      (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₁ j)) (b' j)) y η =
        ((e' j).cutoffPullback (he' j) (ϑ j) 1 y : ℂ) • sectionSymbolAdjoint W₀ W₁ ς y η)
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
          toSectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0 w') →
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
          ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂ ∈
            sectionClassicalPseudodifferentialOperators m ∧
          ∀ (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ), ζ ≠ 0 →
            ∀ w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p, w ≠ 0 →
            0 < RCLike.re
              (⟪((((sectionLiftFstCotangentSymbol F₀ σ p ζ).coprod
                    (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ ς) p ζ)).prod
                  ((sectionLiftSndCotangentSymbol E₀ ς p ζ).coprod
                    (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ σ) p ζ)) w).1 :
                    E₁ p.1 ⊗[ℂ] F₀ p.2),
                (sectionClassicalPrincipalSymbol m
                  (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂) p ζ w).1⟫_ℂ +
              ⟪((((sectionLiftFstCotangentSymbol F₀ σ p ζ).coprod
                    (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ ς) p ζ)).prod
                  ((sectionLiftSndCotangentSymbol E₀ ς p ζ).coprod
                    (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ σ) p ζ)) w).2 :
                    E₀ p.1 ⊗[ℂ] F₁ p.2),
                (sectionClassicalPrincipalSymbol m
                  (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂) p ζ w).2⟫_ℂ) := by
  intro A₁₁ A₁₂ A₂₁ A₂₂ hA₁₁ hA₁₂ hA₂₁ hA₂₂ δ hδ
  -- Name the operator `S` of order `-∞` and the bound `ε₀` of each entry. (`choose` is used since
  -- destructuring these with `obtain` exceeds the heartbeat budget.)
  choose S₁₁ hS₁₁ ε₁₁ hε₁₁ k₁₁ using
    norm_sub_sectionChartSobolevExtension_conicLift_rTensor_add_lt_zero
      hgE₀ hgF₀ hm he hE₀ hE₁ φ ψ a hP he' hF₀ hϑ hϑϑ' hψ₀₀ hρψ₀₀ hr₀₀ hr₁₀ A₁₁ hA₁₁ hδ
  choose S₂₂ hS₂₂ ε₂₂ hε₂₂ k₂₂ using
    norm_sub_sectionChartSobolevExtension_conicLift_rTensor_add_lt_zero
      hgE₁ hgF₁ hm he hE₁ hE₀ φ ψ a' hP' he' hF₁ hϑ hϑϑ' hψ₁₁ hρψ₁₁ hr₁₁ hr₀₁ A₂₂ hA₂₂ hδ
  choose S₂₁ hS₂₁ ε₂₁ hε₂₁ k₂₁ using
    norm_sub_sectionChartSobolevExtension_conicLift_lTensor_add_lt_zero
      hgE₀ hgF₀ hm he' hF₀ hF₁ φ' ψ' b hQ he hE₀ hθ hθθ' hψ₀₀ hρψ₀₀ hr₀₀ hr₀₁ A₂₁ hA₂₁ hδ
  choose S₁₂ hS₁₂ ε₁₂ hε₁₂ k₁₂ using
    norm_sub_sectionChartSobolevExtension_conicLift_lTensor_add_lt_zero
      hgE₁ hgF₁ hm he' hF₁ hF₀ φ' ψ' b' hQ' he hE₁ hθ hθθ' hψ₁₁ hρψ₁₁ hr₁₁ hr₁₀ A₁₂ hA₁₂ hδ
  -- One `ε ≤ 1` serves all four entries.
  have hε : 0 < min (min ε₁₁ ε₂₂) (min (min ε₂₁ ε₁₂) 1) := by positivity
  have hε₁ : min (min ε₁₁ ε₂₂) (min (min ε₂₁ ε₁₂) 1) ≤ 1 := by simp
  have hR := (one_le_inv₀ hε).2 hε₁
  exact ⟨_, _, _, _, k₁₁ default default hε hR (by simp) le_rfl,
    k₁₂ default default hε hR (by simp) le_rfl, k₂₁ default default hε hR (by simp) le_rfl,
    k₂₂ default default hε hR (by simp) le_rfl,
    blockLinearMap_mem_and_re_inner_pos_of_eq_add he he' hE₀ hE₁ hF₀ hF₁ φ ψ φ' ψ' hθ₀ hθ hθθ' hϑ₀
      hϑ hϑϑ' a a' b b' hσ hς ha ha' hb hb' default default hε hε₁ hR rfl hS₁₁ rfl hS₁₂ rfl hS₂₁ rfl
      hS₂₂⟩

end Block

end TauCeti
