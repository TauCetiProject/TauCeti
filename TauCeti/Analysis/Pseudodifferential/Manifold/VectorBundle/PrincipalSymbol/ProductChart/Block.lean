/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Block
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ProductChart

/-!
# The block of product-chart approximations is positive relative to the uncut block

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together by the product charts
(`TauCeti.prodEuclideanChartedSpace`), and let `E₀`, `E₁` over `M` and `F₀`, `F₁` over `N` be
Hermitian bundles. For operators `P : Γ(E₀) → Γ(E₁)` and `Q : Γ(F₀) → Γ(F₁)` with formal adjoints
`P†` and `Q†`, the even-to-odd block of `D = D_P ⊗ 1 + Γ ⊗ D_Q` is

`D⁺ = [[P ⊗ 1, -(1 ⊗ Q†)], [1 ⊗ Q, P† ⊗ 1]] : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`.

Its entries are not classical operators on `M × N`. Their classical approximations are built from
chart decompositions of the factors: if `P = ∑ᵢ Op_{eᵢ}(aᵢ)` and `P† = ∑ᵢ Op_{eᵢ}(a'ᵢ)` over the
same charts `eᵢ` of `M` with the same weights `θᵢ`, and `Q`, `Q†` likewise over charts `e'ⱼ` of `N`
with weights `ϑⱼ`, each entry is approximated by the sum over the pairs `(eᵢ, e'ⱼ)` of the
product-chart quantizations of the lifts `aᵢ ⊗ 1`, `1 ⊗ b'ⱼ`, `1 ⊗ bⱼ`, `a'ᵢ ⊗ 1`, cut off in a
small cone around the axis where the lifted factor has no frequency
(`TauCeti.ClassicalSymbol.conicLift`). In the entries of `P ⊗ 1` and `P† ⊗ 1` the factor `N` is
localized by the weights `ϑⱼ`, and in those of `1 ⊗ Q` and `1 ⊗ Q†` the factor `M` by the
weights `θᵢ`. Up to operators of order `m - 1`, such as the truncated smoothing residuals of the
factors, these four sums are the entries of the classical approximants `D_ε⁺` of `D⁺`.

This file proves that every such block is classical, and that its principal symbol is positive
relative to the uncut block `A = [[σ_P ⊗ 1, -(1 ⊗ σ_Q†)], [1 ⊗ σ_Q, σ_P† ⊗ 1]]` when `σ_P` and `σ_Q`
are invertible at nonzero covectors
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem`): at
every nonzero covector `ζ` and every `w ≠ 0`, the orthogonal sum of the inner products of the
components of `A w` and `σ_m(T)(p, ζ) w` has positive real part. This holds for every conic cutoff
`χ`, every `0 < |ε| ≤ 1` and every `R ≥ 1`.

The principal symbols of the four sums are `c₁ σ_P ⊗ 1`, `-c₂ 1 ⊗ σ_Q†`, `c₂ 1 ⊗ σ_Q` and
`c₁ σ_P† ⊗ 1`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`),
with the same nonnegative scalars `c₁` in the two entries of `P` and `c₂` in the two entries of
`Q`, because `P` and `P†`, and `Q` and `Q†`, are split with the same charts and weights. The
weights are those of both sums over the pair `(eᵢ, e'ⱼ)`, namely `θᵢ(x) ϑⱼ(y)`, since the second
cutoffs `θ'ᵢ` and `ϑ'ⱼ` are `1` on the supports of `θᵢ` and `ϑⱼ`. As the weights add up to `1`,
some pair of charts around every point carries a positive weight, so at every nonzero covector one
of `c₁ > 0` with `ξ ≠ 0` and `c₂ > 0` with `η ≠ 0` holds
(`TauCeti.pos_and_prodCotangentFst_ne_zero_or_pos_and_prodCotangentSnd_ne_zero_of_sum_eq_one`),
and the block is positive relative to `A`
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos`). Positivity relative to `A`
is the form in which the equivariant index of the Haar average of such a block is compared with
that of an operator with principal symbol `A` along a continuous homotopy
(`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral`).

Charts and weights with these properties exist on compact manifolds: the compact chart
decomposition splits an operator and its formal adjoint over the same charts with the same weights
(`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`).

## Main results

* `TauCeti.pos_and_prodCotangentFst_ne_zero_or_pos_and_prodCotangentSnd_ne_zero_of_sum_eq_one`:
  for partition-of-unity weights, one of the scalars `c₁`, `c₂` is positive on a factor where the
  covector is nonzero.
* `TauCeti.blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_of_sub_sum_sum_mem`: the
  block is a classical pseudodifferential operator of order `m`.
* `TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem`: its
  principal symbol is positive relative to the uncut block.
* `TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_eq_sum_sum_conicLift`:
  the special case where the entries are exactly the sums of the product-chart approximations.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

open Bundle Set Function
open Bundle.Trivialization (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor)
open scoped ContDiff Manifold TensorProduct InnerProductSpace Distributions

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

section Scalars

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N] [T2Space M] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]

/-- **For partitions of unity, one of the scalars of the product-chart approximations is
positive.** Let `θᵢ` be cutoffs in charts `eᵢ` of `M` whose pullbacks are nonnegative and add up to
`1`, `θ'ᵢ` cutoffs equal to `1` on their supports, and `ϑⱼ`, `ϑ'ⱼ` likewise in charts `e'ⱼ` of
`N`. At a covector `ζ` of `M × N` at `p`, with components `ξ` and `η` and frequencies `ξᵢ` and
`ηⱼ` in the charts, put

`c₁ = ∑ᵢ ∑ⱼ θᵢ(x) ϑⱼ(y) ϑ'ⱼ(y) χ(‖ξᵢ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²)))`,
`c₂ = ∑ᵢ ∑ⱼ ϑⱼ(y) θᵢ(x) θ'ᵢ(x) χ(‖ηⱼ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²)))`,

the scalars of the principal symbols of the sums of the product-chart approximations of `P ⊗ 1`
and `1 ⊗ Q` whose chart terms have weights `θᵢ` and `ϑⱼ`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`). If
`0 < |ε| ≤ 1`, then at every nonzero `ζ`, either `ξ ≠ 0` and `c₁ > 0`, or `η ≠ 0` and `c₂ > 0`. -/
theorem pos_and_prodCotangentFst_ne_zero_or_pos_and_prodCotangentSnd_ne_zero_of_sum_eq_one
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {θ θ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {ϑ ϑ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ₀ : ∀ i x, 0 ≤ (e i).cutoffPullback (he i) (θ i) 1 x)
    (hθ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (θ i) 1 x = 1)
    (hθθ' : ∀ i, EqOn (θ' i) 1 (support (θ i)))
    (hϑ₀ : ∀ j y, 0 ≤ (e' j).cutoffPullback (he' j) (ϑ j) 1 y)
    (hϑ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (ϑ j) 1 y = 1)
    (hϑϑ' : ∀ j, EqOn (ϑ' j) 1 (support (ϑ j))) (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0)
    (hε₁ : |ε| ≤ 1) {p : M × N} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
    (hζ : ζ ≠ 0) :
    (0 < ∑ i, ∑ j, (e i).cutoffPullback (he i) (θ i) 1 p.1 *
      ((e' j).cutoffPullback (he' j) (ϑ j) 1 p.2 * (e' j).cutoffPullback (he' j) (ϑ' j) 1 p.2 *
        χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            ((prodCotangentFst p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
          (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            ((prodCotangentFst p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
            ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) ∧
      prodCotangentFst p ζ ≠ 0) ∨
    (0 < ∑ i, ∑ j, (e' j).cutoffPullback (he' j) (ϑ j) 1 p.2 *
      ((e i).cutoffPullback (he i) (θ i) 1 p.1 * (e i).cutoffPullback (he i) (θ' i) 1 p.1 *
        χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 /
          (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            ((prodCotangentFst p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
            ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) ∧
      prodCotangentSnd p ζ ≠ 0) := by
  -- The second cutoffs are `1` on the supports of the first, so the weights of both sums over the
  -- pair `(eᵢ, e'ⱼ)` are `θᵢ(p.1) ϑⱼ(p.2)`, which add up to `1`.
  have hθθ'1 (i : ι) := (e i).cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset (he i)
    (fun z hz ↦ ((hθθ' i).closure (θ' i).continuous continuous_const) hz) p.1
  have hϑϑ'1 (j : κ) := (e' j).cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset
    (he' j) (fun z hz ↦ ((hϑϑ' j).closure (ϑ' j).continuous continuous_const) hz) p.2
  have h := pos_and_prodCotangentFst_ne_zero_or_pos_and_prodCotangentSnd_ne_zero
    (fun i ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he i))
    (fun j ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he' j)) χ hε hε₁
    (w := fun i j ↦ (e i).cutoffPullback (he i) (θ i) 1 p.1 *
      (e' j).cutoffPullback (he' j) (ϑ j) 1 p.2)
    (fun i j ↦ mul_nonneg (hθ₀ i _) (hϑ₀ j _))
    (by simp only [← Finset.sum_mul_sum, hθ, hϑ, mul_one, zero_lt_one])
    (fun i j hij ↦
      ⟨by_contra fun hx ↦ hij (by simp [(e i).cutoffPullback_apply_of_notMem (he i) _ _ hx]),
        by_contra fun hy ↦ hij (by simp [(e' j).cutoffPullback_apply_of_notMem (he' j) _ _ hy])⟩)
    hζ
  rcases h with ⟨h, hξ⟩ | ⟨h, hη⟩
  · refine .inl ⟨h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_), hξ⟩
    rw [hϑϑ'1, mul_assoc]
  · refine .inr ⟨h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_), hη⟩
    rw [hθθ'1, mul_assoc, mul_left_comm]

end Scalars

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N] [T2Space M] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  [IsManifold 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℝ W₀ F₀] [VectorBundle ℂ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℝ W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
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
  {m : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
  {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
  {τ₀ : κ → Trivialization W₀ (π W₀ F₀)} [∀ j, MemTrivializationAtlas (τ₀ j)]
  {τ₁ : κ → Trivialization W₁ (π W₁ F₁)} [∀ j, MemTrivializationAtlas (τ₁ j)]
  (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
  (hF₀ : ∀ j, (e' j).source ⊆ (τ₀ j).baseSet) (hF₁ : ∀ j, (e' j).source ⊆ (τ₁ j).baseSet)
  {φ ψ θ θ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {φ' ψ' ϑ ϑ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {a : ι → ClassicalSymbol n V₀ V₁ m} {a' : ι → ClassicalSymbol n V₁ V₀ m}
  {b : κ → ClassicalSymbol n' W₀ W₁ m} {b' : κ → ClassicalSymbol n' W₁ W₀ m}
  {χ : ConicCutoff} {f : FrequencyCutoff (CoordinateSpace (n + n'))} {ε R : ℝ} (hε : ε ≠ 0)
  (hR : 1 ≤ R)
  {T₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
    ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀, ExternalTensor ℂ E₁ F₀⟯}
  {T₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
    ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀, ExternalTensor ℂ E₁ F₀⟯}
  {T₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
    ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁, ExternalTensor ℂ E₀ F₁⟯}
  {T₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
    ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁, ExternalTensor ℂ E₀ F₁⟯}

omit [∀ x, FiniteDimensional ℂ (E₀ x)] [VectorBundle ℝ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [∀ x, FiniteDimensional ℂ (E₁ x)]
  [VectorBundle ℝ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [∀ y, FiniteDimensional ℂ (F₀ y)] [VectorBundle ℝ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n')] [∀ y, FiniteDimensional ℂ (F₁ y)]
  [VectorBundle ℝ W₁ F₁] [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n')] in
/-- **The block of product-chart approximations is classical.** Let `T = [[T₁₁, T₁₂], [T₂₁, T₂₂]]`
be an operator `Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` whose entries differ by operators of
order `m - 1` from the sums over the pairs of charts `(eᵢ, e'ⱼ)` of the product-chart
approximations of the chart terms: `Op_{eᵢ}(aᵢ) ⊗ 1` for `T₁₁`, `-(1 ⊗ Op_{e'ⱼ}(b'ⱼ))` for
`T₁₂`, `1 ⊗ Op_{e'ⱼ}(bⱼ)` for `T₂₁` and `Op_{eᵢ}(a'ᵢ) ⊗ 1` for `T₂₂`. Then `T` is a classical
pseudodifferential operator of order `m`. -/
theorem blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_of_sub_sum_sum_mem
    (h₁₁ : T₁₁ - (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₀ i).externalTensor ℂ (τ₀ j)) ((t₁ i).externalTensor ℂ (τ₀ j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (ϑ j))
        ((e i).prodEuclideanCutoff (e' j) (ψ i) (ϑ' j))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hF₀ j)))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hF₀ j)))
        (((a i).rTensor W₀).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) ∈
      sectionClassicalPseudodifferentialOperators (m - 1))
    (h₁₂ : T₁₂ + (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₁ i).externalTensor ℂ (τ₁ j)) ((t₁ i).externalTensor ℂ (τ₀ j))
        ((e i).prodEuclideanCutoff (e' j) (θ i) (φ' j))
        ((e i).prodEuclideanCutoff (e' j) (θ' i) (ψ' j))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hF₀ j)))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hF₁ j)))
        (((b' j).lTensor V₁).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) ∈
      sectionClassicalPseudodifferentialOperators (m - 1))
    (h₂₁ : T₂₁ - (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₀ i).externalTensor ℂ (τ₀ j)) ((t₀ i).externalTensor ℂ (τ₁ j))
        ((e i).prodEuclideanCutoff (e' j) (θ i) (φ' j))
        ((e i).prodEuclideanCutoff (e' j) (θ' i) (ψ' j))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hF₁ j)))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hF₀ j)))
        (((b j).lTensor V₀).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) ∈
      sectionClassicalPseudodifferentialOperators (m - 1))
    (h₂₂ : T₂₂ - (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₁ i).externalTensor ℂ (τ₁ j)) ((t₀ i).externalTensor ℂ (τ₁ j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (ϑ j))
        ((e i).prodEuclideanCutoff (e' j) (ψ i) (ϑ' j))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hF₁ j)))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hF₁ j)))
        (((a' i).rTensor W₁).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) ∈
      sectionClassicalPseudodifferentialOperators (m - 1)) :
    ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂ ∈
      sectionClassicalPseudodifferentialOperators m := by
  -- Each sum is classical of order `m`, and each entry is a sum plus an operator of order `m - 1`.
  have h₁₁' := sectionClassicalPseudodifferentialOperators_le (m := m) 1 (by norm_num) h₁₁
  have h₁₂' := sectionClassicalPseudodifferentialOperators_le (m := m) 1 (by norm_num) h₁₂
  have h₂₁' := sectionClassicalPseudodifferentialOperators_le (m := m) 1 (by norm_num) h₂₁
  have h₂₂' := sectionClassicalPseudodifferentialOperators_le (m := m) 1 (by norm_num) h₂₂
  rw [sub_eq_add_neg] at h₁₁' h₂₁' h₂₂'
  refine blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff.2
    ⟨(add_mem_cancel_right (neg_mem ?_)).1 h₁₁', (add_mem_cancel_right ?_).1 h₁₂',
      (add_mem_cancel_right (neg_mem ?_)).1 h₂₁', (add_mem_cancel_right (neg_mem ?_)).1 h₂₂'⟩ <;>
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      ..

/-- **The block of product-chart approximations is positive relative to the uncut block.** Let
`σ(x, ξ) : E₀ → E₁` and `ς(y, η) : F₀ → F₁` be invertible at nonzero covectors, such as the
principal symbols of elliptic operators `P` and `Q`. Let `Op_{eᵢ}(aᵢ)` and `Op_{eᵢ}(a'ᵢ)` be chart
terms on `M` with principal symbols `θᵢ σ` and `θᵢ σ†`, for weights `θᵢ ≥ 0` adding up to `1`, and
let `Op_{e'ⱼ}(bⱼ)` and `Op_{e'ⱼ}(b'ⱼ)` be chart terms on `N` with principal symbols `ϑⱼ ς` and
`ϑⱼ ς†`, for weights `ϑⱼ ≥ 0` adding up to `1`; let `θ'ᵢ` and `ϑ'ⱼ` be `1` on the supports of
`θᵢ` and `ϑⱼ`. Suppose the entries of `T = [[T₁₁, T₁₂], [T₂₁, T₂₂]]` differ by operators of order
`m - 1` from the sums of the product-chart approximations of `Op_{eᵢ}(aᵢ) ⊗ 1`,
`-(1 ⊗ Op_{e'ⱼ}(b'ⱼ))`, `1 ⊗ Op_{e'ⱼ}(bⱼ)` and `Op_{eᵢ}(a'ᵢ) ⊗ 1`, localized on the other factor
by `ϑⱼ`, `ϑ'ⱼ` and by `θᵢ`, `θ'ᵢ`, with `0 < |ε| ≤ 1`. Then `σ_m(T)` is positive relative to the
uncut block `A = [[σ ⊗ 1, -(1 ⊗ ς†)], [1 ⊗ ς, σ† ⊗ 1]]` at every nonzero covector `ζ`: for every
`w ≠ 0`, the orthogonal sum of the inner products of the components of `A w` and `σ_m(T)(p, ζ) w`
has positive real part. -/
theorem re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem
    {σ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {ς : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (hσ : ∀ x ξ, ξ ≠ 0 → Bijective (σ x ξ)) (hς : ∀ y η, η ≠ 0 → Bijective (ς y η))
    (hθ₀ : ∀ i x, 0 ≤ (e i).cutoffPullback (he i) (θ i) 1 x)
    (hθ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (θ i) 1 x = 1)
    (hθθ' : ∀ i, EqOn (θ' i) 1 (support (θ i)))
    (hϑ₀ : ∀ j y, 0 ≤ (e' j).cutoffPullback (he' j) (ϑ j) 1 y)
    (hϑ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (ϑ j) 1 y = 1)
    (hϑϑ' : ∀ j, EqOn (ϑ' j) 1 (support (ϑ j)))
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
    (hε₁ : |ε| ≤ 1)
    (h₁₁ : T₁₁ - (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₀ i).externalTensor ℂ (τ₀ j)) ((t₁ i).externalTensor ℂ (τ₀ j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (ϑ j))
        ((e i).prodEuclideanCutoff (e' j) (ψ i) (ϑ' j))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hF₀ j)))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hF₀ j)))
        (((a i).rTensor W₀).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) ∈
      sectionClassicalPseudodifferentialOperators (m - 1))
    (h₁₂ : T₁₂ + (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₁ i).externalTensor ℂ (τ₁ j)) ((t₁ i).externalTensor ℂ (τ₀ j))
        ((e i).prodEuclideanCutoff (e' j) (θ i) (φ' j))
        ((e i).prodEuclideanCutoff (e' j) (θ' i) (ψ' j))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hF₀ j)))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hF₁ j)))
        (((b' j).lTensor V₁).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) ∈
      sectionClassicalPseudodifferentialOperators (m - 1))
    (h₂₁ : T₂₁ - (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₀ i).externalTensor ℂ (τ₀ j)) ((t₀ i).externalTensor ℂ (τ₁ j))
        ((e i).prodEuclideanCutoff (e' j) (θ i) (φ' j))
        ((e i).prodEuclideanCutoff (e' j) (θ' i) (ψ' j))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hF₁ j)))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hF₀ j)))
        (((b j).lTensor V₀).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) ∈
      sectionClassicalPseudodifferentialOperators (m - 1))
    (h₂₂ : T₂₂ - (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₁ i).externalTensor ℂ (τ₁ j)) ((t₀ i).externalTensor ℂ (τ₁ j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (ϑ j))
        ((e i).prodEuclideanCutoff (e' j) (ψ i) (ϑ' j))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hF₁ j)))
        ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
          (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hF₁ j)))
        (((a' i).rTensor W₁).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) ∈
      sectionClassicalPseudodifferentialOperators (m - 1))
    {p : M × N} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hζ : ζ ≠ 0)
    {w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p} (hw : w ≠ 0) :
    0 < RCLike.re
      (⟪((((sectionLiftFstCotangentSymbol F₀ σ p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ ς) p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ ς p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ σ) p ζ)) w).1 :
            E₁ p.1 ⊗[ℂ] F₀ p.2),
        (sectionClassicalPrincipalSymbol m
          (ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂) p ζ w).1⟫_ℂ +
      ⟪((((sectionLiftFstCotangentSymbol F₀ σ p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ ς) p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ ς p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ σ) p ζ)) w).2 :
            E₀ p.1 ⊗[ℂ] F₁ p.2),
        (sectionClassicalPrincipalSymbol m
          (ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂) p ζ w).2⟫_ℂ) := by
  -- The entries are classical, with the principal symbols of the sums of the product-chart
  -- approximations, which are `c₁ σ ⊗ 1`, `-c₂ 1 ⊗ ς†`, `c₂ 1 ⊗ ς` and `c₁ σ† ⊗ 1`.
  obtain ⟨hT₁₁, hT₁₂, hT₂₁, hT₂₂⟩ :=
    blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff.1
      (blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_of_sub_sum_sum_mem he he' hE₀
        hE₁ hF₀ hF₁ hε hR h₁₁ h₁₂ h₂₁ h₂₂)
  have f₁₁ := (sectionClassicalPrincipalSymbol_eq_of_sub_mem_sub_one h₁₁ p ζ).trans
    (sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor he he' t₀ t₁
      τ₀ (fun i ↦ ((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (fun i ↦ ((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i))
      (fun j ↦ ((e' j).symm_image_tsupport_subset_source (ϑ j)).trans (hF₀ j))
      (fun j ↦ ((e' j).symm_image_tsupport_subset_source (ϑ' j)).trans (hF₀ j)) a χ f hε hR ha p ζ)
  have f₂₂ := (sectionClassicalPrincipalSymbol_eq_of_sub_mem_sub_one h₂₂ p ζ).trans
    (sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor he he' t₁ t₀
      τ₁ (fun i ↦ ((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
      (fun i ↦ ((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₁ i))
      (fun j ↦ ((e' j).symm_image_tsupport_subset_source (ϑ j)).trans (hF₁ j))
      (fun j ↦ ((e' j).symm_image_tsupport_subset_source (ϑ' j)).trans (hF₁ j)) a' χ f hε hR ha' p
      ζ)
  have f₂₁ := (sectionClassicalPrincipalSymbol_eq_of_sub_mem_sub_one h₂₁ p ζ).trans
    (sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor he he' t₀ τ₀
      τ₁ (fun j ↦ ((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₁ j))
      (fun j ↦ ((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₀ j))
      (fun i ↦ ((e i).symm_image_tsupport_subset_source (θ i)).trans (hE₀ i))
      (fun i ↦ ((e i).symm_image_tsupport_subset_source (θ' i)).trans (hE₀ i)) b χ f hε hR hb p ζ)
  have f₁₂ := ((sectionClassicalPrincipalSymbol_eq_of_sub_mem_sub_one
    ((sub_neg_eq_add T₁₂ _).symm ▸ h₁₂) p ζ).trans (sectionClassicalPrincipalSymbol_neg _ _)).trans
    (congrArg Neg.neg
    (sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor he he' t₁ τ₁
      τ₀ (fun j ↦ ((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₀ j))
      (fun j ↦ ((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₁ j))
      (fun i ↦ ((e i).symm_image_tsupport_subset_source (θ i)).trans (hE₁ i))
      (fun i ↦ ((e i).symm_image_tsupport_subset_source (θ' i)).trans (hE₁ i)) b' χ f hε hR hb' p
      ζ))
  -- The scalars are nonnegative, and one of them is positive on a factor where `ζ` is nonzero.
  refine re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos hT₁₁ hT₁₂ hT₂₁ hT₂₂ f₁₁ f₁₂
    f₂₁ f₂₂ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ₀ i _)
      (mul_nonneg ?_ (χ.nonneg _)))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hϑ₀ j _)
      (mul_nonneg ?_ (χ.nonneg _))) ?_ hw
  -- `ϑ'ⱼ` is `1` on the support of `ϑⱼ`, so `ϑⱼ ϑ'ⱼ = ϑⱼ`, and likewise for `θᵢ θ'ᵢ`.
  · exact (hϑ₀ j _).trans_eq ((e' j).cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset
      (he' j) (fun z hz ↦ ((hϑϑ' j).closure (ϑ' j).continuous continuous_const) hz) _).symm
  · exact (hθ₀ i _).trans_eq ((e i).cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset
      (he i) (fun z hz ↦ ((hθθ' i).closure (θ' i).continuous continuous_const) hz) _).symm
  · rcases pos_and_prodCotangentFst_ne_zero_or_pos_and_prodCotangentSnd_ne_zero_of_sum_eq_one
        he he' hθ₀ hθ hθθ' hϑ₀ hϑ hϑϑ' χ hε hε₁ hζ with ⟨hpos, hξ⟩ | ⟨hpos, hη⟩
    · exact .inl ⟨hpos, hσ _ _ hξ⟩
    · exact .inr ⟨hpos, hς _ _ hη⟩

/-- **The block of the product-chart approximations is positive relative to the uncut block**,
when its entries are exactly the sums of the product-chart approximations and the second cutoffs
are the cutoffs of the chart terms; a special case of
`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem`. Let
`eᵢ` be charts of `M` with nonnegative weights `ρᵢ` adding up to `1` and cutoffs `φᵢ = 1` on their
supports, and let `Op_{eᵢ}(aᵢ) : Γ(E₀) → Γ(E₁)` and `Op_{eᵢ}(a'ᵢ) : Γ(E₁) → Γ(E₀)` be chart terms
with principal symbols `ρᵢ σ_P` and `ρᵢ σ_P†`, as for the chart decompositions of an operator `P`
and of its formal adjoint over the same charts. Let `e'ⱼ`, `ρ'ⱼ`, `φ'ⱼ`, `bⱼ` and `b'ⱼ` be the same
data on `N` for `σ_Q` and `σ_Q†`. Let `T` be the block

`[[∑ᵢ ∑ⱼ Q_ε(aᵢ ⊗ 1), -∑ᵢ ∑ⱼ Q_ε(1 ⊗ b'ⱼ)], [∑ᵢ ∑ⱼ Q_ε(1 ⊗ bⱼ), ∑ᵢ ∑ⱼ Q_ε(a'ᵢ ⊗ 1)]]`

of the chart quantizations in the product charts `eᵢ × e'ⱼ` of the lifts of the chart symbols cut
off near the axes (`TauCeti.ClassicalSymbol.conicLift`), localized in `N` by `ρ'ⱼ` and `φ'ⱼ`
for the lifts from `M` and in `M` by `ρᵢ` and `φᵢ` for the lifts from `N`. If `σ_P` and `σ_Q` are
bijective at nonzero covectors and `0 < |ε| ≤ 1`, then at every nonzero covector `ζ` of `M × N`
the principal symbol of `T` is positive relative to the uncut block
`A = [[σ_P ⊗ 1, -(1 ⊗ σ_Q†)], [1 ⊗ σ_Q, σ_P† ⊗ 1]]`: for every `w ≠ 0`, the orthogonal sum of the
inner products of the components of `A w` and `σ_m(T)(p, ζ) w` has positive real part. -/
theorem re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_eq_sum_sum_conicLift
    {ρ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {ρ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hρ0 : ∀ i x, 0 ≤ (e i).cutoffPullback (he i) (ρ i) 1 x)
    (hρ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ρ i) 1 x = 1)
    (hφρ : ∀ i, ∀ z ∈ tsupport (ρ i), φ i z = 1)
    (hρ'0 : ∀ j y, 0 ≤ (e' j).cutoffPullback (he' j) (ρ' j) 1 y)
    (hρ' : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (ρ' j) 1 y = 1)
    (hφρ' : ∀ j, ∀ z ∈ tsupport (ρ' j), φ' j z = 1)
    {σP : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {σQ : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i) (t₀ i)
      (t₁ i) (φ i) (ψ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) x ξ =
        ((e i).cutoffPullback (he i) (ρ i) 1 x : ℂ) • σP x ξ)
    (ha' : ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i)
      (t₁ i) (t₀ i) (φ i) (ψ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₁ i)) (a' i)) x ξ =
        ((e i).cutoffPullback (he i) (ρ i) 1 x : ℂ) • sectionSymbolAdjoint V₀ V₁ σP x ξ)
    (hb : ∀ j y η, sectionClassicalPrincipalSymbol m ((e' j).sectionChartQuantization (he' j)
      (τ₀ j) (τ₁ j) (φ' j) (ψ' j) (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₁ j))
      (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₀ j)) (b j)) y η =
        ((e' j).cutoffPullback (he' j) (ρ' j) 1 y : ℂ) • σQ y η)
    (hb' : ∀ j y η, sectionClassicalPrincipalSymbol m ((e' j).sectionChartQuantization (he' j)
      (τ₁ j) (τ₀ j) (φ' j) (ψ' j) (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₀ j))
      (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₁ j)) (b' j)) y η =
        ((e' j).cutoffPullback (he' j) (ρ' j) 1 y : ℂ) • sectionSymbolAdjoint W₀ W₁ σQ y η)
    (hσP : ∀ x ξ, ξ ≠ 0 → Bijective (σP x ξ)) (hσQ : ∀ y η, η ≠ 0 → Bijective (σQ y η))
    (hε₁ : |ε| ≤ 1)
    (hT₁₁ : T₁₁ =
      ∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₀ i).externalTensor ℂ (τ₀ j)) ((t₁ i).externalTensor ℂ (τ₀ j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (ρ' j))
        ((e i).prodEuclideanCutoff (e' j) (ψ i) (φ' j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e' j).symm_image_tsupport_subset_source (ρ' j)).trans (hF₀ j)))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i))
          (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₀ j)))
        (((a i).rTensor W₀).conicLift
          ((WithLp.fstL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR))
    (hT₁₂ : T₁₂ =
      -∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₁ i).externalTensor ℂ (τ₁ j)) ((t₁ i).externalTensor ℂ (τ₀ j))
        ((e i).prodEuclideanCutoff (e' j) (ρ i) (φ' j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (ψ' j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (((e i).symm_image_tsupport_subset_source (ρ i)).trans (hE₁ i))
          (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₀ j)))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₁ j)))
        (((b' j).lTensor V₁).conicLift
          ((WithLp.sndL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR))
    (hT₂₁ : T₂₁ =
      ∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₀ i).externalTensor ℂ (τ₀ j)) ((t₀ i).externalTensor ℂ (τ₁ j))
        ((e i).prodEuclideanCutoff (e' j) (ρ i) (φ' j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (ψ' j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (((e i).symm_image_tsupport_subset_source (ρ i)).trans (hE₀ i))
          (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₁ j)))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
          (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hF₀ j)))
        (((b j).lTensor V₀).conicLift
          ((WithLp.sndL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR))
    (hT₂₂ : T₂₂ =
      ∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₁ i).externalTensor ℂ (τ₁ j)) ((t₀ i).externalTensor ℂ (τ₁ j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (ρ' j))
        ((e i).prodEuclideanCutoff (e' j) (ψ i) (φ' j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
          (((e' j).symm_image_tsupport_subset_source (ρ' j)).trans (hF₁ j)))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₁ i))
          (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₁ j)))
        (((a' i).rTensor W₁).conicLift
          ((WithLp.fstL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd
            (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR))
    {p : M × N}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hζ : ζ ≠ 0)
    {w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p} (hw : w ≠ 0) :
    0 < RCLike.re
      (⟪((((sectionLiftFstCotangentSymbol F₀ σP p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ σQ) p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ σQ p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ σP) p ζ)) w).1 :
            E₁ p.1 ⊗[ℂ] F₀ p.2),
        (sectionClassicalPrincipalSymbol m (ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂)
          p ζ w).1⟫_ℂ +
      ⟪((((sectionLiftFstCotangentSymbol F₀ σP p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ σQ) p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ σQ p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ σP) p ζ)) w).2 :
            E₀ p.1 ⊗[ℂ] F₁ p.2),
        (sectionClassicalPrincipalSymbol m (ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂)
          p ζ w).2⟫_ℂ) :=
  re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem (χ := χ) (f := f)
    he he' hE₀ hE₁ hF₀ hF₁ hε hR hσP hσQ hρ0 hρ (fun i z hz ↦ hφρ i z (subset_tsupport _ hz))
    hρ'0 hρ' (fun j z hz ↦ hφρ' j z (subset_tsupport _ hz)) ha ha' hb hb' hε₁
    (by subst hT₁₁; simp) (by subst hT₁₂; simp) (by subst hT₂₁; simp) (by subst hT₂₂; simp) hζ hw

end TauCeti
