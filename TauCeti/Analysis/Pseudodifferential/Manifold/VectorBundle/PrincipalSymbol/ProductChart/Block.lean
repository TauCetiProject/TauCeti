/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Block
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ProductChart

/-!
# The block of the product-chart approximations is positive relative to the uncut block

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts (`TauCeti.prodEuclideanChartedSpace`), and let `E₀`, `E₁` over `M` and `F₀`, `F₁`
over `N` be Hermitian bundles. Let `P : Γ(E₀) → Γ(E₁)` and `P' : Γ(E₁) → Γ(E₀)` be classical
operators of order `m` on `M` whose principal symbols are `σ_P` and its fibrewise adjoint `σ_P†`, as
for a formal adjoint, and `Q : Γ(F₀) → Γ(F₁)`, `Q' : Γ(F₁) → Γ(F₀)` likewise on `N`. Split `P` and
`P'` over the same charts `eᵢ` of `M` with the same weights `ρᵢ`, and `Q` and `Q'` over the same
charts `e'ⱼ` of `N` with the same weights `ρ'ⱼ`, the weights being nonnegative and adding up to
`1`, so that the chart terms have principal symbols `ρᵢ σ_P`, `ρᵢ σ_P†`, `ρ'ⱼ σ_Q` and `ρ'ⱼ σ_Q†`.
On a compact manifold such splittings exist, with the same charts and weights for the operators in
both directions
(`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`).

The classical approximations of `P ⊗ 1`, `1 ⊗ Q'`, `1 ⊗ Q` and `P' ⊗ 1` on `M × N` are the sums,
over the pairs of charts `(eᵢ, e'ⱼ)`, of the chart quantizations in the product charts of the
lifts of the chart symbols, cut off near the axes of the two factors
(`TauCeti.ClassicalSymbol.conicLift`), each localized in the other factor by the weights of that
factor. Their block

`T = [[∑ Q_ε(P ⊗ 1), -∑ Q_ε(1 ⊗ Q')], [∑ Q_ε(1 ⊗ Q), ∑ Q_ε(P' ⊗ 1)]]`

from `Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁)` to `Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` (`ContMDiffSection.blockLinearMap`) is a
classical operator of order `m` on `M × N`. This file shows that when `σ_P` and `σ_Q` are bijective
at nonzero covectors, for every `0 < |ε| ≤ 1` the principal symbol of `T` is positive relative to
the uncut block `A = [[σ_P ⊗ 1, -(1 ⊗ σ_Q†)], [1 ⊗ σ_Q, σ_P† ⊗ 1]]` at every nonzero covector
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_eq_sum_sum_conicLift`):
for every `w ≠ 0`, the orthogonal sum of the inner products of the components of `A w` and
`σ_m(T) w` has positive real part.

The principal symbols of the four sums are `c₁ σ_P ⊗ 1`, `-c₂ 1 ⊗ σ_Q†`, `c₂ 1 ⊗ σ_Q` and
`c₁ σ_P† ⊗ 1`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`),
with the same scalar `c₁` for `P ⊗ 1` and `P' ⊗ 1` and the same `c₂` for `1 ⊗ Q` and `1 ⊗ Q'`,
because the two operators of each factor share their charts and weights. Both scalars are sums
over the pairs of charts with the weights `ρᵢ ρ'ⱼ`, and at every nonzero covector one of them is
positive on a nonzero component
(`TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`),
so the positivity of blocks of rescaled lifts applies
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos`). Positivity relative to
`A` is how the equivariant index of a Haar average of `T`, plus smoothing terms, is compared along
a continuous homotopy of symbols starting at `A`
(`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral`); the two
operators of a factor must share their weights, since a block `[[c₁ a, -c₂ b†], [c₂ b, c₁' a†]]`
with `c₁' ≠ c₁` need not be positive relative to `A`.

## Main results

* `TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_eq_sum_sum_conicLift`:
  the block of the product-chart approximations of `P ⊗ 1`, `1 ⊗ Q'`, `1 ⊗ Q` and `P' ⊗ 1` has
  principal symbol positive relative to the uncut block.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §2,
  p. 490 (the external product of symbols) and §9, pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q`
  on a product).
-/

public section

noncomputable section

open Bundle Function
open Bundle.Trivialization (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor)
open scoped ContDiff Distributions Manifold TensorProduct InnerProductSpace

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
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
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {m : ℝ}

omit [T2Space M] [T2Space N] in
/-- The scalars `c₁` and `c₂` of the entries of the block of
`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_eq_sum_sum_conicLift`:
for nonnegative weights `uᵢ` and `vⱼ` adding up to `1`, nonzero only when `p` lies in the chart
sources, at a nonzero covector `ζ` either `c₁ > 0` and the component `ξ` of `ζ` is nonzero, or
`c₂ > 0` and the component `η` is nonzero; here `A` and `B` are consequences of `ξ ≠ 0` and
`η ≠ 0`, such as the bijectivity of the symbols there. -/
private theorem sum_sum_mul_pos_and_or_sum_sum_mul_pos_and {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N) {p : M × N}
    {u : ι → ℝ} {v : κ → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ j, 0 ≤ v j) (hu : ∑ i, u i = 1)
    (hv : ∑ j, v j = 1) (hue : ∀ i, u i ≠ 0 → p.1 ∈ (e i).source)
    (hve : ∀ j, v j ≠ 0 → p.2 ∈ (e' j).source)
    (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) {A B : Prop}
    (hA : prodCotangentFst p ζ ≠ 0 → A) (hB : prodCotangentSnd p ζ ≠ 0 → B) :
    0 < ∑ i, ∑ j, u i * (v j *
        χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            ((prodCotangentFst p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
          (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            ((prodCotangentFst p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
            ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) ∧
        A ∨
      0 < ∑ i, ∑ j, v j * (u i *
        χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 /
          (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            ((prodCotangentFst p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
            ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) ∧
        B := by
  -- Some pair of charts carries positive weights at `p`.
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := 0) (g := u) (by simp [hu])
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := 0) (g := v) (by simp [hv])
  rcases prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos
      (fun i ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he i))
      (fun j ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he' j)) χ hε hε₁
      (u := fun i j ↦ u i * v j) (v := fun i j ↦ v j * u i)
      (fun i j ↦ mul_nonneg (hu0 i) (hv0 j)) (fun i j ↦ mul_nonneg (hv0 j) (hu0 i))
      ⟨i, j, mul_pos hi hj, mul_pos hj hi, hue i hi.ne', hve j hj.ne'⟩ hζ with
    ⟨hξ, hc⟩ | ⟨hη, hc⟩
  · exact .inl ⟨by simpa only [mul_assoc] using hc, hA hξ⟩
  · exact .inr ⟨by simpa only [mul_assoc] using hc, hB hη⟩

/-- **The block of the product-chart approximations is positive relative to the uncut block.** Let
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
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    {τ₀ : κ → Trivialization W₀ (π W₀ F₀)} [∀ j, MemTrivializationAtlas (τ₀ j)]
    {τ₁ : κ → Trivialization W₁ (π W₁ F₁)} [∀ j, MemTrivializationAtlas (τ₁ j)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (hF₀ : ∀ j, (e' j).source ⊆ (τ₀ j).baseSet) (hF₁ : ∀ j, (e' j).source ⊆ (τ₁ j).baseSet)
    {φ ψ ρ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {φ' ψ' ρ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hρ0 : ∀ i x, 0 ≤ (e i).cutoffPullback (he i) (ρ i) 1 x)
    (hρ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ρ i) 1 x = 1)
    (hφρ : ∀ i, ∀ z ∈ tsupport (ρ i), φ i z = 1)
    (hρ'0 : ∀ j y, 0 ≤ (e' j).cutoffPullback (he' j) (ρ' j) 1 y)
    (hρ' : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (ρ' j) 1 y = 1)
    (hφρ' : ∀ j, ∀ z ∈ tsupport (ρ' j), φ' j z = 1)
    {a : ι → ClassicalSymbol n V₀ V₁ m} {a' : ι → ClassicalSymbol n V₁ V₀ m}
    {b : κ → ClassicalSymbol n' W₀ W₁ m} {b' : κ → ClassicalSymbol n' W₁ W₀ m}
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
    (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0)
    (hε₁ : |ε| ≤ 1) (hR : 1 ≤ R)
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
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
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
          p ζ w).2⟫_ℂ) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  -- The cutoffs `φᵢ` and `φ'ⱼ` are `1` on the supports of the weights, so the products of cutoffs
  -- in the scalars of the principal symbols are the weights.
  have hθ := fun i x ↦
    (e i).cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset (he i) (hφρ i) x
  have hθ' := fun j y ↦
    (e' j).cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset (he' j) (hφρ' j) y
  -- The principal symbols of the four entries, with the scalars `c₁` of `P ⊗ 1` and `P' ⊗ 1` and
  -- `c₂` of `1 ⊗ Q` and `1 ⊗ Q'`.
  have h₁₁ := sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor he
    he' t₀ t₁ τ₀ _ _ (fun j ↦ ((e' j).symm_image_tsupport_subset_source (ρ' j)).trans (hF₀ j))
    (fun j ↦ ((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₀ j)) a χ f hε hR ha p ζ
  have h₂₂ := sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor he
    he' t₁ t₀ τ₁ _ _ (fun j ↦ ((e' j).symm_image_tsupport_subset_source (ρ' j)).trans (hF₁ j))
    (fun j ↦ ((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF₁ j)) a' χ f hε hR ha' p ζ
  have h₂₁ := sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor he
    he' t₀ τ₀ τ₁ _ _ (fun i ↦ ((e i).symm_image_tsupport_subset_source (ρ i)).trans (hE₀ i))
    (fun i ↦ ((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i)) b χ f hε hR hb p ζ
  have h₁₂ := (sectionClassicalPrincipalSymbol_neg p ζ).trans <| congrArg Neg.neg <|
    sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor he he' t₁ τ₁
      τ₀ _ _ (fun i ↦ ((e i).symm_image_tsupport_subset_source (ρ i)).trans (hE₁ i))
      (fun i ↦ ((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i)) b' χ f hε hR hb' p ζ
  rw [← hT₁₁] at h₁₁
  rw [← hT₁₂] at h₁₂
  rw [← hT₂₁] at h₂₁
  rw [← hT₂₂] at h₂₂
  refine re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos ?_ ?_ ?_ ?_ h₁₁ h₁₂ h₂₁ h₂₂
    ?_ ?_ ?_ hw
  -- The entries are sums of chart quantizations, hence classical of order `m`.
  · rw [hT₁₁]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        ..
  · rw [hT₁₂]; exact neg_mem <| Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        ..
  · rw [hT₂₁]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        ..
  · rw [hT₂₂]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        ..
  all_goals simp only [hθ, hθ']
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hρ0 i p.1) (mul_nonneg (hρ'0 j p.2) (χ.nonneg _))
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hρ'0 j p.2) (mul_nonneg (hρ0 i p.1) (χ.nonneg _))
  -- The weights vanish off the chart sources.
  exact sum_sum_mul_pos_and_or_sum_sum_mul_pos_and he he' (hρ0 · p.1) (hρ'0 · p.2) (hρ p.1)
    (hρ' p.2)
    (fun i h ↦ by_contra fun hx ↦ h ((e i).cutoffPullback_apply_of_notMem (he i) _ _ hx))
    (fun j h ↦ by_contra fun hy ↦ h ((e' j).cutoffPullback_apply_of_notMem (he' j) _ _ hy))
    χ hε hε₁ hζ (hσP _ _) (hσQ _ _)

end TauCeti
