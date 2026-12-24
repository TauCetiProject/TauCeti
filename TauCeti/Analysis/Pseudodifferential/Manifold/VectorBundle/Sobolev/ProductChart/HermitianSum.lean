/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Uncut
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.HermitianSum
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.BlockApproximation

/-!
# Classical approximants of the even-to-odd block between orthogonal sums of bundles

Let `M` and `N` be compact manifolds, charted together on `ℝⁿ⁺ⁿ'` by the product charts
(`TauCeti.prodEuclideanChartedSpace`), let `E₀`, `E₁` be Hermitian bundles over `M` and `F₀`, `F₁`
Hermitian bundles over `N`, with smooth metrics, and let `P : Γ(E₀) → Γ(E₁)` and
`Q : Γ(F₀) → Γ(F₁)` be elliptic classical pseudodifferential operators of order `m > 0` with formal
adjoints `P'` and `Q'`. The even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` sends the section
`(u ⊠ u', s ⊠ s')` of the orthogonal sum `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to
`(P u ⊠ u' - s ⊠ Q' s', u ⊠ Q u' + P' s ⊠ s')`. It is not a pseudodifferential operator on `M × N`,
since its entries `P ⊗ 1` and `1 ⊗ Q` differentiate along one factor only.

This file shows that every bounded operator
`T : H^m(M × N; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` with these values is a limit, in
operator norm `H^m → L²`, of classical pseudodifferential operators of order `m` between the
orthogonal sums whose principal symbols are positive relative to the uncut external product
`A = A(σ_P, σ_P†, σ_Q, σ_Q†)` (`TauCeti.sectionUncutExternalProductCotangentSymbol`):
`0 < re ⟪A(p, ζ) v, σ_m(X)(p, ζ) v⟫` for every nonzero covector `ζ` and every `v ≠ 0`.
These are the hypotheses on the approximants in
`TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`,
which compares the equivariant index of such a `T`, when it is closed, equivariant and Fredholm,
with that of an equivariant operator whose principal symbol is the cut-off external product.

The operator `T` splits into four entries between the Sobolev spaces of the summands
(`TauCeti.exists_entries_forall_norm_comp_sectionChartSobolevExtension_sub_lt`), which on pure
tensors are `P ⊗ 1`, `-(1 ⊗ Q')`, `1 ⊗ Q` and `P' ⊗ 1`. Those are approximated by
`TauCeti.exists_blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_norm_sub_lt`, for
decompositions of `P` and `P'`, and of `Q` and `Q'`, into chart quantizations over the same charts.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_norm_sub_lt_and_re_inner_uncut_pos`: for every `δ > 0`,
  a classical operator of order `m` within `δ` of `T` whose principal symbol is positive relative to
  the uncut external product.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols) and §9, pp. 526–530 (the operators `P ⊗ 1` and
  `1 ⊗ Q` on a product and their approximation by pseudodifferential operators).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Function
open scoped ContDiff Manifold TensorProduct Distributions InnerProductSpace

namespace TauCeti

/-! ### Entries of block operators between orthogonal sums -/

section Generic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁]
  [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ x, NormedAddCommGroup (F₁ x)]
  [∀ x, InnerProductSpace ℂ (F₁ x)] [FiberBundle W₁ F₁] [VectorBundle ℝ W₁ F₁]
  [VectorBundle ℂ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n)]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : M → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂]
  [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n)]
  {ι₁ κ₁ : Type*} [Fintype ι₁] [Fintype κ₁] {e₁ : ι₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ)} {t₁ : ι₁ → Trivialization V₁ (π V₁ E₁)}
  [∀ i, MemTrivializationAtlas (t₁ i)] {ρ₁ : ι₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet} {b₁ : Module.Basis κ₁ ℂ V₁}
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂] {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : ι₂ → Trivialization V₂ (π V₂ E₂)}
  [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis κ₂ ℂ V₂}
  {ι'₁ κ'₁ : Type*} [Fintype ι'₁] [Fintype κ'₁]
  {e'₁ : ι'₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'₁ : ∀ i, e'₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₁ : ∀ i, 𝓓(⟨(e'₁ i).target, (e'₁ i).open_target⟩, ℝ)} {t'₁ : ι'₁ → Trivialization W₁ (π W₁ F₁)}
  [∀ i, MemTrivializationAtlas (t'₁ i)] {χ₁ : ι'₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₁ : ∀ i, tsupport (χ₁ i) ⊆ (t'₁ i).baseSet} {b'₁ : Module.Basis κ'₁ ℂ W₁}
  {ι'₂ κ'₂ : Type*} [Fintype ι'₂] [Fintype κ'₂]
  {e'₂ : ι'₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'₂ : ∀ i, e'₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₂ : ∀ i, 𝓓(⟨(e'₂ i).target, (e'₂ i).open_target⟩, ℝ)} {t'₂ : ι'₂ → Trivialization W₂ (π W₂ F₂)}
  [∀ i, MemTrivializationAtlas (t'₂ i)] {χ₂ : ι'₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₂ : ∀ i, tsupport (χ₂ i) ⊆ (t'₂ i).baseSet} {b'₂ : Module.Basis κ'₂ ℂ W₂}

/-- If the extension of `X` is within `δ` of `-A`, then that of `-X` is within `δ` of `A`. -/
private theorem norm_sub_sectionChartSobolevExtension_neg_lt
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1) {m δ : ℝ}
    {A : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ m →L[ℂ]
      sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0}
    {X : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    (hX : -X ∈ sectionClassicalPseudodifferentialOperators m)
    (h : ‖-A - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ X m 0‖ < δ) :
    ‖A - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ (-X) m 0‖ < δ := by
  rw [← neg_one_smul ℂ X, sectionChartSobolevExtension_smul_of_mem (-1) (neg_mem_iff.1 hX) hψ₂
    hρψ₂ (sub_self m).ge]
  have h' (S : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ m →L[ℂ]
      sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0) : A - (-1 : ℂ) • S = -(-A - S) := by module
  exact ((congrArg norm (h' _)).trans (ContinuousLinearMap.opNorm_neg _)).trans_lt h

/-- If the extensions of `X₁₁`, `X₁₂`, `X₂₁` and `X₂₂` are within `δ` of `A₁₁`, `-A₁₂`, `A₂₁` and
`A₂₂`, then those of the entries of `[[X₁₁, -X₁₂], [X₂₁, X₂₂]]`, read as an operator between
orthogonal sums, are within `δ` of `A₁₁`, `A₁₂`, `A₂₁` and `A₂₂`. -/
private theorem norm_sub_sectionChartSobolevExtension_entry_blockLinearMap_lt
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1) {m δ : ℝ}
    {A₁₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ m →L[ℂ]
      sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0}
    {A₁₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ m →L[ℂ]
      sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0}
    {A₂₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ m →L[ℂ]
      sectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0}
    {A₂₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ m →L[ℂ]
      sectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0}
    {X₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    {X₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    {X₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
    {X₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
    (hX : ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂ ∈
      sectionClassicalPseudodifferentialOperators m)
    (h₁₁ : ‖A₁₁ - sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
      X₁₁ m 0‖ < δ)
    (h₁₂ : ‖-A₁₂ - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
      X₁₂ m 0‖ < δ)
    (h₂₁ : ‖A₂₁ - sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
      X₂₁ m 0‖ < δ)
    (h₂₂ : ‖A₂₂ - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
      X₂₂ m 0‖ < δ) :
    ‖A₁₁ - sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
        (HermitianSum.fstLinearMap F₁ F₂ W₁ W₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ
          (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂ :
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
              Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, HermitianSum ℂ F₁ F₂⟯) ∘ₗ
          HermitianSum.inlLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) m 0‖ < δ ∧
      ‖A₁₂ - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
        (HermitianSum.fstLinearMap F₁ F₂ W₁ W₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ
          (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂ :
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
              Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, HermitianSum ℂ F₁ F₂⟯) ∘ₗ
          HermitianSum.inrLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) m 0‖ < δ ∧
      ‖A₂₁ - sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
        (HermitianSum.sndLinearMap F₁ F₂ W₁ W₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ
          (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂ :
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
              Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, HermitianSum ℂ F₁ F₂⟯) ∘ₗ
          HermitianSum.inlLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) m 0‖ < δ ∧
      ‖A₂₂ - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
        (HermitianSum.sndLinearMap F₁ F₂ W₁ W₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ
          (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂ :
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
              Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, HermitianSum ℂ F₁ F₂⟯) ∘ₗ
          HermitianSum.inrLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) m 0‖ < δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun Y ↦ ‖A₁₁ - sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁
      he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ Y m 0‖)
      (ContMDiffSection.fstLinearMap_comp_blockLinearMap_comp_inlLinearMap ..)).trans_lt h₁₁
  · exact (congrArg (fun Y ↦ ‖A₁₂ - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
      he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ Y m 0‖)
      (ContMDiffSection.fstLinearMap_comp_blockLinearMap_comp_inrLinearMap ..)).trans_lt
        (norm_sub_sectionChartSobolevExtension_neg_lt hψ₂ hρψ₂
          (blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff.1 hX).2.1 h₁₂)
  · exact (congrArg (fun Y ↦ ‖A₂₁ - sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁
      he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ Y m 0‖)
      (ContMDiffSection.sndLinearMap_comp_blockLinearMap_comp_inlLinearMap ..)).trans_lt h₂₁
  · exact (congrArg (fun Y ↦ ‖A₂₂ - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
      he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ Y m 0‖)
      (ContMDiffSection.sndLinearMap_comp_blockLinearMap_comp_inrLinearMap ..)).trans_lt h₂₂

end Generic

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [FiberBundle V₀ E₀] [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [FiberBundle W₀ F₀] [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [FiberBundle W₁ F₁] [VectorBundle ℂ W₁ F₁]

/-- The inner product of `A v` with a vector, for the uncut external product `A`, in terms of the
block matrix of `A`. -/
private theorem inner_toProd_symm_sectionUncutExternalProductCotangentSymbol
    [∀ x, FiniteDimensional ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₁ x)]
    [∀ y, FiniteDimensional ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₁ y)]
    (a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ)
    (v : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p)
    (w : HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) p) :
    ⟪(HermitianSum.toProd p).symm
        (sectionUncutExternalProductCotangentSymbol a a' b b' p ζ (HermitianSum.toProd p v)), w⟫_ℂ =
      ⟪((((sectionLiftFstCotangentSymbol F₀ a p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ b' p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ b p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ a' p ζ)) (HermitianSum.toProd p v)).1 :
          E₁ p.1 ⊗[ℂ] F₀ p.2), (HermitianSum.toProd p w).1⟫_ℂ +
        ⟪((((sectionLiftFstCotangentSymbol F₀ a p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ b' p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ b p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ a' p ζ)) (HermitianSum.toProd p v)).2 :
          E₀ p.1 ⊗[ℂ] F₁ p.2), (HermitianSum.toProd p w).2⟫_ℂ := by
  rw [HermitianSum.inner_apply, LinearEquiv.apply_symm_apply,
    sectionUncutExternalProductCotangentSymbol_apply, sub_eq_add_neg]
  rfl

section RealStructure

variable (E₀ F₀) in
/-- The real structure of the fibres of `E₀ ⊠ F₀` restricting the complex one, as used by the real
structure of `TauCeti.HermitianSum`. Instance search would find that of the tensor product of the
real structures of the factors. -/
@[instance_reducible]
private def externalTensorModuleReal (p : M × N) : Module ℝ (ExternalTensor ℂ E₀ F₀ p) :=
  Module.complexToReal _

attribute [local instance high] externalTensorModuleReal

private theorem vectorBundle_real_externalTensor :
    VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

attribute [local instance] vectorBundle_real_externalTensor

private theorem contMDiffVectorBundle_real_externalTensor
    [VectorBundle ℝ V₀ E₀] [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
    [VectorBundle ℝ W₀ F₀] [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n')] :
    ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
  ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace

end RealStructure

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N} [IsFiniteMeasure ν]
  [∀ x, FiniteDimensional ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₁ x)]
  [∀ y, FiniteDimensional ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₁ y)]
  [VectorBundle ℝ V₀ E₀] [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V₀ E₀]
  [VectorBundle ℝ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V₁ E₁]
  [VectorBundle ℝ W₀ F₀] [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  [ContinuousFiberNorm W₀ F₀]
  [VectorBundle ℝ W₁ F₁] [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
  [ContinuousFiberNorm W₁ F₁]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯}

omit [SecondCountableTopology M] [ContinuousFiberNorm V₀ E₀] [ContinuousFiberNorm V₁ E₁]
  [IsFiniteMeasure μ] [∀ x, FiniteDimensional ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] in
/-- A classical operator `P` and its formal adjoint `P'` are sums of chart quantizations modulo
order `-∞`, over the same charts, trivializations and cutoffs, whose terms have principal symbols
`θᵢ σ_m(P)` and `θᵢ σ_m(P)†` for the same weights `θᵢ ≥ 0` adding up to `1`. -/
private theorem exists_sub_sum_sectionChartQuantization_mem_and_formalAdjoint
    [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hgE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hgE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₁ E₁)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    ∃ (S : Finset M) (e : S → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE₀ : ∀ i, (e i).source ⊆ (trivializationAt V₀ E₀ (i : M)).baseSet)
      (hE₁ : ∀ i, (e i).source ⊆ (trivializationAt V₁ E₁ (i : M)).baseSet)
      (φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
      (a : S → ClassicalSymbol n V₀ V₁ m) (a' : S → ClassicalSymbol n V₁ V₀ m),
      (∀ i x, 0 ≤ (e i).cutoffPullback (he i) (θ i) 1 x) ∧
      (∀ x, ∑ i, (e i).cutoffPullback (he i) (θ i) 1 x = 1) ∧
      (∀ i, EqOn (φ i) 1 (support (θ i))) ∧
      P - ∑ i, (e i).sectionChartQuantization (he i) (trivializationAt V₀ E₀ (i : M))
          (trivializationAt V₁ E₁ (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators ∧
      P' - ∑ i, (e i).sectionChartQuantization (he i) (trivializationAt V₁ E₁ (i : M))
          (trivializationAt V₀ E₀ (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₁ i)) (a' i) ∈
        sectionSmoothingPseudodifferentialOperators ∧
      (∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i)
          (trivializationAt V₀ E₀ (i : M)) (trivializationAt V₁ E₁ (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) ∧
      ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i)
          (trivializationAt V₁ E₁ (i : M)) (trivializationAt V₀ E₀ (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₀ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₁ i)) (a' i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) •
          sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol m P) x ξ := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hgE₀
    hgE₁ hP hPP'
  rw [← sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq
    hμ hgE₀ hgE₁ hP hPP']
  obtain ⟨S, e, he, hE₀, hE₁, φ, ψ, θ, hθ₀, hθ, hφθ, hM, hM'⟩ :=
    exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
      (n := n) (M := M) (V := V₀) (E := E₀) (W := V₁) (F := E₁)
  obtain ⟨a, haP, ha⟩ := hM m P hP
  obtain ⟨a', haP', ha'⟩ := hM' m P' hP'
  rw [← Finset.sum_coe_sort] at haP haP'
  exact ⟨S, fun i ↦ e i, fun i ↦ he i, fun i ↦ hE₀ i, fun i ↦ hE₁ i, fun i ↦ φ i, fun i ↦ ψ i,
    fun i ↦ θ i, fun i ↦ a i, fun i ↦ a' i, fun i ↦ hθ₀ i,
    fun x ↦ (Finset.sum_coe_sort S _).trans (hθ x),
    fun i z hz ↦ hφθ i z (subset_tsupport _ hz), haP, haP', fun i ↦ ha i, fun i ↦ ha' i⟩

/-! ### Values on classes of pure tensors -/

section Columns

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
    𝓘(ℝ, CoordinateSpace (n + n'))]
  -- chart and frame data of `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁`
  {κ ι : Type*} [Fintype κ] [Fintype ι]
  {c : κ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc : ∀ k, c k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ : ∀ k, 𝓓(⟨(c k).target, (c k).open_target⟩, ℝ)}
  {t : κ → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π _ (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)))}
  [∀ k, MemTrivializationAtlas (t k)]
  {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ : ∀ k, tsupport (ρ k) ⊆ (t k).baseSet}
  {β : Module.Basis ι ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n')] in
/-- The first column of `T`: its components on the class of a section `(s ⊠ u, 0)`. -/
private theorem hermitianSumEquiv_apply_of_toProd_eq_left
    (T : sectionChartSobolevSpace hc ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν))
    (hT : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯)
          (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, HermitianSum.toProd p (σ p) = ((u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E₀ F₀ p),
          (s p.1 ⊗ₜ[ℂ] s' p.2 : ExternalTensor ℂ E₁ F₁ p))) →
        LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc ψ t ρ hρ β m σ)) =
          WithLp.toLp 2
            (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') -
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q' s')),
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) +
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' s))
                (ContMDiffSection.toLp 2 ν s')))
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
      ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
      HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯)
    (hσ : ∀ p, HermitianSum.toProd p (σ p) = ((s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p), 0)) :
    (LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc ψ t ρ hρ β m σ))).fst =
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P s)) (ContMDiffSection.toLp 2 ν u) ∧
      (LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc ψ t ρ hρ β m σ))).snd =
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q u)) := by
  rw [hT σ s u 0 0 fun p ↦ by simp [hσ p]]
  simp

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n')] in
/-- The second column of `T`: its components on the class of a section `(0, s ⊠ u)`. -/
private theorem hermitianSumEquiv_apply_of_toProd_eq_right
    (T : sectionChartSobolevSpace hc ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν))
    (hT : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯)
          (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, HermitianSum.toProd p (σ p) = ((u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E₀ F₀ p),
          (s p.1 ⊗ₜ[ℂ] s' p.2 : ExternalTensor ℂ E₁ F₁ p))) →
        LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc ψ t ρ hρ β m σ)) =
          WithLp.toLp 2
            (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') -
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q' s')),
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) +
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' s))
                (ContMDiffSection.toLp 2 ν s')))
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
      ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
      HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯)
    (hσ : ∀ p, HermitianSum.toProd p (σ p) = (0, (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₁ p))) :
    (LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc ψ t ρ hρ β m σ))).fst =
        -LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q' u)) ∧
      (LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc ψ t ρ hρ β m σ))).snd =
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' s)) (ContMDiffSection.toLp 2 ν u) := by
  rw [hT σ 0 0 s u fun p ↦ by simp [hσ p]]
  simp

end Columns

/-! ### Approximation, for chart and frame data of the summands -/

section Summands

variable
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

attribute [local instance high] externalTensorModuleReal
attribute [local instance] vectorBundle_real_externalTensor
  contMDiffVectorBundle_real_externalTensor

/-- Classical approximants of the entries `P ⊗ 1`, `1 ⊗ Q'`, `1 ⊗ Q` and `P' ⊗ 1`, whose block
operator is positive relative to the uncut external product, for elliptic `P` and `Q` with formal
adjoints `P'` and `Q'`. -/
private theorem IsSectionClassicalElliptic.exists_blockLinearMap_norm_sub_lt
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
    (hm : 0 < m)
    (hPe : IsSectionClassicalElliptic m P) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQe : IsSectionClassicalElliptic m Q) (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hψ₀₀ : ∀ p, ∑ k, (c₀₀ k).cutoffPullback (hc₀₀ k) (ψ₀₀ k) 1 p = 1)
    (hρψ₀₀ : ∀ k, ∀ z ∈ tsupport (ψ₀₀ k), ρ₀₀ k ((c₀₀ k).symm z) = 1)
    (hψ₁₁ : ∀ p, ∑ k, (c₁₁ k).cutoffPullback (hc₁₁ k) (ψ₁₁ k) 1 p = 1)
    (hρψ₁₁ : ∀ k, ∀ z ∈ tsupport (ψ₁₁ k), ρ₁₁ k ((c₁₁ k).symm z) = 1)
    (A₁₁ : sectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m →L[ℂ]
          sectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0)
    (A₁₂ : sectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m →L[ℂ]
          sectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0)
    (A₂₁ : sectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m →L[ℂ]
          sectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0)
    (A₂₂ : sectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m →L[ℂ]
          sectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0)
    (hA₁₁ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, w' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        A₁₁ (toSectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m w) =
          toSectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0 w')
    (hA₁₂ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
          ExternalTensor ℂ E₁ F₁⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₁ p)) →
        (∀ p, w' p = (s p.1 ⊗ₜ[ℂ] Q' u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        A₁₂ (toSectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m w) =
          toSectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0 w')
    (hA₂₁ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, w' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        A₂₁ (toSectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m w) =
          toSectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0 w')
    (hA₂₂ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
          ExternalTensor ℂ E₁ F₁⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₁ p)) →
        (∀ p, w' p = (P' s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        A₂₂ (toSectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m w) =
          toSectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0 w')
    {δ : ℝ} (hδ : 0 < δ) :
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
            ∀ v : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p, v ≠ 0 →
              0 < RCLike.re ⟪(HermitianSum.toProd p).symm
                (sectionUncutExternalProductCotangentSymbol
                  (sectionClassicalPrincipalSymbol m P)
                  (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol m P))
                  (sectionClassicalPrincipalSymbol m Q)
                  (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol m Q)) p ζ
                    (HermitianSum.toProd p v)), (HermitianSum.toProd (𝕜 := ℂ) p).symm
                      (sectionClassicalPrincipalSymbol m
                        (ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂) p ζ
                          (HermitianSum.toProd p v))⟫_ℂ := by
  -- Common charts, cutoffs and weights for `P` and `P'` on `M`, and for `Q` and `Q'` on `N`.
  choose S e he hE₀ hE₁ φ ψ θ a a' hθ₀ hθ hφθ haP haP' ha ha' using
    exists_sub_sum_sectionChartQuantization_mem_and_formalAdjoint hμ hgE₀ hgE₁ hP hPP'
  choose S' e' he' hF₀ hF₁ φ' ψ' ϑ b b' hϑ₀ hϑ hφϑ hbQ hbQ' hb hb' using
    exists_sub_sum_sectionChartQuantization_mem_and_formalAdjoint hν hgF₀ hgF₁ hQ hQQ'
  refine (exists_blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_norm_sub_lt
    hgE₀ hgE₁ hgF₀ hgF₁ rfl rfl rfl rfl hm he he' hE₀ hE₁ hF₀ hF₁ φ ψ φ' ψ' hθ₀ hθ hφθ hϑ₀ hϑ
    hφϑ a a' b b' haP haP' hbQ hbQ'
    (fun x ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x))
    (fun y ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hQe y))
    ha ha' hb hb' hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ A₁₁ A₁₂ A₂₁ A₂₂ hA₁₁ hA₁₂ hA₂₁ hA₂₂ hδ).imp
      fun X₁₁ ↦ Exists.imp fun X₁₂ ↦ Exists.imp fun X₂₁ ↦ Exists.imp fun X₂₂ hX ↦
        ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, fun p ζ hζ w hw ↦ ?_⟩
  exact (hX.2.2.2.2.2 p ζ hζ w hw).trans_eq (congrArg RCLike.re
    (inner_toProd_symm_sectionUncutExternalProductCotangentSymbol ..).symm)

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
    𝓘(ℝ, CoordinateSpace (n + n'))]

/-- A classical operator between orthogonal sums, positive relative to the uncut external product,
whose entries approximate `P ⊗ 1`, `-(1 ⊗ Q')`, `1 ⊗ Q` and `P' ⊗ 1`. -/
private theorem IsSectionClassicalElliptic.exists_hermitianSum_norm_sub_lt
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
    (hm : 0 < m)
    (hPe : IsSectionClassicalElliptic m P) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQe : IsSectionClassicalElliptic m Q) (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hψ₀₀ : ∀ p, ∑ k, (c₀₀ k).cutoffPullback (hc₀₀ k) (ψ₀₀ k) 1 p = 1)
    (hρψ₀₀ : ∀ k, ∀ z ∈ tsupport (ψ₀₀ k), ρ₀₀ k ((c₀₀ k).symm z) = 1)
    (hψ₁₁ : ∀ p, ∑ k, (c₁₁ k).cutoffPullback (hc₁₁ k) (ψ₁₁ k) 1 p = 1)
    (hρψ₁₁ : ∀ k, ∀ z ∈ tsupport (ψ₁₁ k), ρ₁₁ k ((c₁₁ k).symm z) = 1)
    (A₁₁ : sectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m →L[ℂ]
          sectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0)
    (A₁₂ : sectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m →L[ℂ]
          sectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0)
    (A₂₁ : sectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m →L[ℂ]
          sectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0)
    (A₂₂ : sectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m →L[ℂ]
          sectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0)
    (hA₁₁ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, w' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        A₁₁ (toSectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m w) =
          toSectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0 w')
    (hA₁₂ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
          ExternalTensor ℂ E₁ F₁⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₁ p)) →
        (∀ p, w' p = (s p.1 ⊗ₜ[ℂ] Q' u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        A₁₂ (toSectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m w) =
          toSectionChartSobolevSpace hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀ 0 (-w'))
    (hA₂₁ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, w' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        A₂₁ (toSectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m w) =
          toSectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0 w')
    (hA₂₂ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
          ExternalTensor ℂ E₁ F₁⟯)
        (w' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, w p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₁ p)) →
        (∀ p, w' p = (P' s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        A₂₂ (toSectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m w) =
          toSectionChartSobolevSpace hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁ 0 w')
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X ∈ sectionClassicalPseudodifferentialOperators (n := n + n') (M := M × N)
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (E := HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (F := HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) m,
      (‖A₁₁ - sectionChartSobolevExtension hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀
        hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀
          (HermitianSum.fstLinearMap (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)
            (ProjectiveTensor ℂ V₁ W₀) (ProjectiveTensor ℂ V₀ W₁)
            𝓘(ℝ, CoordinateSpace (n + n')) ∞ ∘ₗ X ∘ₗ
          HermitianSum.inlLinearMap (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)
            (ProjectiveTensor ℂ V₀ W₀) (ProjectiveTensor ℂ V₁ W₁)
            𝓘(ℝ, CoordinateSpace (n + n')) ∞) m 0‖ < δ ∧
      ‖A₁₂ - sectionChartSobolevExtension hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁
        hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀
          (HermitianSum.fstLinearMap (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)
            (ProjectiveTensor ℂ V₁ W₀) (ProjectiveTensor ℂ V₀ W₁)
            𝓘(ℝ, CoordinateSpace (n + n')) ∞ ∘ₗ X ∘ₗ
          HermitianSum.inrLinearMap (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)
            (ProjectiveTensor ℂ V₀ W₀) (ProjectiveTensor ℂ V₁ W₁)
            𝓘(ℝ, CoordinateSpace (n + n')) ∞) m 0‖ < δ ∧
      ‖A₂₁ - sectionChartSobolevExtension hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀
        hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁
          (HermitianSum.sndLinearMap (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)
            (ProjectiveTensor ℂ V₁ W₀) (ProjectiveTensor ℂ V₀ W₁)
            𝓘(ℝ, CoordinateSpace (n + n')) ∞ ∘ₗ X ∘ₗ
          HermitianSum.inlLinearMap (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)
            (ProjectiveTensor ℂ V₀ W₀) (ProjectiveTensor ℂ V₁ W₁)
            𝓘(ℝ, CoordinateSpace (n + n')) ∞) m 0‖ < δ ∧
      ‖A₂₂ - sectionChartSobolevExtension hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁
        hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁
          (HermitianSum.sndLinearMap (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)
            (ProjectiveTensor ℂ V₁ W₀) (ProjectiveTensor ℂ V₀ W₁)
            𝓘(ℝ, CoordinateSpace (n + n')) ∞ ∘ₗ X ∘ₗ
          HermitianSum.inrLinearMap (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)
            (ProjectiveTensor ℂ V₀ W₀) (ProjectiveTensor ℂ V₁ W₁)
            𝓘(ℝ, CoordinateSpace (n + n')) ∞) m 0‖ < δ) ∧
      ∀ p ζ, ζ ≠ 0 →
        ∀ v : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p, v ≠ 0 →
        0 < RCLike.re ⟪(HermitianSum.toProd p).symm (sectionUncutExternalProductCotangentSymbol
            (sectionClassicalPrincipalSymbol m P)
            (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol m P))
            (sectionClassicalPrincipalSymbol m Q)
            (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol m Q)) p ζ
              (HermitianSum.toProd p v)), sectionClassicalPrincipalSymbol m X p ζ v⟫_ℂ := by
  refine (hPe.exists_blockLinearMap_norm_sub_lt hμ hν hgE₀ hgE₁ hgF₀ hgF₁ hm hP
    hPP' hQe hQ hQQ' hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ A₁₁ (-A₁₂) A₂₁ A₂₂ hA₁₁ (fun w w' s u hw hw' ↦ ?_) hA₂₁
    hA₂₂ hδ).elim fun X₁₁ hX ↦ hX.elim fun X₁₂ hX ↦ hX.elim fun X₂₁ hX ↦ hX.elim fun X₂₂ hX ↦ ?_
  · exact (congrArg Neg.neg (hA₁₂ w w' s u hw hw')).trans (by rw [map_neg, neg_neg])
  have hcl := hX.2.2.2.2.1
  -- Stated without its expected type, which would make the unification of the bundles expensive.
  have := norm_sub_sectionChartSobolevExtension_entry_blockLinearMap_lt (hX := hcl) (h₁₁ := hX.1)
    (h₁₂ := hX.2.1) (h₂₁ := hX.2.2.1) (h₂₂ := hX.2.2.2.1) (hψ₂ := hψ₁₁) (hρψ₂ := hρψ₁₁)
  exact ⟨ContMDiffSection.blockLinearMap X₁₁ (-X₁₂) X₂₁ X₂₂, hcl, this, hX.2.2.2.2.2⟩

variable
  -- chart and frame data of `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁`
  {κ ι : Type*} [Fintype κ] [Fintype ι]
  {c : κ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc : ∀ k, c k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ : ∀ k, 𝓓(⟨(c k).target, (c k).open_target⟩, ℝ)}
  {t : κ → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π _ (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)))}
  [∀ k, MemTrivializationAtlas (t k)]
  {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ : ∀ k, tsupport (ρ k) ⊆ (t k).baseSet}
  {β : Module.Basis ι ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}
  -- chart and frame data of `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`
  {κ' ι' : Type*} [Fintype κ'] [Fintype ι']
  {c' : κ' → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc' : ∀ k, c' k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {φ : ∀ k, 𝓓(⟨(c' k).target, (c' k).open_target⟩, ℝ)}
  {t' : κ' → Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (π _ (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)))}
  [∀ k, MemTrivializationAtlas (t' k)]
  {χ : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hχ : ∀ k, tsupport (χ k) ⊆ (t' k).baseSet}
  {β' : Module.Basis ι' ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)}

omit [Fintype ι₀₀] [Fintype ι₁₁] [Fintype ι₁₀] [Fintype ι₀₁] in
include hρ₀₀ β₀₀ hρ₁₁ β₁₁ hρ₁₀ β₁₀ hρ₀₁ β₀₁ in
/-- The approximation of `T`, given chart and frame data of the four summands. -/
private theorem IsSectionClassicalElliptic.exists_approximation_of_summand_charts
    [Finite ι₀₀] [Finite ι₁₁] [Finite ι₁₀] [Finite ι₀₁]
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
    (hm : 0 < m)
    (hPe : IsSectionClassicalElliptic m P) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQe : IsSectionClassicalElliptic m Q) (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hψ : ∀ p, ∑ k, (c k).cutoffPullback (hc k) (ψ k) 1 p = 1)
    (hρψ : ∀ k, ∀ z ∈ tsupport (ψ k), ρ k ((c k).symm z) = 1)
    (hφ : ∀ p, ∑ k, (c' k).cutoffPullback (hc' k) (φ k) 1 p = 1)
    (hχφ : ∀ k, ∀ z ∈ tsupport (φ k), χ k ((c' k).symm z) = 1)
    (hψ₀₀ : ∀ p, ∑ k, (c₀₀ k).cutoffPullback (hc₀₀ k) (ψ₀₀ k) 1 p = 1)
    (hρψ₀₀ : ∀ k, ∀ z ∈ tsupport (ψ₀₀ k), ρ₀₀ k ((c₀₀ k).symm z) = 1)
    (hψ₁₁ : ∀ p, ∑ k, (c₁₁ k).cutoffPullback (hc₁₁ k) (ψ₁₁ k) 1 p = 1)
    (hρψ₁₁ : ∀ k, ∀ z ∈ tsupport (ψ₁₁ k), ρ₁₁ k ((c₁₁ k).symm z) = 1)
    (hψ₁₀ : ∀ p, ∑ k, (c₁₀ k).cutoffPullback (hc₁₀ k) (ψ₁₀ k) 1 p = 1)
    (hρψ₁₀ : ∀ k, ∀ z ∈ tsupport (ψ₁₀ k), ρ₁₀ k ((c₁₀ k).symm z) = 1)
    (hψ₀₁ : ∀ p, ∑ k, (c₀₁ k).cutoffPullback (hc₀₁ k) (ψ₀₁ k) 1 p = 1)
    (hρψ₀₁ : ∀ k, ∀ z ∈ tsupport (ψ₀₁ k), ρ₀₁ k ((c₀₁ k).symm z) = 1)
    (T : sectionChartSobolevSpace hc ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν))
    (hT : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯)
          (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, HermitianSum.toProd p (σ p) = ((u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E₀ F₀ p),
          (s p.1 ⊗ₜ[ℂ] s' p.2 : ExternalTensor ℂ E₁ F₁ p))) →
        LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc ψ t ρ hρ β m σ)) =
          WithLp.toLp 2
            (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') -
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q' s')),
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) +
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' s))
                (ContMDiffSection.toLp 2 ν s')))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X ∈ sectionClassicalPseudodifferentialOperators (n := n + n') (M := M × N)
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (E := HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (F := HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) m,
      ‖(sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) hc' φ t' χ hχ β' (hμ.prod hν) hφ hχφ :
            sectionChartSobolevSpace hc' φ t' χ hχ β' 0 →L[ℂ]
              LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
                (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν)) ∘L
          sectionChartSobolevExtension hc ψ t ρ hρ β hc' φ t' χ hχ β' X m 0 - T‖ < δ ∧
      ∀ p ζ, ζ ≠ 0 →
        ∀ v : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p, v ≠ 0 →
        0 < RCLike.re ⟪(HermitianSum.toProd p).symm (sectionUncutExternalProductCotangentSymbol
            (sectionClassicalPrincipalSymbol m P)
            (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol m P))
            (sectionClassicalPrincipalSymbol m Q)
            (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol m Q)) p ζ
              (HermitianSum.toProd p v)), sectionClassicalPrincipalSymbol m X p ζ v⟫_ℂ := by
  cases nonempty_fintype ι₀₀
  cases nonempty_fintype ι₁₁
  cases nonempty_fintype ι₁₀
  cases nonempty_fintype ι₀₁
  -- The entries of `T`, and how close classical entries have to be to them.
  refine (exists_entries_forall_norm_comp_sectionChartSobolevExtension_sub_lt hc ψ t ρ hρ β hc₀₀ ψ₀₀
    t₀₀ ρ₀₀ hρ₀₀ β₀₀ hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ hψ hρψ hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ (μ.prod ν)
    (hμ := hμ.prod hν) (he' := hc') (φ := φ) (t' := t') (hχ := hχ) (b' := β') (hφ := hφ)
    (hχφ := hχφ) (he'₁ := hc₁₀) (φ₁ := ψ₁₀) (t'₁ := t₁₀) (hχ₁ := hρ₁₀) (b'₁ := β₁₀)
    (hφ₁ := hψ₁₀) (hχφ₁ := hρψ₁₀) (he'₂ := hc₀₁) (φ₂ := ψ₀₁) (t'₂ := t₀₁) (hχ₂ := hρ₀₁)
    (b'₂ := β₀₁) (hφ₂ := hψ₀₁) (hχφ₂ := hρψ₀₁) (le_refl m) T hδ).elim fun A₁₁ h ↦ h.elim
      fun A₁₂ h ↦ h.elim fun A₂₁ h ↦ h.elim fun A₂₂ h ↦ h.2.2.2.2.elim fun δ' hδ' ↦ ?_
  refine (hPe.exists_hermitianSum_norm_sub_lt hμ hν hgE₀ hgE₁ hgF₀ hgF₁ hm hP hPP' hQe
    hQ hQQ' hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ A₁₁ A₁₂ A₂₁ A₂₂
    (fun w w' s u hw hw' ↦ h.1 w w' ?_) (fun w w' s u hw hw' ↦ h.2.1 w (-w') ?_)
    (fun w w' s u hw hw' ↦ h.2.2.1 w w' ?_) (fun w w' s u hw hw' ↦ h.2.2.2.1 w w' ?_) hδ'.1).imp
      fun X hX ↦ ⟨hX.1, hδ'.2 X hX.1 hX.2.1.1 hX.2.1.2.1 hX.2.1.2.2.1 hX.2.1.2.2.2, hX.2.2⟩
  · exact (hermitianSumEquiv_apply_of_toProd_eq_left T hT _ s u fun p ↦ by
      rw [HermitianSum.inlLinearMap_apply, LinearEquiv.apply_symm_apply, hw p]).1.trans
        (ContMDiffSection.toLp_eq_prodTmul (P s) u w' hw').symm
  · exact (hermitianSumEquiv_apply_of_toProd_eq_right T hT _ s u fun p ↦ by
      rw [HermitianSum.inrLinearMap_apply, LinearEquiv.apply_symm_apply, hw p]).1.trans
        ((congrArg Neg.neg (ContMDiffSection.toLp_eq_prodTmul s (Q' u) w' hw').symm).trans
          (map_neg _ w').symm)
  · exact (hermitianSumEquiv_apply_of_toProd_eq_left T hT _ s u fun p ↦ by
      rw [HermitianSum.inlLinearMap_apply, LinearEquiv.apply_symm_apply, hw p]).2.trans
        (ContMDiffSection.toLp_eq_prodTmul s (Q u) w' hw').symm
  · exact (hermitianSumEquiv_apply_of_toProd_eq_right T hT _ s u fun p ↦ by
      rw [HermitianSum.inrLinearMap_apply, LinearEquiv.apply_symm_apply, hw p]).2.trans
        (ContMDiffSection.toLp_eq_prodTmul (P' s) u w' hw').symm

end Summands

/-! ### The approximation theorem -/

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
    𝓘(ℝ, CoordinateSpace (n + n'))]
  -- chart and frame data of `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁`
  {κ ι : Type*} [Fintype κ] [Fintype ι]
  {c : κ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc : ∀ k, c k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ : ∀ k, 𝓓(⟨(c k).target, (c k).open_target⟩, ℝ)}
  {t : κ → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π _ (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)))}
  [∀ k, MemTrivializationAtlas (t k)]
  {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ : ∀ k, tsupport (ρ k) ⊆ (t k).baseSet}
  {β : Module.Basis ι ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}
  -- chart and frame data of `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`
  {κ' ι' : Type*} [Fintype κ'] [Fintype ι']
  {c' : κ' → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc' : ∀ k, c' k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {φ : ∀ k, 𝓓(⟨(c' k).target, (c' k).open_target⟩, ℝ)}
  {t' : κ' → Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (π _ (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)))}
  [∀ k, MemTrivializationAtlas (t' k)]
  {χ : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hχ : ∀ k, tsupport (χ k) ⊆ (t' k).baseSet}
  {β' : Module.Basis ι' ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)}

/-- **Classical approximants of the even-to-odd block between orthogonal sums.** Let `M` and `N` be
compact, with finite measures `μ`, `ν` with smooth positive densities, and `E₀`, `E₁`, `F₀`, `F₁`
bundles with smooth Hermitian metrics. Let `P : Γ(E₀) → Γ(E₁)` and `Q : Γ(F₀) → Γ(F₁)` be elliptic
classical pseudodifferential operators of order `m > 0` with formal adjoints `P'` and `Q'`, and let
`T : H^m(M × N; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁, μ ⊗ ν)` be a bounded operator sending the
class of `(u ⊠ u', s ⊠ s')`, for smooth sections `u`, `u'`, `s`, `s'`, to the class of
`(P u ⊠ u' - s ⊠ Q' s', u ⊠ Q u' + P' s ⊠ s')`.

Then for every `δ > 0` there is a classical pseudodifferential operator `X` of order `m` between the
orthogonal sums whose extension `H^m → H⁰ = L²` is within `δ` of `T` in operator norm and whose
principal symbol is positive relative to the uncut external product
`A = A(σ_m(P), σ_m(P)†, σ_m(Q), σ_m(Q)†)`: `0 < re ⟪A(p, ζ) v, σ_m(X)(p, ζ) v⟫` for every nonzero
covector `ζ` and every `v ≠ 0`. The operator `X` need not be equivariant when `P` and `Q` are. -/
theorem IsSectionClassicalElliptic.exists_norm_sub_lt_and_re_inner_uncut_pos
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
    (hm : 0 < m)
    (hPe : IsSectionClassicalElliptic m P) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQe : IsSectionClassicalElliptic m Q) (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hψ : ∀ p, ∑ k, (c k).cutoffPullback (hc k) (ψ k) 1 p = 1)
    (hρψ : ∀ k, ∀ z ∈ tsupport (ψ k), ρ k ((c k).symm z) = 1)
    (hφ : ∀ p, ∑ k, (c' k).cutoffPullback (hc' k) (φ k) 1 p = 1)
    (hχφ : ∀ k, ∀ z ∈ tsupport (φ k), χ k ((c' k).symm z) = 1)
    (T : sectionChartSobolevSpace hc ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν))
    (hT : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯)
          (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, HermitianSum.toProd p (σ p) = ((u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E₀ F₀ p),
          (s p.1 ⊗ₜ[ℂ] s' p.2 : ExternalTensor ℂ E₁ F₁ p))) →
        LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc ψ t ρ hρ β m σ)) =
          WithLp.toLp 2
            (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') -
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q' s')),
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) +
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' s))
                (ContMDiffSection.toLp 2 ν s')))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X ∈ sectionClassicalPseudodifferentialOperators (n := n + n') (M := M × N)
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (E := HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (F := HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) m,
      ‖(sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) hc' φ t' χ hχ β' (hμ.prod hν) hφ hχφ :
            sectionChartSobolevSpace hc' φ t' χ hχ β' 0 →L[ℂ]
              LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
                (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν)) ∘L
          sectionChartSobolevExtension hc ψ t ρ hρ β hc' φ t' χ hχ β' X m 0 - T‖ < δ ∧
      ∀ p ζ, ζ ≠ 0 →
        ∀ v : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p, v ≠ 0 →
        0 < RCLike.re ⟪(HermitianSum.toProd p).symm (sectionUncutExternalProductCotangentSymbol
            (sectionClassicalPrincipalSymbol m P)
            (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol m P))
            (sectionClassicalPrincipalSymbol m Q)
            (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol m Q)) p ζ
              (HermitianSum.toProd p v)), sectionClassicalPrincipalSymbol m X p ζ v⟫_ℂ := by
  refine (exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
    (M := M × N) (F := ProjectiveTensor ℂ V₀ W₀) (V := ExternalTensor ℂ E₀ F₀)).elim
      fun k₀₀ h ↦ h.elim fun c₀₀ h ↦ h.elim fun ψ₀₀ h ↦ h.elim fun ρ₀₀ h₀₀ ↦ ?_
  refine (exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
    (M := M × N) (F := ProjectiveTensor ℂ V₁ W₁) (V := ExternalTensor ℂ E₁ F₁)).elim
      fun k₁₁ h ↦ h.elim fun c₁₁ h ↦ h.elim fun ψ₁₁ h ↦ h.elim fun ρ₁₁ h₁₁ ↦ ?_
  refine (exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
    (M := M × N) (F := ProjectiveTensor ℂ V₁ W₀) (V := ExternalTensor ℂ E₁ F₀)).elim
      fun k₁₀ h ↦ h.elim fun c₁₀ h ↦ h.elim fun ψ₁₀ h ↦ h.elim fun ρ₁₀ h₁₀ ↦ ?_
  refine (exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
    (M := M × N) (F := ProjectiveTensor ℂ V₀ W₁) (V := ExternalTensor ℂ E₀ F₁)).elim
      fun k₀₁ h ↦ h.elim fun c₀₁ h ↦ h.elim fun ψ₀₁ h ↦ h.elim fun ρ₀₁ h₀₁ ↦ ?_
  exact hPe.exists_approximation_of_summand_charts hμ hν hgE₀ hgE₁
    hgF₀ hgF₁ hm hP hPP' hQe hQ hQQ' hψ hρψ hφ hχφ h₀₀.1 h₀₀.2.2 h₁₁.1 h₁₁.2.2 h₁₀.1 h₁₀.2.2 h₀₁.1
    h₀₁.2.2 (hρ₀₀ := h₀₀.2.1) (hρ₁₁ := h₁₁.2.1) (hρ₁₀ := h₁₀.2.1) (hρ₀₁ := h₀₁.2.1)
    (β₀₀ := Module.finBasis ℂ _) (β₁₁ := Module.finBasis ℂ _) (β₁₀ := Module.finBasis ℂ _)
    (β₀₁ := Module.finBasis ℂ _) T hT hδ

end TauCeti
