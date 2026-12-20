/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DirectSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint
import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.LinearMap

/-!
# Blocks of rescaled lifts are positive relative to the uncut block

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted on `ℝⁿ⁺ⁿ'` by products of charts
(`TauCeti.prodEuclideanChartedSpace`), and let `E₀`, `E₁` over `M` and `F₀`, `F₁` over `N` be
Hermitian bundles. For families of linear maps `a(x, ξ) : E₀ → E₁` and `b(y, η) : F₀ → F₁`, such
as the principal symbols `σ_P` and `σ_Q` of operators `P` and `Q`, the uncut block

`A = [[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]] : E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁ → E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`

is Atiyah and Singer's representative of the external product of the symbols of `P` and `Q`.
Its entries are the lifts `TauCeti.sectionLiftFstCotangentSymbol` and
`TauCeti.sectionLiftSndCotangentSymbol` of `a`, `b` and their fibrewise adjoints
(`TauCeti.sectionSymbolAdjoint`).

An operator `T = [[T₁₁, T₁₂], [T₂₁, T₂₂]] : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` with
classical entries (`ContMDiffSection.blockLinearMap`) whose principal symbols at a covector `ζ`
are `c₁ a ⊗ 1`, `-c₂ 1 ⊗ b†`, `c₂ 1 ⊗ b` and `c₁ a† ⊗ 1`, with `c₁, c₂ ≥ 0` and one of them
positive on a bijective factor, has principal symbol positive relative to `A` at `ζ`
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos`): for every `w ≠ 0`, the
orthogonal sum of the inner products of the components of `A w` and `σ_m(T) w` has positive real
part. Fibrewise, this is the positivity of rescaled linear blocks
(`LinearMap.re_inner_prod_coprod_rTensor_lTensor_smul_pos`). The sums of the product-chart
approximations of `P ⊗ 1`, `1 ⊗ Q†`, `1 ⊗ Q` and `P† ⊗ 1` with the same cutoff data have principal
symbols of this form
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`), with
one scalar positive on a nonzero component
(`TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`).
Positivity relative to `A` is the form in which an equivariant index is compared along a
continuous homotopy of symbols starting at `A`
(`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral`), for the
orthogonal sums of the external tensor products (`TauCeti.HermitianSum.inner_apply`).

## Main results

* `TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos`: a block of rescaled lifts
  is positive relative to the uncut block.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

open Bundle Function
open scoped ContDiff Manifold TensorProduct InnerProductSpace

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N] [T2Space M] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℂ W₁ F₁]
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

/-- **A block of rescaled lifts is positive relative to the uncut block.** Let `a(x, ξ) : E₀ → E₁`
and `b(y, η) : F₀ → F₁` be families of linear maps between Hermitian bundles over `M` and `N`, such
as the principal symbols of operators `P` and `Q`, and let
`T = [[T₁₁, T₁₂], [T₂₁, T₂₂]] : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` be an operator with
classical entries of order `m` whose principal symbols at a covector `ζ` of `M × N` at `p`, with
components `ξ` and `η`, are

`c₁ a(x, ξ) ⊗ 1`, `-c₂ 1 ⊗ b(y, η)†`, `c₂ 1 ⊗ b(y, η)` and `c₁ a(x, ξ)† ⊗ 1`

for real `c₁, c₂ ≥ 0`, as for the sums of the product-chart approximations of `P ⊗ 1`, `1 ⊗ Q†`,
`1 ⊗ Q` and `P† ⊗ 1` with the same cutoff data. If `c₁ > 0` and `a(x, ξ)` is bijective, or
`c₂ > 0` and `b(y, η)` is bijective, then `σ_m(T)` is positive relative to the uncut block
`A = [[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]` at `ζ`: for every `w ≠ 0`, the orthogonal sum of the
inner products of the components of `A w` and `σ_m(T)(p, ζ) w` has positive real part. -/
theorem re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos {m : ℝ}
    {a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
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
    (h₁₁ : T₁₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₁₂ : T₁₂ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂₁ : T₂₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂₂ : T₂₂ ∈ sectionClassicalPseudodifferentialOperators m) {p : M × N}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} {c₁ c₂ : ℝ}
    (hσ₁₁ : sectionClassicalPrincipalSymbol m T₁₁ p ζ =
      (c₁ : ℂ) • sectionLiftFstCotangentSymbol F₀ a p ζ)
    (hσ₁₂ : sectionClassicalPrincipalSymbol m T₁₂ p ζ =
      -((c₂ : ℂ) • sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ b) p ζ))
    (hσ₂₁ : sectionClassicalPrincipalSymbol m T₂₁ p ζ =
      (c₂ : ℂ) • sectionLiftSndCotangentSymbol E₀ b p ζ)
    (hσ₂₂ : sectionClassicalPrincipalSymbol m T₂₂ p ζ =
      (c₁ : ℂ) • sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ a) p ζ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc : 0 < c₁ ∧ Bijective (a p.1 (prodCotangentFst p ζ)) ∨
      0 < c₂ ∧ Bijective (b p.2 (prodCotangentSnd p ζ)))
    {w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p} (hw : w ≠ 0) :
    0 < RCLike.re
      (⟪((((sectionLiftFstCotangentSymbol F₀ a p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ b) p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ b p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ a) p ζ)) w).1 :
            E₁ p.1 ⊗[ℂ] F₀ p.2),
        (sectionClassicalPrincipalSymbol m
          (ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂) p ζ w).1⟫_ℂ +
      ⟪((((sectionLiftFstCotangentSymbol F₀ a p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ b) p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ b p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ a) p ζ)) w).2 :
            E₀ p.1 ⊗[ℂ] F₁ p.2),
        (sectionClassicalPrincipalSymbol m
          (ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂) p ζ w).2⟫_ℂ) := by
  rw [sectionClassicalPrincipalSymbol_blockLinearMap h₁₁ h₁₂ h₂₁ h₂₂, hσ₁₁, hσ₁₂, hσ₂₁, hσ₂₂]
  -- The lifts are `a ⊗ 1` and `1 ⊗ b` on the fibres `E p.1 ⊗ F p.2` of the external tensor
  -- products, where the linear block lemma applies.
  simp only [sectionLiftFstCotangentSymbol_def, sectionLiftSndCotangentSymbol_def,
    sectionSymbolAdjoint_eq]
  -- Elaborating the fibrewise lemma before comparing it with the goal, whose fibres are written as
  -- external tensor products, keeps the unification cheap.
  have h := LinearMap.re_inner_prod_coprod_rTensor_lTensor_smul_pos
    (a := a p.1 (prodCotangentFst p ζ)) (b := b p.2 (prodCotangentSnd p ζ)) hc₁ hc₂ hc
    (w := w) hw
  exact h

end TauCeti
