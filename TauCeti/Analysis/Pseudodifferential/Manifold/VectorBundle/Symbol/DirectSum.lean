/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DirectSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization

/-!
# Smooth homogeneous symbols between direct sums of vector bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E₁`, `E₂`, `F₁`, `F₂` smooth complex vector bundles
over `M` with finite-dimensional model fibres. A family of linear maps
`s(x, ξ) : E₁ₓ × E₂ₓ → F₁ₓ × F₂ₓ` between the fibres of the direct sums `E₁ ×ᵇ E₂` and
`F₁ ×ᵇ F₂` is a `2 × 2` matrix of families `sᵢⱼ(x, ξ) : Eⱼₓ → Fᵢₓ`. This file shows that `s` is a
smooth positively homogeneous symbol of degree `m` (`TauCeti.sectionHomogeneousCotangentSymbols`)
exactly when its four entries are
(`TauCeti.prod_coprod_mem_sectionHomogeneousCotangentSymbols_iff`,
`TauCeti.mem_sectionHomogeneousCotangentSymbols_prod_iff`). This is the symbol-level counterpart
of `TauCeti.blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff` for operators.

Block symbols occur in index theory: the folded symbol `[[0, σ*], [σ, 0]]` of an operator and its
adjoint, and the external product
`A = [[σ_P ⊗ 1, -(1 ⊗ σ_Q*)], [1 ⊗ σ_Q, σ_P* ⊗ 1]]` of two symbols on a product manifold
(`ContinuousLinearMap.externalProductBlock`), act between direct sums of bundles. Once they are
smooth homogeneous symbols on the direct sums, the global quantization
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq`
and the index theorems for homotopies of symbols, such as
`TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`, apply to them.

## The argument

The projections `Γ(E₁ ×ᵇ E₂) → Γ(Eⱼ)` and the inclusions `Γ(Fᵢ) → Γ(F₁ ×ᵇ F₂)` are operators of
order `0` whose principal symbols are the fibre projections and inclusions at nonzero covectors
(`TauCeti.sectionClassicalPrincipalSymbol_fstLinearMap` and its analogues), and principal symbols
are smooth homogeneous symbols
(`TauCeti.sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols`). So the
entries `prᵢ ∘ s ∘ inⱼ` and the block `∑ᵢⱼ inᵢ ∘ sᵢⱼ ∘ prⱼ` are fibrewise composites of smooth
homogeneous symbols (`TauCeti.comp_mem_sectionHomogeneousCotangentSymbols`) at nonzero covectors.
At the zero covector both sides vanish, since smooth homogeneous symbols do
(`TauCeti.apply_zero_of_mem_sectionHomogeneousCotangentSymbols`).

## Main results

* `TauCeti.prod_coprod_mem_sectionHomogeneousCotangentSymbols_iff`: the block symbol with entries
  `sᵢⱼ` is a smooth homogeneous symbol of degree `m` exactly when every `sᵢⱼ` is.
* `TauCeti.mem_sectionHomogeneousCotangentSymbols_prod_iff`: a family of linear maps between the
  fibres of direct sums is a smooth homogeneous symbol of degree `m` exactly when its four entries
  are.
* `TauCeti.continuousOn_chartCotangentSymbol_prod_coprod`: a block of families whose readings in
  trivializations are continuous has continuous readings, since the trivializations of the direct
  sums are products of those of the summands. This is the regularity that index theorems for
  continuous homotopies of symbols ask of a block that is not smooth.
-/

public section

noncomputable section

open Bundle ContMDiffSection TauCeti
open scoped ContDiff Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module ℝ (E₂ x)] [∀ x, Module ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ x, AddCommGroup (F₁ x)]
  [∀ x, Module ℝ (F₁ x)] [∀ x, Module ℂ (F₁ x)] [∀ x, TopologicalSpace (F₁ x)]
  [FiberBundle W₁ F₁] [VectorBundle ℝ W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n)]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : M → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, AddCommGroup (F₂ x)]
  [∀ x, Module ℝ (F₂ x)] [∀ x, Module ℂ (F₂ x)] [∀ x, TopologicalSpace (F₂ x)]
  [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

namespace TauCeti

/-! ### Sandwiching a symbol between principal symbols of order `0` -/

section Sandwich

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]

/-- A smooth homogeneous symbol `s : E → F` of degree `m`, composed fibrewise on the left and on
the right with fibre maps `l x : F_x → F'_x` and `r x : E'_x → E_x` that are, at nonzero covectors,
the principal symbols of order `0` of operators `L : Γ(F) → Γ(F')` and `R : Γ(E') → Γ(E)`, is a
smooth homogeneous symbol `E' → F'` of degree `m`. -/
private theorem comp_comp_mem_sectionHomogeneousCotangentSymbols
    (L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
    (R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {l : (x : M) → F x →ₗ[ℂ] F' x} {r : (x : M) → E' x →ₗ[ℂ] E x}
    (hL : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      sectionClassicalPrincipalSymbol 0 L x ξ = l x)
    (hR : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      sectionClassicalPrincipalSymbol 0 R x ξ = r x)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m) :
    (fun x ξ ↦ l x ∘ₗ s x ξ ∘ₗ r x) ∈ sectionHomogeneousCotangentSymbols n V' E' W' F' m := by
  have h := comp_mem_sectionHomogeneousCotangentSymbols
    (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (m := 0) (P := L))
    (comp_mem_sectionHomogeneousCotangentSymbols hs
      (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (m := 0) (P := R)))
  rw [add_zero, zero_add] at h
  convert h using 3 with x ξ
  -- Both sides vanish at the zero covector, where `s` does.
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs]
  · rw [hL x ξ hξ, hR x ξ hξ]

end Sandwich

/-! ### Block symbols -/

variable
  {s₁₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] F₁ x}
  {s₁₂ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₂ x →ₗ[ℂ] F₁ x}
  {s₂₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] F₂ x}
  {s₂₂ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₂ x →ₗ[ℂ] F₂ x}
  {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →
    (E₁ ×ᵇ E₂) x →ₗ[ℂ] (F₁ ×ᵇ F₂) x}

/-- **Entries of a symbol between direct sums.** If `s : E₁ ×ᵇ E₂ → F₁ ×ᵇ F₂` is a smooth
homogeneous symbol of degree `m`, so is each of its entries `prᵢ ∘ s ∘ inⱼ : Eⱼ → Fᵢ`; this is the
entry `F₁ ← E₁`. -/
theorem fst_comp_comp_inl_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m) :
    (fun x ξ ↦ LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)) ∈
      sectionHomogeneousCotangentSymbols n V₁ E₁ W₁ F₁ m :=
  comp_comp_mem_sectionHomogeneousCotangentSymbols (fstLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
    (inlLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_fstLinearMap)
    (fun _ _ ↦ sectionClassicalPrincipalSymbol_inlLinearMap) hs

/-- The entry `F₁ ← E₂` of a smooth homogeneous symbol `s : E₁ ×ᵇ E₂ → F₁ ×ᵇ F₂` of degree `m` is
a smooth homogeneous symbol of degree `m`. -/
theorem fst_comp_comp_inr_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m) :
    (fun x ξ ↦ LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x)) ∈
      sectionHomogeneousCotangentSymbols n V₂ E₂ W₁ F₁ m :=
  comp_comp_mem_sectionHomogeneousCotangentSymbols (fstLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
    (inrLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_fstLinearMap)
    (fun _ _ ↦ sectionClassicalPrincipalSymbol_inrLinearMap) hs

/-- The entry `F₂ ← E₁` of a smooth homogeneous symbol `s : E₁ ×ᵇ E₂ → F₁ ×ᵇ F₂` of degree `m` is
a smooth homogeneous symbol of degree `m`. -/
theorem snd_comp_comp_inl_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m) :
    (fun x ξ ↦ LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)) ∈
      sectionHomogeneousCotangentSymbols n V₁ E₁ W₂ F₂ m :=
  comp_comp_mem_sectionHomogeneousCotangentSymbols (sndLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
    (inlLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_sndLinearMap)
    (fun _ _ ↦ sectionClassicalPrincipalSymbol_inlLinearMap) hs

/-- The entry `F₂ ← E₂` of a smooth homogeneous symbol `s : E₁ ×ᵇ E₂ → F₁ ×ᵇ F₂` of degree `m` is
a smooth homogeneous symbol of degree `m`. -/
theorem snd_comp_comp_inr_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m) :
    (fun x ξ ↦ LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x)) ∈
      sectionHomogeneousCotangentSymbols n V₂ E₂ W₂ F₂ m :=
  comp_comp_mem_sectionHomogeneousCotangentSymbols (sndLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
    (inrLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_sndLinearMap)
    (fun _ _ ↦ sectionClassicalPrincipalSymbol_inrLinearMap) hs

/-- **Block symbols.** The family `E₁ ×ᵇ E₂ → F₁ ×ᵇ F₂` with matrix `[[s₁₁, s₁₂], [s₂₁, s₂₂]]` of
smooth homogeneous symbols `sᵢⱼ : Eⱼ → Fᵢ` of degree `m`,

`(x, ξ) ↦ ((v₁, v₂) ↦ (s₁₁(x, ξ) v₁ + s₁₂(x, ξ) v₂, s₂₁(x, ξ) v₁ + s₂₂(x, ξ) v₂))`,

is a smooth homogeneous symbol of degree `m`. -/
theorem prod_coprod_mem_sectionHomogeneousCotangentSymbols
    (h₁₁ : s₁₁ ∈ sectionHomogeneousCotangentSymbols n V₁ E₁ W₁ F₁ m)
    (h₁₂ : s₁₂ ∈ sectionHomogeneousCotangentSymbols n V₂ E₂ W₁ F₁ m)
    (h₂₁ : s₂₁ ∈ sectionHomogeneousCotangentSymbols n V₁ E₁ W₂ F₂ m)
    (h₂₂ : s₂₂ ∈ sectionHomogeneousCotangentSymbols n V₂ E₂ W₂ F₂ m) :
    (fun x ξ ↦ ((s₁₁ x ξ).coprod (s₁₂ x ξ)).prod ((s₂₁ x ξ).coprod (s₂₂ x ξ)) :
        (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →
          (E₁ ×ᵇ E₂) x →ₗ[ℂ] (F₁ ×ᵇ F₂) x) ∈
      sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m := by
  -- The block is the sum of the four symbols `inᵢ ∘ sᵢⱼ ∘ prⱼ`.
  convert add_mem
    (add_mem
      (comp_comp_mem_sectionHomogeneousCotangentSymbols (inlLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
        (fstLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_inlLinearMap)
        (fun _ _ ↦ sectionClassicalPrincipalSymbol_fstLinearMap) h₁₁)
      (comp_comp_mem_sectionHomogeneousCotangentSymbols (inlLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
        (sndLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_inlLinearMap)
        (fun _ _ ↦ sectionClassicalPrincipalSymbol_sndLinearMap) h₁₂))
    (add_mem
      (comp_comp_mem_sectionHomogeneousCotangentSymbols (inrLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
        (fstLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_inrLinearMap)
        (fun _ _ ↦ sectionClassicalPrincipalSymbol_fstLinearMap) h₂₁)
      (comp_comp_mem_sectionHomogeneousCotangentSymbols (inrLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
        (sndLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_inrLinearMap)
        (fun _ _ ↦ sectionClassicalPrincipalSymbol_sndLinearMap) h₂₂)) using 1
  ext x ξ : 2
  ext <;> simp

/-- **Block symbols.** The family `E₁ ×ᵇ E₂ → F₁ ×ᵇ F₂` with matrix `[[s₁₁, s₁₂], [s₂₁, s₂₂]]` is a
smooth homogeneous symbol of degree `m` exactly when its four entries `sᵢⱼ : Eⱼ → Fᵢ` are. -/
theorem prod_coprod_mem_sectionHomogeneousCotangentSymbols_iff :
    (fun x ξ ↦ ((s₁₁ x ξ).coprod (s₁₂ x ξ)).prod ((s₂₁ x ξ).coprod (s₂₂ x ξ)) :
        (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →
          (E₁ ×ᵇ E₂) x →ₗ[ℂ] (F₁ ×ᵇ F₂) x) ∈
        sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m ↔
      s₁₁ ∈ sectionHomogeneousCotangentSymbols n V₁ E₁ W₁ F₁ m ∧
        s₁₂ ∈ sectionHomogeneousCotangentSymbols n V₂ E₂ W₁ F₁ m ∧
        s₂₁ ∈ sectionHomogeneousCotangentSymbols n V₁ E₁ W₂ F₂ m ∧
        s₂₂ ∈ sectionHomogeneousCotangentSymbols n V₂ E₂ W₂ F₂ m := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦
    prod_coprod_mem_sectionHomogeneousCotangentSymbols h₁₁ h₁₂ h₂₁ h₂₂⟩
  · convert fst_comp_comp_inl_mem_sectionHomogeneousCotangentSymbols h using 3 with x ξ
    ext; simp
  · convert fst_comp_comp_inr_mem_sectionHomogeneousCotangentSymbols h using 3 with x ξ
    ext; simp
  · convert snd_comp_comp_inl_mem_sectionHomogeneousCotangentSymbols h using 3 with x ξ
    ext; simp
  · convert snd_comp_comp_inr_mem_sectionHomogeneousCotangentSymbols h using 3 with x ξ
    ext; simp

/-- **Symbols between direct sums.** A family `s` of linear maps between the fibres of `E₁ ×ᵇ E₂`
and `F₁ ×ᵇ F₂` is a smooth homogeneous symbol of degree `m` exactly when its four entries
`prᵢ ∘ s ∘ inⱼ : Eⱼ → Fᵢ` are. -/
theorem mem_sectionHomogeneousCotangentSymbols_prod_iff :
    s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m ↔
      (fun x ξ ↦ LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)) ∈
          sectionHomogeneousCotangentSymbols n V₁ E₁ W₁ F₁ m ∧
        (fun x ξ ↦ LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x)) ∈
          sectionHomogeneousCotangentSymbols n V₂ E₂ W₁ F₁ m ∧
        (fun x ξ ↦ LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)) ∈
          sectionHomogeneousCotangentSymbols n V₁ E₁ W₂ F₂ m ∧
        (fun x ξ ↦ LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x)) ∈
          sectionHomogeneousCotangentSymbols n V₂ E₂ W₂ F₂ m := by
  -- `s` is the block symbol of its entries.
  have hs : s = fun x ξ ↦
      ((LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)).coprod
          (LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x))).prod
        ((LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)).coprod
          (LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x))) := by
    ext x ξ : 2
    ext v <;> simp [Prod.mk_zero_zero]
  conv_lhs => rw [hs]
  exact prod_coprod_mem_sectionHomogeneousCotangentSymbols_iff

/-! ### Continuous block symbols

Symbols that are only continuous, such as the lifts of homogeneous symbols from a factor of a
product manifold (`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol`), enter
the index theorems for continuous homotopies through the continuity of their readings in
trivializations. A block of such symbols has continuous readings as soon as its entries do. -/

section Continuous

variable
  {s₁₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] F₁ x}
  {s₁₂ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₂ x →ₗ[ℂ] F₁ x}
  {s₂₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] F₂ x}
  {s₂₂ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₂ x →ₗ[ℂ] F₂ x}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V₁]
  [∀ x, Module ℝ (E₁ x)] [VectorBundle ℝ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V₂]
  [∀ x, Module ℝ (E₂ x)] [VectorBundle ℝ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W₁]
  [∀ x, Module ℝ (F₁ x)] [VectorBundle ℝ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W₂]
  [∀ x, Module ℝ (F₂ x)] [VectorBundle ℝ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n)] in
/-- **Continuous readings of block symbols.** Let `e` be a chart and `S` a set of positions and
frequencies in it. If the readings `χ(x) ψ(x) ℓ(t'(sᵢⱼ(x, ξ) (t⁻¹ v)))` of the four entries
`sᵢⱼ : Eⱼ → Fᵢ`, in all trivializations of the atlases through smooth cutoffs supported in their
base sets, read in `e`, are continuous on `S`, then so are those of the block
`[[s₁₁, s₁₂], [s₂₁, s₂₂]] : E₁ ×ᵇ E₂ → F₁ ×ᵇ F₂`. This is the continuity counterpart of
`TauCeti.prod_coprod_mem_sectionHomogeneousCotangentSymbols`. -/
theorem continuousOn_chartCotangentSymbol_prod_coprod
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {S : Set (CoordinateSpace n × CoordinateSpace n)}
    (h₁₁ : ∀ (t : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ ⊆ t.baseSet) (v : V₁)
      (t' : Trivialization W₁ (π W₁ F₁)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ ⊆ t'.baseSet) (ℓ : W₁ →L[ℂ] ℂ),
      ContinuousOn (chartCotangentSymbol (fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) *
        ℓ (t'.continuousLinearMapAt ℂ x (s₁₁ x ξ (t.symm x v)))) e) S)
    (h₁₂ : ∀ (t : Trivialization V₂ (π V₂ E₂)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ ⊆ t.baseSet) (v : V₂)
      (t' : Trivialization W₁ (π W₁ F₁)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ ⊆ t'.baseSet) (ℓ : W₁ →L[ℂ] ℂ),
      ContinuousOn (chartCotangentSymbol (fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) *
        ℓ (t'.continuousLinearMapAt ℂ x (s₁₂ x ξ (t.symm x v)))) e) S)
    (h₂₁ : ∀ (t : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ ⊆ t.baseSet) (v : V₁)
      (t' : Trivialization W₂ (π W₂ F₂)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ ⊆ t'.baseSet) (ℓ : W₂ →L[ℂ] ℂ),
      ContinuousOn (chartCotangentSymbol (fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) *
        ℓ (t'.continuousLinearMapAt ℂ x (s₂₁ x ξ (t.symm x v)))) e) S)
    (h₂₂ : ∀ (t : Trivialization V₂ (π V₂ E₂)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ ⊆ t.baseSet) (v : V₂)
      (t' : Trivialization W₂ (π W₂ F₂)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ ⊆ t'.baseSet) (ℓ : W₂ →L[ℂ] ℂ),
      ContinuousOn (chartCotangentSymbol (fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) *
        ℓ (t'.continuousLinearMapAt ℂ x (s₂₂ x ξ (t.symm x v)))) e) S)
    (t : Trivialization (V₁ × V₂) (π (V₁ × V₂) (E₁ ×ᵇ E₂))) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V₁ × V₂)
    (t' : Trivialization (W₁ × W₂) (π (W₁ × W₂) (F₁ ×ᵇ F₂))) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet)
    (ℓ : W₁ × W₂ →L[ℂ] ℂ) :
    ContinuousOn (chartCotangentSymbol (fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) *
      ℓ (t'.continuousLinearMapAt ℂ x
        (((s₁₁ x ξ).coprod (s₁₂ x ξ)).prod ((s₂₁ x ξ).coprod (s₂₂ x ξ)) (t.symm x v)))) e) S := by
  -- The trivializations in the atlases of the direct sums are products.
  obtain ⟨t₁, t₂, _, _, rfl⟩ := (‹MemTrivializationAtlas t›).out
  obtain ⟨t₁', t₂', _, _, rfl⟩ := (‹MemTrivializationAtlas t'›).out
  have hψ₁ := hψ.trans Set.inter_subset_left
  have hψ₂ := hψ.trans Set.inter_subset_right
  have hχ₁ := hχ.trans Set.inter_subset_left
  have hχ₂ := hχ.trans Set.inter_subset_right
  refine (((h₁₁ t₁ ψ hψ₁ v.1 t₁' χ hχ₁ (ℓ.comp (ContinuousLinearMap.inl ℂ W₁ W₂))).add
    (h₁₂ t₂ ψ hψ₂ v.2 t₁' χ hχ₁ (ℓ.comp (ContinuousLinearMap.inl ℂ W₁ W₂)))).add
    ((h₂₁ t₁ ψ hψ₁ v.1 t₂' χ hχ₂ (ℓ.comp (ContinuousLinearMap.inr ℂ W₁ W₂))).add
    (h₂₂ t₂ ψ hψ₂ v.2 t₂' χ hχ₂ (ℓ.comp (ContinuousLinearMap.inr ℂ W₁ W₂))))).congr fun z _ ↦ ?_
  simp only [chartCotangentSymbol_apply, Pi.add_apply]
  set x := e.symm z.1
  rcases eq_or_ne (χ x * ψ x) 0 with h | h
  · simp [h]
  -- Where the cutoffs do not vanish, the point lies in the base sets of all four trivializations,
  -- on which they are linear equivalences of the fibres, and those of the products are the
  -- products of those of the factors.
  have hx : x ∈ (t₁.prod t₂).baseSet := hψ (subset_tsupport _ (right_ne_zero_of_mul h))
  have hx' : x ∈ (t₁'.prod t₂').baseSet := hχ (subset_tsupport _ (left_ne_zero_of_mul h))
  rw [← Trivialization.symmL_apply (R := ℂ) _ hx,
    ← Trivialization.symm_continuousLinearEquivAt_eq' _ hx,
    ← Trivialization.coe_continuousLinearEquivAt_eq _ hx',
    Trivialization.continuousLinearEquivAt_prod, Trivialization.continuousLinearEquivAt_prod]
  simp only [← Trivialization.symmL_apply (R := ℂ) t₁ hx.1,
    ← Trivialization.symmL_apply (R := ℂ) t₂ hx.2,
    ← Trivialization.symm_continuousLinearEquivAt_eq' t₁ hx.1,
    ← Trivialization.symm_continuousLinearEquivAt_eq' t₂ hx.2,
    ← Trivialization.coe_continuousLinearEquivAt_eq t₁' hx'.1,
    ← Trivialization.coe_continuousLinearEquivAt_eq t₂' hx'.2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← mul_add, ← map_add,
    Prod.mk_add_mk, add_zero, zero_add]
  -- Both sides are `ℓ` of the same pair: the product equivalences act componentwise.
  rfl

end Continuous

end TauCeti
