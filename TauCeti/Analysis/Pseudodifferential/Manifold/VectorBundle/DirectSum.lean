/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod

/-!
# Pseudodifferential operators between direct sums of vector bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E₁`, `E₂`, `F₁`, `F₂` smooth complex vector bundles
over `M` with finite-dimensional model fibres. An operator `P : Γ(E₁ ⊕ E₂) → Γ(F₁ ⊕ F₂)` between
the sections of the direct sums `E₁ ×ᵇ E₂` and `F₁ ×ᵇ F₂` is a `2 × 2` matrix of operators
`Pᵢⱼ : Γ(Eⱼ) → Γ(Fᵢ)` (`ContMDiffSection.blockLinearMap`,
`ContMDiffSection.blockLinearMap_entries`).
This file proves that `P` is a classical pseudodifferential operator of order `m`
(`TauCeti.sectionClassicalPseudodifferentialOperators`) exactly when its four entries are
(`TauCeti.blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff`,
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_prod_iff`).

The projections `Γ(E₁ ×ᵇ E₂) → Γ(Eⱼ)` and the inclusions `Γ(Eⱼ) → Γ(E₁ ×ᵇ E₂)` are linear over the
smooth functions, so they are pseudodifferential operators of order `0`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`). The entries of `P`
are the compositions of `P` with them, and `P` is the sum of the compositions `inᵢ ∘ Pᵢⱼ ∘ prⱼ`.
Both directions are therefore instances of the composition theorem for operators between bundles
(`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`), whose middle bundles here are
the summands and the direct sums, all with finite-dimensional fibres.

Operators between direct sums occur as the folded operators of index theory. For
`P : Γ(E₀) → Γ(E₁)` with formal adjoint `P* : Γ(E₁) → Γ(E₀)`, the formally self-adjoint operator
`D_P = [[0, P*], [P, 0]]` on `Γ(E₀ ⊕ E₁)` has order `m` exactly when `P` and `P*` do
(`TauCeti.blockLinearMap_zero₁₁_zero₂₂_mem_sectionClassicalPseudodifferentialOperators_iff`). The
direct sum `P₁ ⊕ P₂` of two operators has order `m` exactly when `P₁` and `P₂` do
(`TauCeti.blockLinearMap_zero₁₂_zero₂₁_mem_sectionClassicalPseudodifferentialOperators_iff`). For a
complex of operators of order `m` with two even and two odd terms, the operator `d + d*` from the
even to the odd terms is a block operator whose entries are differentials, formal adjoints of
differentials and zeros; longer complexes need iterated block decompositions.

**Principal symbols.** The fibre of `E₁ ×ᵇ E₂` at `x` is `E₁ₓ × E₂ₓ`. The projections and
inclusions of sections have as principal symbols of order `0` the projections and inclusions of
the fibres, at every nonzero covector (`TauCeti.sectionClassicalPrincipalSymbol_fstLinearMap` and
its analogues): they are bundle maps, whose principal symbols are their fibre maps
(`TauCeti.sectionClassicalPrincipalSymbol_eq_of_map_smul`). Since the principal symbol of a
composition is the composition of the principal symbols, the principal symbol of the block
operator `[[P₁₁, P₁₂], [P₂₁, P₂₂]]` is the block matrix

`σ_m(P)(x, ξ) (v₁, v₂) = (σ_m(P₁₁)(x, ξ) v₁ + σ_m(P₁₂)(x, ξ) v₂,
  σ_m(P₂₁)(x, ξ) v₁ + σ_m(P₂₂)(x, ξ) v₂)`

(`TauCeti.sectionClassicalPrincipalSymbol_blockLinearMap`). Hence the direct sum `P₁ ⊕ P₂` is
elliptic exactly when `P₁` and `P₂` are, and so is `[[0, Q], [P, 0]]` exactly when `P` and `Q`
are. In particular the folded operator `D_P = [[0, P*], [P, 0]]` of an operator `P` and a formal
adjoint `P*` is elliptic exactly when `P` is
(`TauCeti.isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff_of_isFormalAdjoint`): the
formal adjoint of an elliptic operator is elliptic.

## Main results

* `TauCeti.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  `TauCeti.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  `TauCeti.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  `TauCeti.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators`: the projections and
  inclusions of sections of a direct sum have order `0`.
* `TauCeti.blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff`: the block operator
  with entries `Pᵢⱼ` has order `m` exactly when every `Pᵢⱼ` does.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_prod_iff`: an operator between direct
  sums has order `m` exactly when its four entries do.
* `TauCeti.blockLinearMap_zero₁₁_zero₂₂_mem_sectionClassicalPseudodifferentialOperators_iff` and
  `TauCeti.blockLinearMap_zero₁₂_zero₂₁_mem_sectionClassicalPseudodifferentialOperators_iff`: the
  antidiagonal operator `[[0, Q], [P, 0]]` and the diagonal operator `[[P₁, 0], [0, P₂]]`.
* `TauCeti.sectionClassicalPrincipalSymbol_blockLinearMap`,
  `TauCeti.sectionClassicalPrincipalSymbol_eq_prod_coprod`: the principal symbol of an operator
  between direct sums is the block matrix of the principal symbols of its entries.
* `TauCeti.isSectionClassicalElliptic_blockLinearMap_zero₁₂_zero₂₁_iff` and
  `TauCeti.isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff`: the diagonal and
  antidiagonal operators are elliptic exactly when their two nonzero entries are, also pointwise
  (`TauCeti.isSectionClassicalEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff`,
  `TauCeti.isSectionClassicalEllipticAt_blockLinearMap_zero₁₁_zero₂₂_iff`).
* `TauCeti.isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff_of_isFormalAdjoint`: the
  folded operator `[[0, P*], [P, 0]]` is elliptic exactly when `P` is.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles, defined through their matrix
  entries in local frames).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §7
  (the operator `d + d*` of an elliptic complex) and §9 (the operator `[[0, P*], [P, 0]]` in the
  product of two elliptic operators).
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

namespace TauCeti

/-! ### Projections and inclusions -/

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The projection `Γ(E₁ ×ᵇ E₂) → Γ(E₁)` is a classical pseudodifferential operator of order `0`. -/
theorem fstLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (fstLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The projection `Γ(E₁ ×ᵇ E₂) → Γ(E₂)` is a classical pseudodifferential operator of order `0`. -/
theorem sndLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (sndLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The inclusion `Γ(E₁) → Γ(E₁ ×ᵇ E₂)` is a classical pseudodifferential operator of order `0`. -/
theorem inlLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (inlLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The inclusion `Γ(E₂) → Γ(E₁ ×ᵇ E₂)` is a classical pseudodifferential operator of order `0`. -/
theorem inrLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (inrLinearMap_smul_function · ·)

/-! ### Block operators -/

variable {m : ℝ}

/-- **Block operators.** The operator `Γ(E₁ ×ᵇ E₂) → Γ(F₁ ×ᵇ F₂)` with matrix
`[[P₁₁, P₁₂], [P₂₁, P₂₂]]` is a classical pseudodifferential operator of order `m` exactly when its
four entries `Pᵢⱼ : Γ(Eⱼ) → Γ(Fᵢ)` are. -/
theorem blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff
    {P₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    {P₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    {P₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
    {P₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯} :
    blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ ∈ sectionClassicalPseudodifferentialOperators m ↔
      P₁₁ ∈ sectionClassicalPseudodifferentialOperators m ∧
        P₁₂ ∈ sectionClassicalPseudodifferentialOperators m ∧
          P₂₁ ∈ sectionClassicalPseudodifferentialOperators m ∧
            P₂₂ ∈ sectionClassicalPseudodifferentialOperators m := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦ ?_⟩
  -- each entry is the block operator between a projection and an inclusion
  · simpa using comp_comp_mem_sectionClassicalPseudodifferentialOperators
      fstLinearMap_mem_sectionClassicalPseudodifferentialOperators h
      inlLinearMap_mem_sectionClassicalPseudodifferentialOperators
  · simpa using comp_comp_mem_sectionClassicalPseudodifferentialOperators
      fstLinearMap_mem_sectionClassicalPseudodifferentialOperators h
      inrLinearMap_mem_sectionClassicalPseudodifferentialOperators
  · simpa using comp_comp_mem_sectionClassicalPseudodifferentialOperators
      sndLinearMap_mem_sectionClassicalPseudodifferentialOperators h
      inlLinearMap_mem_sectionClassicalPseudodifferentialOperators
  · simpa using comp_comp_mem_sectionClassicalPseudodifferentialOperators
      sndLinearMap_mem_sectionClassicalPseudodifferentialOperators h
      inrLinearMap_mem_sectionClassicalPseudodifferentialOperators
  -- the block operator is the sum of the four operators `inᵢ ∘ Pᵢⱼ ∘ prⱼ`
  rw [blockLinearMap_def, LinearMap.comp_add, LinearMap.comp_add]
  exact add_mem
    (add_mem
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        inlLinearMap_mem_sectionClassicalPseudodifferentialOperators h₁₁
        fstLinearMap_mem_sectionClassicalPseudodifferentialOperators)
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        inlLinearMap_mem_sectionClassicalPseudodifferentialOperators h₁₂
        sndLinearMap_mem_sectionClassicalPseudodifferentialOperators))
    (add_mem
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        inrLinearMap_mem_sectionClassicalPseudodifferentialOperators h₂₁
        fstLinearMap_mem_sectionClassicalPseudodifferentialOperators)
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        inrLinearMap_mem_sectionClassicalPseudodifferentialOperators h₂₂
        sndLinearMap_mem_sectionClassicalPseudodifferentialOperators))

/-- **Operators between direct sums.** An operator `P : Γ(E₁ ×ᵇ E₂) → Γ(F₁ ×ᵇ F₂)` is a classical
pseudodifferential operator of order `m` exactly when its four entries `prᵢ ∘ P ∘ inⱼ` are. -/
theorem mem_sectionClassicalPseudodifferentialOperators_prod_iff
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, E₁ ×ᵇ E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, F₁ ×ᵇ F₂⟯} :
    P ∈ sectionClassicalPseudodifferentialOperators m ↔
      fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
          inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
        sectionClassicalPseudodifferentialOperators m ∧
      fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
          inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
        sectionClassicalPseudodifferentialOperators m ∧
      sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
          inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
        sectionClassicalPseudodifferentialOperators m ∧
      sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
          inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
        sectionClassicalPseudodifferentialOperators m := by
  conv_lhs => rw [← blockLinearMap_entries P]
  exact blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff

/-- **Antidiagonal operators.** For `P : Γ(E₁) → Γ(F₂)` and `Q : Γ(E₂) → Γ(F₁)`, the operator
`[[0, Q], [P, 0]] : Γ(E₁ ×ᵇ E₂) → Γ(F₁ ×ᵇ F₂)` is a classical pseudodifferential operator of
order `m` exactly when `P` and `Q` are. With `F₁ = E₁`, `F₂ = E₂` and `Q` a formal adjoint of `P`,
this is the formally self-adjoint operator `[[0, P*], [P, 0]]` on `Γ(E₁ ⊕ E₂)`. -/
theorem blockLinearMap_zero₁₁_zero₂₂_mem_sectionClassicalPseudodifferentialOperators_iff
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯} :
    blockLinearMap 0 Q P 0 ∈ sectionClassicalPseudodifferentialOperators m ↔
      P ∈ sectionClassicalPseudodifferentialOperators m ∧
        Q ∈ sectionClassicalPseudodifferentialOperators m := by
  simp [blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff, zero_mem, and_comm]

/-- **Diagonal operators.** For `P₁ : Γ(E₁) → Γ(F₁)` and `P₂ : Γ(E₂) → Γ(F₂)`, the direct sum
`[[P₁, 0], [0, P₂]] : Γ(E₁ ×ᵇ E₂) → Γ(F₁ ×ᵇ F₂)` is a classical pseudodifferential operator of
order `m` exactly when `P₁` and `P₂` are. -/
theorem blockLinearMap_zero₁₂_zero₂₁_mem_sectionClassicalPseudodifferentialOperators_iff
    {P₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    {P₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯} :
    blockLinearMap P₁ 0 0 P₂ ∈ sectionClassicalPseudodifferentialOperators m ↔
      P₁ ∈ sectionClassicalPseudodifferentialOperators m ∧
        P₂ ∈ sectionClassicalPseudodifferentialOperators m := by
  simp [blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff, zero_mem]

/-! ### Principal symbols -/

section PrincipalSymbol

variable {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}

/-- The projection `Γ(E₁ ×ᵇ E₂) → Γ(E₁)` has principal symbol of order `0` the projection
`E₁ₓ × E₂ₓ → E₁ₓ` at every nonzero covector `ξ ∈ T*ₓM`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_fstLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ =
      LinearMap.fst ℂ (E₁ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul (fstLinearMap_smul_function · ·) hξ
    fun _ ↦ by simp

/-- The projection `Γ(E₁ ×ᵇ E₂) → Γ(E₂)` has principal symbol of order `0` the projection
`E₁ₓ × E₂ₓ → E₂ₓ` at every nonzero covector `ξ ∈ T*ₓM`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_sndLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ =
      LinearMap.snd ℂ (E₁ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul (sndLinearMap_smul_function · ·) hξ
    fun _ ↦ by simp

/-- The inclusion `Γ(E₁) → Γ(E₁ ×ᵇ E₂)` has principal symbol of order `0` the inclusion
`E₁ₓ → E₁ₓ × E₂ₓ` at every nonzero covector `ξ ∈ T*ₓM`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_inlLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ =
      LinearMap.inl ℂ (E₁ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul (inlLinearMap_smul_function · ·) hξ
    fun _ ↦ by simp

/-- The inclusion `Γ(E₂) → Γ(E₁ ×ᵇ E₂)` has principal symbol of order `0` the inclusion
`E₂ₓ → E₁ₓ × E₂ₓ` at every nonzero covector `ξ ∈ T*ₓM`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_inrLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ =
      LinearMap.inr ℂ (E₁ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul (inrLinearMap_smul_function · ·) hξ
    fun _ ↦ by simp

variable {m : ℝ}
  {P₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
  {P₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
  {P₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
  {P₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}

/-- **The principal symbol of a block operator** is the block matrix of the principal symbols of
its entries: for `Pᵢⱼ : Γ(Eⱼ) → Γ(Fᵢ)` of order `m`, the operator
`[[P₁₁, P₁₂], [P₂₁, P₂₂]] : Γ(E₁ ×ᵇ E₂) → Γ(F₁ ×ᵇ F₂)` has principal symbol

`σ_m(P)(x, ξ) (v₁, v₂) = (σ_m(P₁₁)(x, ξ) v₁ + σ_m(P₁₂)(x, ξ) v₂,
  σ_m(P₂₁)(x, ξ) v₁ + σ_m(P₂₂)(x, ξ) v₂)`. -/
theorem sectionClassicalPrincipalSymbol_blockLinearMap
    (h₁₁ : P₁₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₁₂ : P₁₂ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂₁ : P₂₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂₂ : P₂₂ ∈ sectionClassicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂) x ξ =
      ((sectionClassicalPrincipalSymbol m P₁₁ x ξ).coprod
          (sectionClassicalPrincipalSymbol m P₁₂ x ξ)).prod
        ((sectionClassicalPrincipalSymbol m P₂₁ x ξ).coprod
          (sectionClassicalPrincipalSymbol m P₂₂ x ξ)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · ext <;> simp [sectionClassicalPrincipalSymbol_zero_covector]
  -- The block operator is the sum of the four operators `inᵢ ∘ Pᵢⱼ ∘ prⱼ`.
  have hfst := fstLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (n := n) (V₁ := V₁) (V₂ := V₂) (E₁ := E₁) (E₂ := E₂)
  have hsnd := sndLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (n := n) (V₁ := V₁) (V₂ := V₂) (E₁ := E₁) (E₂ := E₂)
  have hinl := inlLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (n := n) (V₁ := W₁) (V₂ := W₂) (E₁ := F₁) (E₂ := F₂)
  have hinr := inrLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (n := n) (V₁ := W₁) (V₂ := W₂) (E₁ := F₁) (E₂ := F₂)
  have h₁ := comp_comp_mem_sectionClassicalPseudodifferentialOperators hinl h₁₁ hfst
  have h₂ := comp_comp_mem_sectionClassicalPseudodifferentialOperators hinl h₁₂ hsnd
  have h₃ := comp_comp_mem_sectionClassicalPseudodifferentialOperators hinr h₂₁ hfst
  have h₄ := comp_comp_mem_sectionClassicalPseudodifferentialOperators hinr h₂₂ hsnd
  rw [blockLinearMap_def, LinearMap.comp_add, LinearMap.comp_add,
    sectionClassicalPrincipalSymbol_add (add_mem h₁ h₂) (add_mem h₃ h₄),
    sectionClassicalPrincipalSymbol_add h₁ h₂, sectionClassicalPrincipalSymbol_add h₃ h₄,
    sectionClassicalPrincipalSymbol_comp_comp hinl h₁₁ hfst,
    sectionClassicalPrincipalSymbol_comp_comp hinl h₁₂ hsnd,
    sectionClassicalPrincipalSymbol_comp_comp hinr h₂₁ hfst,
    sectionClassicalPrincipalSymbol_comp_comp hinr h₂₂ hsnd]
  -- The projections and inclusions contribute their fibre maps.
  ext <;> simp [hξ]

/-- **The principal symbol of an operator between direct sums** is the block matrix of the
principal symbols of its entries `prᵢ ∘ P ∘ inⱼ`. -/
theorem sectionClassicalPrincipalSymbol_eq_prod_coprod
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, E₁ ×ᵇ E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, F₁ ×ᵇ F₂⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m P x ξ =
      ((sectionClassicalPrincipalSymbol m
            (fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
              inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ).coprod
          (sectionClassicalPrincipalSymbol m
            (fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
              inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ)).prod
        ((sectionClassicalPrincipalSymbol m
            (sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
              inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ).coprod
          (sectionClassicalPrincipalSymbol m
            (sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
              inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ)) := by
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := mem_sectionClassicalPseudodifferentialOperators_prod_iff.1 hP
  conv_lhs => rw [← blockLinearMap_entries P]
  exact sectionClassicalPrincipalSymbol_blockLinearMap h₁₁ h₁₂ h₂₁ h₂₂ x ξ

/-! ### Ellipticity -/

section Ellipticity

variable {P₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
  {P₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}

/-- **Diagonal operators.** For `P₁ : Γ(E₁) → Γ(F₁)` and `P₂ : Γ(E₂) → Γ(F₂)` of order `m`, the
direct sum `[[P₁, 0], [0, P₂]]` is elliptic at `x` exactly when `P₁` and `P₂` are: its principal
symbol is `σ_m(P₁)(x, ξ) × σ_m(P₂)(x, ξ)`. -/
theorem isSectionClassicalEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff
    (h₁ : P₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂ : P₂ ∈ sectionClassicalPseudodifferentialOperators m) {x : M} :
    IsSectionClassicalEllipticAt m (blockLinearMap P₁ 0 0 P₂) x ↔
      IsSectionClassicalEllipticAt m P₁ x ∧ IsSectionClassicalEllipticAt m P₂ x := by
  have hσ (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      ⇑(sectionClassicalPrincipalSymbol m (blockLinearMap P₁ 0 0 P₂) x ξ) =
        Prod.map (sectionClassicalPrincipalSymbol m P₁ x ξ)
          (sectionClassicalPrincipalSymbol m P₂ x ξ) := by
    ext v <;> simp [sectionClassicalPrincipalSymbol_blockLinearMap h₁ (zero_mem _) (zero_mem _) h₂,
      sectionClassicalPrincipalSymbol_zero]
  simp only [isSectionClassicalEllipticAt_iff, hσ, Prod.map_bijective, ← forall_and]

/-- **Antidiagonal operators.** For `P : Γ(E₁) → Γ(F₂)` and `Q : Γ(E₂) → Γ(F₁)` of order `m`, the
operator `[[0, Q], [P, 0]]` is elliptic at `x` exactly when `P` and `Q` are: its principal symbol
sends `(v₁, v₂)` to `(σ_m(Q)(x, ξ) v₂, σ_m(P)(x, ξ) v₁)`. With `F₁ = E₁`, `F₂ = E₂` and `Q` a formal
adjoint of `P`, this is the operator `[[0, P*], [P, 0]]`, elliptic exactly when `P` and `P*` are. -/
theorem isSectionClassicalEllipticAt_blockLinearMap_zero₁₁_zero₂₂_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) {x : M} :
    IsSectionClassicalEllipticAt m (blockLinearMap 0 Q P 0) x ↔
      IsSectionClassicalEllipticAt m P x ∧ IsSectionClassicalEllipticAt m Q x := by
  have hσ (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      ⇑(sectionClassicalPrincipalSymbol m (blockLinearMap 0 Q P 0) x ξ) =
        Prod.map (sectionClassicalPrincipalSymbol m Q x ξ)
          (sectionClassicalPrincipalSymbol m P x ξ) ∘ Prod.swap := by
    ext v <;> simp [sectionClassicalPrincipalSymbol_blockLinearMap (zero_mem _) hQ hP (zero_mem _),
      sectionClassicalPrincipalSymbol_zero]
  simp only [isSectionClassicalEllipticAt_iff, hσ,
    Function.Bijective.of_comp_iff _ Prod.swap_bijective, Prod.map_bijective, ← forall_and]
  exact forall₂_congr fun _ _ ↦ and_comm

/-- **Diagonal operators.** The direct sum `[[P₁, 0], [0, P₂]]` of operators of order `m` is
elliptic exactly when `P₁` and `P₂` are. -/
theorem isSectionClassicalElliptic_blockLinearMap_zero₁₂_zero₂₁_iff
    (h₁ : P₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂ : P₂ ∈ sectionClassicalPseudodifferentialOperators m) :
    IsSectionClassicalElliptic m (blockLinearMap P₁ 0 0 P₂) ↔
      IsSectionClassicalElliptic m P₁ ∧ IsSectionClassicalElliptic m P₂ := by
  simp only [isSectionClassicalElliptic_iff,
    isSectionClassicalEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff h₁ h₂, forall_and]

/-- **Antidiagonal operators.** The operator `[[0, Q], [P, 0]]`, for `P` and `Q` of order `m`, is
elliptic exactly when `P` and `Q` are. -/
theorem isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) :
    IsSectionClassicalElliptic m (blockLinearMap 0 Q P 0) ↔
      IsSectionClassicalElliptic m P ∧ IsSectionClassicalElliptic m Q := by
  simp only [isSectionClassicalElliptic_iff,
    isSectionClassicalEllipticAt_blockLinearMap_zero₁₁_zero₂₂_iff hP hQ, forall_and]

end Ellipticity

end PrincipalSymbol

/-! ### The folded operator of an operator and its formal adjoint -/

section FormalAdjoint

open MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {m : ℝ} {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- **The folded operator `[[0, P*], [P, 0]]` is elliptic exactly when `P` is.** Let `E` and `F`
carry smooth real inner products invariant under multiplication by `i`, and let `μ` have a smooth
positive density. If `P : Γ(E) → Γ(F)` has order `m` and `Q : Γ(F) → Γ(E)` is a properly supported
formal adjoint of `P` for `μ`, then `Q` has order `m`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`), so the operator
`[[0, Q], [P, 0]]` on `Γ(E ×ᵇ F)` has order `m`, and it is elliptic exactly when `P` is. -/
theorem isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    IsSectionClassicalElliptic m (blockLinearMap 0 Q P 0) ↔ IsSectionClassicalElliptic m P := by
  rw [isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff hP
      (mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP hQ hPQ),
    isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP hQ hPQ, and_self]

end FormalAdjoint

end TauCeti
