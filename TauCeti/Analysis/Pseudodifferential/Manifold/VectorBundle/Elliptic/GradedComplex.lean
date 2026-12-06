/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Folded
public import TauCeti.LinearAlgebra.Pi.Decomposition

/-!
# The Euler characteristic of an elliptic complex of any length

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and consider a finite complex of classical pseudodifferential operators of a common order
`m > 0` between smooth complex vector bundles with Hermitian metrics. Write its terms of even
degree as `Xₖ` and those of odd degree as `Yₖ`, for `k` in a finite index set `ι`, so that the
complex reads

`Γ(X₀) --a₀--> Γ(Y₀) --b₀--> Γ(X₁) --a₁--> Γ(Y₁) --b₁--> ⋯`.

Here `aₖ : Γ(Xₖ) → Γ(Yₖ)` and `bₖ : Γ(Yₖ) → Γ(X_{τ k})`, for a permutation `τ` of `ι` giving the
next even term. A complex `E₀ → E₁ → ⋯ → E_{2N+1}` is the case `ι = Fin (N + 1)`,
`Xₖ = E_{2k}`, `Yₖ = E_{2k+1}`, `τ = finRotate (N + 1)`, with `b_N = 0`; a complex with an odd
number of terms is padded by the zero bundle. The complex relations are `bₖ ∘ aₖ = 0` and
`a_{τ k} ∘ bₖ = 0`, and its smooth cohomology is `ker a_{τ k} ⧸ range bₖ` at `X_{τ k}` and
`ker bₖ ⧸ range aₖ` at `Yₖ`.

Atiyah and Singer (I, §7) fold the complex into an operator from the sum of the even terms to the
sum of the odd terms. Here these sums are bundles `E` and `F` with smooth Hermitian metrics,
decomposed orthogonally into the `Xₖ` and the `Yₖ`: there are operators of order `0`,
`Jₖ : Γ(Xₖ) → Γ(E)` with formal adjoints `pₖ`, and `J'ₖ : Γ(Yₖ) → Γ(F)` with formal adjoints
`p'ₖ`, such that `pₖ Jₖ = id`, `pₖ Jₗ = 0` for `k ≠ l` and `∑ₖ Jₖ pₖ = id`
(`LinearMap.IsPiDecomposition`), and likewise for the `J'ₖ`. The model is
`Ω^even = ⊕ₖ Ω^{2k}`. The **folded operator** is

`D = ∑ₖ J'ₖ aₖ pₖ + ∑ₖ J'ₖ bₖ' p_{τ k} : Γ(E) → Γ(F)`,

that is `d + d*` from the even to the odd terms, where `aₖ'`, `bₖ'` are formal adjoints of `aₖ`,
`bₖ` for `μ` and the metrics. This file proves:

* `D` is elliptic exactly when the symbol sequence of the complex is exact at every term and every
  nonzero covector
  (`TauCeti.isSectionClassicalElliptic_sum_comp_comp_add_sum_comp_comp_iff`);
* when `D` is elliptic, for every real `s` the index of `D : H^s(M; E) → H^{s - m}(M; F)` is the
  Euler characteristic

  `∑ₖ dim (ker a_{τ k} ⧸ range bₖ) - ∑ₖ dim (ker bₖ ⧸ range aₖ)`

  of the complex (`index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`).

## The argument

The operators `P = ∑ₖ J'ₖ aₖ pₖ : Γ(E) → Γ(F)` and `Q = ∑ₖ J_{τ k} bₖ p'ₖ : Γ(F) → Γ(E)` form a
two-periodic complex, with formal adjoints `P' = ∑ₖ Jₖ aₖ' p'ₖ` and `Q' = ∑ₖ J'ₖ bₖ' p_{τ k}`, and
`D = P + Q'`. So the index theorem for two-periodic complexes
(`index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient`, in the
namespace `TauCeti.IsSectionClassicalElliptic`) and its ellipticity criterion
(`TauCeti.isSectionClassicalElliptic_add_iff_exact`) apply. Through the identifications
`Γ(E) ≃ Π k, Γ(Xₖ)` and `Γ(F) ≃ Π k, Γ(Yₖ)` given by the decompositions
(`LinearEquiv.ofPiDecomposition`), `P` and `Q` are the componentwise maps of the `aₖ` and of the
`bₖ`, so the cohomology of the folded complex splits into that of the original complex
(`LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range`). On the fibres the principal
symbols of the `Jₖ` and `pₖ` decompose `E_x` and `F_x` in the same way, and the symbol sequences
of the folded complex are exact exactly when those of the original complex are
(`LinearEquiv.exact_symm_comp_piMap_comp_iff`).

## Main results

* `TauCeti.sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators`,
  `TauCeti.sectionClassicalPrincipalSymbol_sum_comp_comp`, `TauCeti.integral_inner_sum_comp_comp`:
  the order, principal symbol and formal adjoint of an operator `∑ₖ Lₖ Tₖ Rₖ` assembled from
  blocks.
* `LinearMap.IsPiDecomposition.sectionClassicalPrincipalSymbol`: the principal symbols of
  operators of order `0` decomposing the sections decompose the fibres.
* `TauCeti.isSectionClassicalElliptic_sum_comp_comp_add_sum_comp_comp_iff`: the folded operator is
  elliptic exactly when the complex is.
* `index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: its index is the Euler characteristic of the complex.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and the Euler characteristic as the index of the folded
  operator).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} [Fintype ι]
  {VX : ι → Type*} [∀ k, NormedAddCommGroup (VX k)] [∀ k, NormedSpace ℂ (VX k)]
  [∀ k, FiniteDimensional ℂ (VX k)] {X : ι → M → Type*}
  [∀ k, TopologicalSpace (TotalSpace (VX k) (X k))] [∀ k x, NormedAddCommGroup (X k x)]
  [∀ k x, InnerProductSpace ℂ (X k x)] [∀ k, FiberBundle (VX k) (X k)]
  [∀ k, VectorBundle ℝ (VX k) (X k)] [∀ k, VectorBundle ℂ (VX k) (X k)]
  [∀ k, ContMDiffVectorBundle ∞ (VX k) (X k) 𝓘(ℝ, CoordinateSpace n)]
  {VY : ι → Type*} [∀ k, NormedAddCommGroup (VY k)] [∀ k, NormedSpace ℂ (VY k)]
  [∀ k, FiniteDimensional ℂ (VY k)] {Y : ι → M → Type*}
  [∀ k, TopologicalSpace (TotalSpace (VY k) (Y k))] [∀ k x, NormedAddCommGroup (Y k x)]
  [∀ k x, InnerProductSpace ℂ (Y k x)] [∀ k, FiberBundle (VY k) (Y k)]
  [∀ k, VectorBundle ℝ (VY k) (Y k)] [∀ k, VectorBundle ℂ (VY k) (Y k)]
  [∀ k, ContMDiffVectorBundle ∞ (VY k) (Y k) 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

/-! ### Block-diagonal operators -/

section Blocks

variable {L : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {T : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯}
  {R : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- An operator `∑ₖ Lₖ Tₖ Rₖ : Γ(E) → Γ(F)` assembled from blocks `Tₖ : Γ(Xₖ) → Γ(Yₖ)` of order
`m`, through operators `Rₖ : Γ(E) → Γ(Xₖ)` and `Lₖ : Γ(Yₖ) → Γ(F)` of order `0`, has order `m`. -/
theorem sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators
    (hL : ∀ k, L k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hT : ∀ k, T k ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : ∀ k, R k ∈ sectionClassicalPseudodifferentialOperators 0) :
    ∑ k, L k ∘ₗ T k ∘ₗ R k ∈ sectionClassicalPseudodifferentialOperators m :=
  Submodule.sum_mem _ fun k _ ↦ by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators (hL k)
      (comp_mem_sectionClassicalPseudodifferentialOperators (hT k) (hR k))

/-- The principal symbol of `∑ₖ Lₖ Tₖ Rₖ`, for `Tₖ` of order `m` and `Lₖ`, `Rₖ` of order `0`, is
`∑ₖ σ₀(Lₖ) σ_m(Tₖ) σ₀(Rₖ)`. -/
theorem sectionClassicalPrincipalSymbol_sum_comp_comp
    (hL : ∀ k, L k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hT : ∀ k, T k ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : ∀ k, R k ∈ sectionClassicalPseudodifferentialOperators 0) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (∑ k, L k ∘ₗ T k ∘ₗ R k) x ξ =
      ∑ k, sectionClassicalPrincipalSymbol 0 (L k) x ξ ∘ₗ
        sectionClassicalPrincipalSymbol m (T k) x ξ ∘ₗ
          sectionClassicalPrincipalSymbol 0 (R k) x ξ := by
  rw [sectionClassicalPrincipalSymbol_sum _ fun k _ ↦ by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators (hL k)
      (comp_mem_sectionClassicalPseudodifferentialOperators (hT k) (hR k))]
  exact Finset.sum_congr rfl fun k _ ↦
    sectionClassicalPrincipalSymbol_comp_comp (hL k) (hT k) (hR k) x ξ

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
  {L' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯}
  {T' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯}
  {R' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [∀ k, FiniteDimensional ℂ (VX k)]
  [∀ k, ContMDiffVectorBundle ∞ (VX k) (X k) 𝓘(ℝ, CoordinateSpace n)]
  [∀ k, FiniteDimensional ℂ (VY k)]
  [∀ k, ContMDiffVectorBundle ∞ (VY k) (Y k) 𝓘(ℝ, CoordinateSpace n)] in
/-- If `L'ₖ`, `T'ₖ`, `R'ₖ` are formal adjoints of `Lₖ`, `Tₖ`, `Rₖ` for `μ` and the Hermitian
metrics, then `∑ₖ R'ₖ T'ₖ L'ₖ` is a formal adjoint of `∑ₖ Lₖ Tₖ Rₖ`. -/
theorem integral_inner_sum_comp_comp
    (hLL' : ∀ k u v, ∫ x, ⟪L k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, L' k v x⟫_ℂ ∂μ)
    (hTT' : ∀ k u v, ∫ x, ⟪T k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, T' k v x⟫_ℂ ∂μ)
    (hRR' : ∀ k u v, ∫ x, ⟪R k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, R' k v x⟫_ℂ ∂μ) (u v) :
    ∫ x, ⟪(∑ k, L k ∘ₗ T k ∘ₗ R k) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (∑ k, R' k ∘ₗ T' k ∘ₗ L' k) v x⟫_ℂ ∂μ := by
  -- Expand in `L²` and move the three factors of each block across, one at a time.
  rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp]
  simp only [LinearMap.sum_apply, map_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContMDiffSection.inner_toLp, ContMDiffSection.inner_toLp]
  simp only [LinearMap.comp_apply]
  rw [hLL', hTT', hRR']

end Blocks

/-! ### The decompositions of the sections and of the fibres -/

section Decomposition

variable {J : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {p : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯}

/-- The principal symbols of order `0` of operators `Jₖ : Γ(Xₖ) → Γ(E)` and `pₖ : Γ(E) → Γ(Xₖ)`
that decompose `Γ(E)` into the `Γ(Xₖ)` decompose the fibre `E_x` into the `Xₖ x`, at every
nonzero covector. -/
theorem _root_.LinearMap.IsPiDecomposition.sectionClassicalPrincipalSymbol
    (h : LinearMap.IsPiDecomposition J p)
    (hJ : ∀ k, J k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp : ∀ k, p k ∈ sectionClassicalPseudodifferentialOperators 0) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    LinearMap.IsPiDecomposition (fun k ↦ TauCeti.sectionClassicalPrincipalSymbol 0 (J k) x ξ)
      (fun k ↦ TauCeti.sectionClassicalPrincipalSymbol 0 (p k) x ξ) := by
  -- The principal symbol of a composition of operators of order `0` is the composition.
  have hcomp {k l : ι} : TauCeti.sectionClassicalPrincipalSymbol 0 (p k) x ξ ∘ₗ
      TauCeti.sectionClassicalPrincipalSymbol 0 (J l) x ξ =
        TauCeti.sectionClassicalPrincipalSymbol 0 (p k ∘ₗ J l) x ξ := by
    simpa using (sectionClassicalPrincipalSymbol_comp (hp k) (hJ l) x ξ).symm
  refine ⟨fun k ↦ by rw [hcomp, h.comp_self k, sectionClassicalPrincipalSymbol_id x hξ],
    fun k l hkl ↦ by rw [hcomp, h.comp_of_ne k l hkl, sectionClassicalPrincipalSymbol_zero], ?_⟩
  have hsum := sectionClassicalPrincipalSymbol_sum (m := 0) Finset.univ
    (P := fun k ↦ J k ∘ₗ p k) (fun k _ ↦ by
      simpa using comp_mem_sectionClassicalPseudodifferentialOperators (hJ k) (hp k)) x ξ
  rw [h.sum_comp, sectionClassicalPrincipalSymbol_id x hξ] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa using (sectionClassicalPrincipalSymbol_comp (hJ k) (hp k) x ξ).symm

end Decomposition

/-! ### The folded operator -/

variable [ContinuousFiberNorm V E] [ContinuousFiberNorm W F] {τ : Equiv.Perm ι}
  {a : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯}
  {a' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯}
  {b : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX (τ k), X (τ k)⟯}
  {b' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX (τ k), X (τ k)⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯}
  {J : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {p : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯}
  {J' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {p' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯}

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [∀ k, FiniteDimensional ℂ (VX k)]
  [∀ k, ContMDiffVectorBundle ∞ (VX k) (X k) 𝓘(ℝ, CoordinateSpace n)]
  [∀ k, FiniteDimensional ℂ (VY k)]
  [∀ k, ContMDiffVectorBundle ∞ (VY k) (Y k) 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] in
/-- Through the decompositions of `Γ(E)` and `Γ(F)`, and their reindexings by `τ`, the folded
differentials `P = ∑ₖ J'ₖ aₖ pₖ` and `Q = ∑ₖ J_{τ k} bₖ p'ₖ` are the componentwise maps of the
`aₖ`, of the `a_{τ k}` and of the `bₖ`. -/
private theorem folded_eq_symm_comp_piMap_comp [DecidableEq ι]
    (hd : LinearMap.IsPiDecomposition J p) (hd' : LinearMap.IsPiDecomposition J' p') :
    (LinearEquiv.ofPiDecomposition hd').symm.toLinearMap ∘ₗ LinearMap.piMap a ∘ₗ
        (LinearEquiv.ofPiDecomposition hd).toLinearMap = ∑ k, J' k ∘ₗ a k ∘ₗ p k ∧
      (LinearEquiv.ofPiDecomposition (hd'.comp_equiv τ)).symm.toLinearMap ∘ₗ
          (LinearMap.piMap fun k ↦ a (τ k)) ∘ₗ
          (LinearEquiv.ofPiDecomposition (hd.comp_equiv τ)).toLinearMap =
        ∑ k, J' k ∘ₗ a k ∘ₗ p k ∧
      (LinearEquiv.ofPiDecomposition (hd.comp_equiv τ)).symm.toLinearMap ∘ₗ LinearMap.piMap b ∘ₗ
          (LinearEquiv.ofPiDecomposition hd').toLinearMap = ∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k := by
  refine ⟨LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition a, ?_,
    LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition b⟩
  rw [LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition]
  exact Equiv.sum_comp τ fun k ↦ J' k ∘ₗ a k ∘ₗ p k

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The folded complex: `P = ∑ₖ J'ₖ aₖ pₖ` and `Q = ∑ₖ J_{τ k} bₖ p'ₖ` are operators of order `m`
with formal adjoints `∑ₖ Jₖ aₖ' p'ₖ` and `∑ₖ J'ₖ bₖ' p_{τ k}`, and they form a two-periodic
complex, `Q ∘ P = 0` and `P ∘ Q = 0`. -/
private theorem folded_complex
    (ha : ∀ k, a k ∈ sectionClassicalPseudodifferentialOperators m)
    (hb : ∀ k, b k ∈ sectionClassicalPseudodifferentialOperators m)
    (haa' : ∀ k u v, ∫ x, ⟪a k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, a' k v x⟫_ℂ ∂μ)
    (hbb' : ∀ k u v, ∫ x, ⟪b k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, b' k v x⟫_ℂ ∂μ)
    (hba : ∀ k, b k ∘ₗ a k = 0) (hab : ∀ k, a (τ k) ∘ₗ b k = 0)
    (hJ : ∀ k, J k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp : ∀ k, p k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp : ∀ k u v, ∫ x, ⟪J k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p k v x⟫_ℂ ∂μ)
    (hd : LinearMap.IsPiDecomposition J p)
    (hJ' : ∀ k, J' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp' : ∀ k, p' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp' : ∀ k u v, ∫ x, ⟪J' k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p' k v x⟫_ℂ ∂μ)
    (hd' : LinearMap.IsPiDecomposition J' p') :
    ∑ k, J' k ∘ₗ a k ∘ₗ p k ∈ sectionClassicalPseudodifferentialOperators m ∧
      ∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k ∈ sectionClassicalPseudodifferentialOperators m ∧
      (∀ u v, ∫ x, ⟪(∑ k, J' k ∘ₗ a k ∘ₗ p k) u x, v x⟫_ℂ ∂μ =
        ∫ x, ⟪u x, (∑ k, J k ∘ₗ a' k ∘ₗ p' k) v x⟫_ℂ ∂μ) ∧
      (∀ u v, ∫ x, ⟪(∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k) u x, v x⟫_ℂ ∂μ =
        ∫ x, ⟪u x, (∑ k, J' k ∘ₗ b' k ∘ₗ p (τ k)) v x⟫_ℂ ∂μ) ∧
      (∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k) ∘ₗ (∑ k, J' k ∘ₗ a k ∘ₗ p k) = 0 ∧
      (∑ k, J' k ∘ₗ a k ∘ₗ p k) ∘ₗ (∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k) = 0 := by
  classical
  -- Through the decompositions, `P` and `Q` are the componentwise maps of the `aₖ` and the `bₖ`.
  obtain ⟨hPe, hPτ, hQe⟩ := folded_eq_symm_comp_piMap_comp (a := a) (b := b) hd hd'
  refine ⟨sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators hJ' ha hp,
    sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators (fun k ↦ hJ (τ k)) hb hp',
    integral_inner_sum_comp_comp hJp' haa' fun k ↦
      ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq (hJp k),
    integral_inner_sum_comp_comp (fun k ↦ hJp (τ k)) hbb' fun k ↦
      ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq (hJp' k), ?_, ?_⟩
  · rw [← hPe, ← hQe]
    ext u : 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff]
    funext k
    simpa using LinearMap.congr_fun (hba k) _
  · rw [← hPτ, ← hQe]
    ext u : 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff]
    funext k
    simpa using LinearMap.congr_fun (hab k) _

/-- **The folded operator is elliptic exactly when the complex is.** On a compact manifold, let
`aₖ : Γ(Xₖ) → Γ(Yₖ)` and `bₖ : Γ(Yₖ) → Γ(X_{τ k})` be classical pseudodifferential operators of
order `m` forming a complex, `bₖ ∘ aₖ = 0` and `a_{τ k} ∘ bₖ = 0`, with formal adjoints `aₖ'`,
`bₖ'` for a measure with a smooth positive density and the Hermitian metrics. Let `E` and `F` be
bundles with smooth Hermitian metrics decomposed into the `Xₖ` and into the `Yₖ` by operators
`Jₖ`, `J'ₖ` of order `0` with formal adjoints `pₖ`, `p'ₖ`. The folded operator
`∑ₖ J'ₖ aₖ pₖ + ∑ₖ J'ₖ bₖ' p_{τ k}` from `Γ(E)` to `Γ(F)` is elliptic of order `m` exactly when, at
every nonzero covector `ξ ∈ T*ₓM`, the symbol sequences
`Yₖ x --σ(bₖ)--> X_{τ k} x --σ(a_{τ k})--> Y_{τ k} x` and
`Xₖ x --σ(aₖ)--> Yₖ x --σ(bₖ)--> X_{τ k} x` are exact for every `k`. -/
theorem isSectionClassicalElliptic_sum_comp_comp_add_sum_comp_comp_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (ha : ∀ k, a k ∈ sectionClassicalPseudodifferentialOperators m)
    (hb : ∀ k, b k ∈ sectionClassicalPseudodifferentialOperators m)
    (haa' : ∀ k u v, ∫ x, ⟪a k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, a' k v x⟫_ℂ ∂μ)
    (hbb' : ∀ k u v, ∫ x, ⟪b k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, b' k v x⟫_ℂ ∂μ)
    (hba : ∀ k, b k ∘ₗ a k = 0) (hab : ∀ k, a (τ k) ∘ₗ b k = 0)
    (hJ : ∀ k, J k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp : ∀ k, p k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp : ∀ k u v, ∫ x, ⟪J k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p k v x⟫_ℂ ∂μ)
    (hd : LinearMap.IsPiDecomposition J p)
    (hJ' : ∀ k, J' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp' : ∀ k, p' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp' : ∀ k u v, ∫ x, ⟪J' k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p' k v x⟫_ℂ ∂μ)
    (hd' : LinearMap.IsPiDecomposition J' p') :
    IsSectionClassicalElliptic m
        (∑ k, J' k ∘ₗ a k ∘ₗ p k + ∑ k, J' k ∘ₗ b' k ∘ₗ p (τ k)) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ k,
        Function.Exact (sectionClassicalPrincipalSymbol m (b k) x ξ)
            (sectionClassicalPrincipalSymbol m (a (τ k)) x ξ) ∧
          Function.Exact (sectionClassicalPrincipalSymbol m (a k) x ξ)
            (sectionClassicalPrincipalSymbol m (b k) x ξ) := by
  classical
  obtain ⟨hP, hQ, hPP', hQQ', hQP, hPQ⟩ := folded_complex ha hb haa' hbb' hba hab hJ hp hJp hd
    hJ' hp' hJp' hd'
  rw [isSectionClassicalElliptic_add_iff_exact hμ hE hF hP hQ hPP' hQQ' hQP hPQ]
  refine forall_congr' fun x ↦ forall_congr' fun ξ ↦ forall_congr' fun hξ ↦ ?_
  -- The principal symbols of the `Jₖ`, `pₖ` and of the `J'ₖ`, `p'ₖ` decompose the fibres.
  have hσd := hd.sectionClassicalPrincipalSymbol hJ hp hξ
  have hσd' := hd'.sectionClassicalPrincipalSymbol hJ' hp' hξ
  rw [sectionClassicalPrincipalSymbol_sum_comp_comp hJ' ha hp,
    sectionClassicalPrincipalSymbol_sum_comp_comp (fun k ↦ hJ (τ k)) hb hp', forall_and]
  -- Through the decompositions of the fibres, the symbols are componentwise.
  have hσP := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hσd) (h' := hσd')
    fun k ↦ sectionClassicalPrincipalSymbol m (a k) x ξ
  have hσPτ := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hσd.comp_equiv τ)
    (h' := hσd'.comp_equiv τ) fun k ↦ sectionClassicalPrincipalSymbol m (a (τ k)) x ξ
  rw [Equiv.sum_comp τ fun k ↦ sectionClassicalPrincipalSymbol 0 (J' k) x ξ ∘ₗ
    sectionClassicalPrincipalSymbol m (a k) x ξ ∘ₗ sectionClassicalPrincipalSymbol 0 (p k) x ξ]
    at hσPτ
  have hσQ := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hσd')
    (h' := hσd.comp_equiv τ) fun k ↦ sectionClassicalPrincipalSymbol m (b k) x ξ
  refine and_congr ?_ ?_
  · rw [← hσQ, ← hσPτ, LinearEquiv.exact_symm_comp_piMap_comp_iff]
  · rw [← hσP, ← hσQ, LinearEquiv.exact_symm_comp_piMap_comp_iff]

variable {ιE κE : Type*} [Fintype ιE] [Fintype κE]
  {e : ιE → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ιE → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {bV : Module.Basis κE ℂ V}
  {ιF κF : Type*} [Fintype ιF] [Fintype κF]
  {e' : ιF → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ιF → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ιF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {bW : Module.Basis κF ℂ W}

namespace IsSectionClassicalElliptic

/-- **The index of the folded operator is the Euler characteristic of the complex.** On a compact
manifold, let `aₖ : Γ(Xₖ) → Γ(Yₖ)` and `bₖ : Γ(Yₖ) → Γ(X_{τ k})` be classical pseudodifferential
operators of order `m > 0` forming a complex, `bₖ ∘ aₖ = 0` and `a_{τ k} ∘ bₖ = 0`, with formal
adjoints `aₖ'`, `bₖ'` for a measure `μ` with a smooth positive density and the Hermitian metrics.
Let `E` and `F` be bundles with smooth Hermitian metrics decomposed into the `Xₖ` and into the
`Yₖ` by operators `Jₖ`, `J'ₖ` of order `0` with formal adjoints `pₖ`, `p'ₖ`. If the folded
operator `D = ∑ₖ J'ₖ aₖ pₖ + ∑ₖ J'ₖ bₖ' p_{τ k}` is elliptic, then for every real `s` the index of
its extension `H^s(M; E) → H^{s - m}(M; F)` is the Euler characteristic

`∑ₖ dim (ker a_{τ k} ⧸ range bₖ) - ∑ₖ dim (ker bₖ ⧸ range aₖ)`

of the complex of smooth sections. -/
theorem index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (ha : ∀ k, a k ∈ sectionClassicalPseudodifferentialOperators m)
    (hb : ∀ k, b k ∈ sectionClassicalPseudodifferentialOperators m)
    (haa' : ∀ k u v, ∫ x, ⟪a k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, a' k v x⟫_ℂ ∂μ)
    (hbb' : ∀ k u v, ∫ x, ⟪b k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, b' k v x⟫_ℂ ∂μ)
    (hba : ∀ k, b k ∘ₗ a k = 0) (hab : ∀ k, a (τ k) ∘ₗ b k = 0)
    (hJ : ∀ k, J k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp : ∀ k, p k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp : ∀ k u v, ∫ x, ⟪J k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p k v x⟫_ℂ ∂μ)
    (hd : LinearMap.IsPiDecomposition J p)
    (hJ' : ∀ k, J' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp' : ∀ k, p' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp' : ∀ k u v, ∫ x, ⟪J' k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p' k v x⟫_ℂ ∂μ)
    (hd' : LinearMap.IsPiDecomposition J' p')
    (hD : IsSectionClassicalElliptic m
      (∑ k, J' k ∘ₗ a k ∘ₗ p k + ∑ k, J' k ∘ₗ b' k ∘ₗ p (τ k))) (hm : 0 < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ bV he' φ t' χ hχ bW
        (∑ k, J' k ∘ₗ a k ∘ₗ p k + ∑ k, J' k ∘ₗ b' k ∘ₗ p (τ k)) s (s - m)).index =
      ∑ k, (Module.finrank ℂ
          (LinearMap.ker (a (τ k)) ⧸ (LinearMap.range (b k)).comap
            (LinearMap.ker (a (τ k))).subtype) : ℤ) -
        ∑ k, (Module.finrank ℂ
          (LinearMap.ker (b k) ⧸ (LinearMap.range (a k)).comap (LinearMap.ker (b k)).subtype) :
            ℤ) := by
  classical
  obtain ⟨hP, hQ, hPP', hQQ', hQP, hPQ⟩ := folded_complex ha hb haa' hbb' hba hab hJ hp hJp hd
    hJ' hp' hJp' hd'
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Both cohomology groups of the folded complex are finite dimensional.
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hF hE
    hQ hQQ'
  obtain ⟨hΔE, hΔF⟩ :=
    (isSectionClassicalElliptic_add_iff_comp_add_comp hμ hE hF hP hQ hPP' hQQ' hQP hPQ).1 hD
  have hfinE := hΔE.finiteDimensional_ker_quotient_range hμ hE hQ hQ' hP hP' hQQ' hPP' hPQ hm
  have hfinF := hΔF.finiteDimensional_ker_quotient_range hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm
  rw [hD.index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient hμ hE hF
    hP hQ hPP' hQQ' hQP hPQ hm hψ hρψ hφ hχφ s]
  -- Through the decompositions, the folded differentials are componentwise, so the cohomology
  -- of the folded complex is the sum of that of the original complex.
  obtain ⟨hPe, hPτ, hQe⟩ := folded_eq_symm_comp_piMap_comp (a := a) (b := b) hd hd'
  rw [← hPτ, ← hQe] at hfinE
  rw [← hPe, ← hQe] at hfinF
  have hE₀ := LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range
    (LinearEquiv.ofPiDecomposition hd') (LinearEquiv.ofPiDecomposition (hd.comp_equiv τ))
    (LinearEquiv.ofPiDecomposition (hd'.comp_equiv τ)) b fun k ↦ a (τ k)
  have hF₀ := LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range
    (LinearEquiv.ofPiDecomposition hd) (LinearEquiv.ofPiDecomposition hd')
    (LinearEquiv.ofPiDecomposition (hd.comp_equiv τ)) a b
  rw [hPτ, hQe] at hE₀
  rw [hPe, hQe] at hF₀
  rw [hE₀, hF₀]
  push_cast
  rfl

end IsSectionClassicalElliptic

end TauCeti
