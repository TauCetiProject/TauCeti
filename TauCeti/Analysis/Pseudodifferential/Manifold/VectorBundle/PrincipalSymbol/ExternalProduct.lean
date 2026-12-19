/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.DirectSum
import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.LinearMap

/-!
# The cut-off external product of two symbols between Hermitian bundles

Let `M₁` and `M₂` be manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, charted on `ℝⁿ¹⁺ⁿ²` by products of
charts (`TauCeti.prodEuclideanChartedSpace`). Let `E₀`, `E₁` be Hermitian bundles over `M₁` and
`F₀`, `F₁` Hermitian bundles over `M₂`, all of finite rank, and let `a(x, ξ) : E₀ₓ → E₁ₓ` and
`b(y, η) : F₀ᵧ → F₁ᵧ` be smooth homogeneous symbols of a common degree `m`, such as the principal
symbols of elliptic operators `P : Γ(E₀) → Γ(E₁)` and `Q : Γ(F₀) → Γ(F₁)`. Their external product
is the block symbol

`A = [[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]] : E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁ → E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`

on the cotangent bundle of `M₁ × M₂`, where a covector `ζ` at `(x, y)` has the components `ξ` and
`η`. Its entries need not be smooth along the nonzero covectors with `ξ = 0` or `η = 0`. For
smooth positively homogeneous `q₁` on `T*M₁` and `q₂` on `T*M₂` of a common degree `k > 0`,
positive at nonzero covectors (such as the squared lengths of covectors for Riemannian metrics),
and a conic cutoff `χ` (`TauCeti.ConicCutoff`), the **cut-off external product**

`A_χ = [[c₁ a ⊗ 1, -c₂ (1 ⊗ b†)], [c₂ (1 ⊗ b), c₁ a† ⊗ 1]]`,
`c₁ = χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η)))`, `c₂ = χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η)))`

(`TauCeti.sectionConicCutoffExternalProductSymbol`) is assembled from the cut-off lifts
`TauCeti.sectionConicCutoffFstCotangentSymbol` and `TauCeti.sectionConicCutoffSndCotangentSymbol`
of `a`, `b` and of their fibrewise adjoints (`TauCeti.sectionSymbolAdjoint`). This file proves:

* `A_χ` is a smooth homogeneous symbol of degree `m` between the direct sums of the external tensor
  products
  (`TauCeti.sectionConicCutoffExternalProductSymbol_mem_sectionHomogeneousCotangentSymbols`). Its
  four entries are smooth homogeneous symbols, since the cut-off lifts and the fibrewise adjoints
  of such symbols are, and a block symbol is smooth homogeneous when its entries are
  (`TauCeti.prod_coprod_mem_sectionHomogeneousCotangentSymbols`).
* If `a` and `b` are invertible at nonzero covectors, so is `A_χ`
  (`TauCeti.bijective_sectionConicCutoffExternalProductSymbol`). At a nonzero covector one of the
  two ratios is at least `1/2`, say the first, so `c₁ = 1` and `ξ ≠ 0`. Then `A_χ` is the external
  product block of the invertible `a(x, ξ)` and of `c₂ b(y, η)`, and in finite dimensions such a
  block is invertible (`LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left`).
* On a compact product, `A_χ` is therefore the principal symbol of an elliptic classical operator
  of order `m` between the direct sums
  (`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionConicCutoffExternalProductSymbol`),
  by the quantization of principal symbols between bundles
  (`exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq`).

On Euclidean spaces the same symbol is `TauCeti.HomogeneousSymbol.externalProduct`. It is the
symbol of the classical elliptic operator on `M₁ × M₂` with which the external product of `P` and
`Q` is compared in the proof of the product formula for the index.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9, pp. 526–530 (the external
  product of elliptic operators).
-/

public section

noncomputable section

open Bundle Function
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [FiberBundle V₀ E₀] [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [FiberBundle W₀ F₀] [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [FiberBundle W₁ F₁] [VectorBundle ℂ W₁ F₁]

attribute [local instance] prodEuclideanChartedSpace

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)
  (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
  (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)

variable (V₀ V₁ W₀ W₁) in
/-- The **cut-off external product** `A_χ` of a `Hom(E₀, E₁)`-valued symbol `a` on `M₁` and a
`Hom(F₀, F₁)`-valued symbol `b` on `M₂`: at a covector `ζ` of `M₁ × M₂` with components `ξ` and
`η`, the block

`[[c₁ a(x, ξ) ⊗ 1, -c₂ (1 ⊗ b(y, η)†)], [c₂ (1 ⊗ b(y, η)), c₁ a(x, ξ)† ⊗ 1]]`

from `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`, with the conic cutoffs
`c₁ = χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η)))` and `c₂ = χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η)))`. Its
entries are the cut-off lifts `TauCeti.sectionConicCutoffFstCotangentSymbol` and
`TauCeti.sectionConicCutoffSndCotangentSymbol` of `a`, `b` and of their fibrewise adjoints. -/
def sectionConicCutoffExternalProductSymbol (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p :=
  ((sectionConicCutoffFstCotangentSymbol F₀ χ q₁ q₂ a p ζ).coprod
      (-sectionConicCutoffSndCotangentSymbol E₁ χ q₁ q₂ (sectionSymbolAdjoint W₀ W₁ b) p ζ)).prod
    ((sectionConicCutoffSndCotangentSymbol E₀ χ q₁ q₂ b p ζ).coprod
      (sectionConicCutoffFstCotangentSymbol F₁ χ q₁ q₂ (sectionSymbolAdjoint V₀ V₁ a) p ζ))

/-- The cut-off external product sends `(u, v)` to
`(c₁ (a ⊗ 1) u - c₂ (1 ⊗ b†) v, c₂ (1 ⊗ b) u + c₁ (a† ⊗ 1) v)`. -/
@[simp]
theorem sectionConicCutoffExternalProductSymbol_apply (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    sectionConicCutoffExternalProductSymbol V₀ V₁ W₀ W₁ χ q₁ q₂ a b p ζ w =
      (sectionConicCutoffFstCotangentSymbol F₀ χ q₁ q₂ a p ζ w.1 -
          sectionConicCutoffSndCotangentSymbol E₁ χ q₁ q₂ (sectionSymbolAdjoint W₀ W₁ b) p ζ w.2,
        sectionConicCutoffSndCotangentSymbol E₀ χ q₁ q₂ b p ζ w.1 +
          sectionConicCutoffFstCotangentSymbol F₁ χ q₁ q₂ (sectionSymbolAdjoint V₀ V₁ a) p ζ
            w.2) := by
  simp [sectionConicCutoffExternalProductSymbol, sub_eq_add_neg]

/-- On the cone `q₂(y, η) ≤ q₁(x, ξ)` with `q₁(x, ξ) > 0` and `q₂(y, η) ≥ 0`, the first cutoff
is `1`, and the cut-off external product is the block of `a(x, ξ)` and `c₂ b(y, η)`. -/
private theorem sectionConicCutoffExternalProductSymbol_eq_of_le {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    haveI := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
    haveI := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
    haveI := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
    haveI := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
    let c : ℂ := χ (q₂ p.2 (prodCotangentSnd p ζ) /
      (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ)))
    sectionConicCutoffExternalProductSymbol V₀ V₁ W₀ W₁ χ q₁ q₂ a b p ζ =
      (((a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint (c • b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        (((c • b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint (a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  intro c
  have := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
  have := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
  have := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
  have := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
  rw [sectionConicCutoffExternalProductSymbol, sectionConicCutoffFstCotangentSymbol_of_le χ q₁ q₂ a
    hpos hnonneg hle, sectionConicCutoffFstCotangentSymbol_of_le χ q₁ q₂ _ hpos hnonneg hle,
    sectionConicCutoffSndCotangentSymbol_def, sectionConicCutoffSndCotangentSymbol_def,
    sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq, map_smulₛₗ, Complex.conj_ofReal,
    LinearMap.lTensor_smul, LinearMap.lTensor_smul]
  -- Both sides agree once the abbreviation `c` is unfolded.
  rfl

/-- On the cone `q₁(x, ξ) ≤ q₂(y, η)` with `q₂(y, η) > 0` and `q₁(x, ξ) ≥ 0`, the second cutoff
is `1`, and the cut-off external product is the block of `c₁ a(x, ξ)` and `b(y, η)`. -/
private theorem sectionConicCutoffExternalProductSymbol_eq_of_ge {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    haveI := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
    haveI := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
    haveI := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
    haveI := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
    let c : ℂ := χ (q₁ p.1 (prodCotangentFst p ζ) /
      (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ)))
    sectionConicCutoffExternalProductSymbol V₀ V₁ W₀ W₁ χ q₁ q₂ a b p ζ =
      (((c • a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint (b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        (((b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint (c • a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  intro c
  have := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
  have := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
  have := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
  have := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
  rw [sectionConicCutoffExternalProductSymbol, sectionConicCutoffSndCotangentSymbol_of_le χ q₁ q₂ b
    hpos hnonneg hle, sectionConicCutoffSndCotangentSymbol_of_le χ q₁ q₂ _ hpos hnonneg hle,
    sectionConicCutoffFstCotangentSymbol_def, sectionConicCutoffFstCotangentSymbol_def,
    sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq, map_smulₛₗ, Complex.conj_ofReal,
    LinearMap.rTensor_smul, LinearMap.rTensor_smul]
  -- Both sides agree once the abbreviation `c` is unfolded.
  rfl

/-- **The cut-off external product of elliptic symbols is elliptic.** Let `q₁` and `q₂` vanish at
the zero covector and be positive at nonzero covectors. If `a(x, ξ)` and `b(y, η)` are bijective
at nonzero covectors, then so is the cut-off external product `A_χ` at every nonzero covector of
`M₁ × M₂`: one of the two cutoffs is `1` there, and an external product block with an invertible
factor is invertible. -/
theorem bijective_sectionConicCutoffExternalProductSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ)
    (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) (ha : ∀ x ξ, ξ ≠ 0 → Bijective (a x ξ))
    (hb : ∀ y η, η ≠ 0 → Bijective (b y η)) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Bijective (sectionConicCutoffExternalProductSymbol V₀ V₁ W₀ W₁ χ q₁ q₂ a b p ζ) := by
  have := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
  have := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
  have := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
  have := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
  have hq₁nonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ) := by
    rcases eq_or_ne (prodCotangentFst p ζ) 0 with h | h
    · rw [h, hq₁0]
    · exact (hq₁pos _ _ h).le
  have hq₂nonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ) := by
    rcases eq_or_ne (prodCotangentSnd p ζ) 0 with h | h
    · rw [h, hq₂0]
    · exact (hq₂pos _ _ h).le
  -- One of the components of `ζ` is nonzero, and the larger of `q₁` and `q₂` is positive.
  have hne : prodCotangentFst p ζ ≠ 0 ∨ prodCotangentSnd p ζ ≠ 0 := by
    by_contra! h
    exact hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 h)
  rcases le_total (q₂ p.2 (prodCotangentSnd p ζ)) (q₁ p.1 (prodCotangentFst p ζ)) with hle | hle
  · have hξ : prodCotangentFst p ζ ≠ 0 := fun h ↦ by
      have hη := hq₂pos _ _ (hne.resolve_left (not_not.2 h))
      rw [h, hq₁0] at hle
      linarith
    rw [sectionConicCutoffExternalProductSymbol_eq_of_le χ q₁ q₂ a b (hq₁pos _ _ hξ) hq₂nonneg hle]
    exact LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left (ha _ _ hξ) _
  · have hη : prodCotangentSnd p ζ ≠ 0 := fun h ↦ by
      have hξ := hq₁pos _ _ (hne.resolve_right (not_not.2 h))
      rw [h, hq₂0] at hle
      linarith
    rw [sectionConicCutoffExternalProductSymbol_eq_of_ge χ q₁ q₂ a b (hq₂pos _ _ hη) hq₁nonneg hle]
    exact LinearMap.bijective_prod_coprod_rTensor_lTensor_of_right _ (hb _ _ hη)

section Smooth

variable [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [T2Space M₂]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
  [VectorBundle ℝ V₀ E₀] [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  [VectorBundle ℝ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  [VectorBundle ℝ W₀ F₀] [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  [VectorBundle ℝ W₁ F₁] [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]

/-- **The cut-off external product is a smooth homogeneous symbol.** Let `q₁` and `q₂` be smooth
positively homogeneous functions of a common degree `k > 0` on the cotangent bundles of `M₁` and
`M₂`, positive at nonzero covectors, and let the Hermitian structures of `E₀`, `E₁`, `F₀`, `F₁`
be smooth. If `a` and `b` are smooth homogeneous symbols of a common degree `m`, then the cut-off
external product `A_χ` is a smooth homogeneous symbol of degree `m` from `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to
`E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` on `M₁ × M₂`. -/
theorem sectionConicCutoffExternalProductSymbol_mem_sectionHomogeneousCotangentSymbols
    {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁) :
    sectionConicCutoffExternalProductSymbol V₀ V₁ W₀ W₁ χ q₁ q₂ a b ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂)
        (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  exact prod_coprod_mem_sectionHomogeneousCotangentSymbols
    (sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁
      hq₂ hq₁pos hq₂pos ha)
    (neg_mem (sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂
      hk hq₁ hq₂ hq₁pos hq₂pos
      (sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols hb hF₀ hF₁)))
    (sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁
      hq₂ hq₁pos hq₂pos hb)
    (sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁
      hq₂ hq₁pos hq₂pos (sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols ha hE₀ hE₁))

/-- **Quantizing the cut-off external product.** Let `M₁` and `M₂` be compact, and let the data be
as in `TauCeti.sectionConicCutoffExternalProductSymbol_mem_sectionHomogeneousCotangentSymbols`. If
moreover `a(x, ξ)` and `b(y, η)` are bijective at nonzero covectors, as the principal symbols of
elliptic operators are, then there is an elliptic classical pseudodifferential operator of order `m`
from `Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁)` to `Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` on `M₁ × M₂` whose principal symbol is the
cut-off external product `A_χ`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_sectionConicCutoffExternalProductSymbol
    [CompactSpace M₁] [CompactSpace M₂] {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (ha' : ∀ x ξ, ξ ≠ 0 → Bijective (a x ξ)) (hb' : ∀ y η, η ≠ 0 → Bijective (b y η))
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁) :
    letI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
    ∃ P ∈ sectionClassicalPseudodifferentialOperators
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁) m,
      sectionClassicalPrincipalSymbol m P =
          sectionConicCutoffExternalProductSymbol V₀ V₁ W₀ W₁ χ q₁ q₂ a b ∧
        IsSectionClassicalElliptic m P := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨P, hP, hPs⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
      (sectionConicCutoffExternalProductSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ a b
        hk hq₁ hq₂ hq₁pos hq₂pos ha hb hE₀ hE₁ hF₀ hF₁) isCompact_univ
      fun p hp ↦ absurd (Set.mem_univ p) hp
  refine ⟨P, hP, hPs, isSectionClassicalElliptic_iff.2 fun p ↦
    isSectionClassicalEllipticAt_iff.2 fun ζ hζ ↦ ?_⟩
  rw [hPs]
  exact bijective_sectionConicCutoffExternalProductSymbol χ q₁ q₂ a b
    (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x))
    (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y))
    hq₁pos hq₂pos ha' hb' hζ

end Smooth

end TauCeti
