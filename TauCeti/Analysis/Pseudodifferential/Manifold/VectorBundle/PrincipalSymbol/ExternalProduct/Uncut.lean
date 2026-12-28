/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Basic
import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.LinearMap

/-!
# The uncut external product of bundle-valued symbols and its homotopy to the cut-off one

Let `M₁` and `M₂` be manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, charted on `ℝⁿ¹⁺ⁿ²` by products of
charts (`TauCeti.prodEuclideanChartedSpace`), let `E₀`, `E₁` be complex vector bundles over `M₁`
and `F₀`, `F₁` complex vector bundles over `M₂`. For families of linear maps `a : E₀ → E₁`,
`a' : E₁ → E₀` on the cotangent bundle of `M₁` and `b : F₀ → F₁`, `b' : F₁ → F₀` on that of `M₂`,
the **uncut external product** (`TauCeti.sectionUncutExternalProductCotangentSymbol`) is the block

`A = [[a ⊗ 1, -(1 ⊗ b')], [1 ⊗ b, a' ⊗ 1]] : E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁ → E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`

whose entries are the lifts `TauCeti.sectionLiftFstCotangentSymbol` and
`TauCeti.sectionLiftSndCotangentSymbol`, with no cutoff. For the principal symbols `a = σ_P`,
`b = σ_Q` of two elliptic operators and their fibrewise adjoints `a' = σ_P†`, `b' = σ_Q†`, this is
Atiyah and Singer's representative of the external product of the two symbols, and the principal
symbol of the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q`. It need not be smooth along the covectors
with `ξ = 0` or `η = 0`, which is why the cut-off external product `A_χ`
(`TauCeti.sectionExternalProductCotangentSymbol`) is quantized instead. The two are joined by the
straight homotopy `τ ↦ (1 - τ) A + τ A_χ` (`TauCeti.sectionExternalProductCotangentHomotopy`),
which moves each cutoff coefficient of `A_χ` from `1` to its value; it is the bundle form of the
Euclidean coefficient homotopy `TauCeti.HomogeneousSymbol.externalProductHomotopy`. This file shows
that it is a homotopy of the kind the index theorems for continuous homotopies of symbols accept
(`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`,
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos`), so that
an operator whose principal symbol is positive relative to `A` can be compared with a quantization
of `A_χ`.

Throughout, `q₁` and `q₂` are the real functions on the cotangent bundles of `M₁` and `M₂` whose
ratios `q₁ / (q₁ + q₂)` and `q₂ / (q₁ + q₂)` the cutoffs of `A_χ` read; the results about `A`
alone do not involve them.

* **Homogeneity.** If `a`, `a'`, `b`, `b'` are smooth homogeneous symbols of degree `m`, then `A`
  is positively homogeneous of degree `m`
  (`TauCeti.sectionUncutExternalProductCotangentSymbol_smul`). If moreover `q₁` and `q₂` are
  smooth positively homogeneous of a common degree `k`, then so is every point of the homotopy
  (`TauCeti.sectionExternalProductCotangentHomotopy_smul`), as `A_χ` is
  (`TauCeti.sectionExternalProductCotangentSymbol_smul`).
* **Continuity.** If moreover `m > 0`, the readings of `A` in all trivializations, in every chart of
  the maximal atlas of `M₁ × M₂`, are continuous on the chart target times all frequencies
  (`TauCeti.continuousOn_chartCotangentSymbol_sectionUncutExternalProductCotangentSymbol`): its
  entries are lifts of symbols of positive degree, whose readings are continuous
  (`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol`), and so are those of
  a block of such entries (`TauCeti.continuousOn_chartCotangentSymbol_prod_coprod`). The readings
  of the homotopy are jointly continuous in the parameter, the position and the nonzero frequency
  when in addition `q₁` and `q₂` are smooth positively homogeneous of a common degree `k > 0` and
  positive at nonzero covectors
  (`TauCeti.continuousOn_chartCotangentSymbol_sectionExternalProductCotangentHomotopy`).
* **Invertibility.** For Hermitian bundles and `a' = a†`, `b' = b†` with `a` and `b` bijective at
  nonzero covectors, and `q₁`, `q₂` vanishing at the zero covector and positive at nonzero
  covectors, every point of the homotopy is bijective at nonzero covectors
  (`TauCeti.bijective_sectionExternalProductCotangentHomotopy_adjoint`). Here `A` is the block of
  tensor products `[[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]`
  (`TauCeti.sectionUncutExternalProductCotangentSymbol_adjoint`). At such a covector one of the two
  ratios in the cutoffs of `A_χ` is at least `1/2`, say the first; then the first cutoff is `1`
  and `ξ ≠ 0`, and the point of the homotopy is the external product block of the invertible
  `a(x, ξ)` and of `C b(y, η)` with `C = (1 - τ) + τ χ(q₂ / (q₁ + q₂))`, which is bijective
  (`TauCeti.bijective_of_eq_prod_coprod_rTensor_lTensor_adjoint`).
* **Invariance.** If the entries are invariant under products of diffeomorphisms, so is `A`, since
  each of its entries is (`TauCeti.map_sectionLiftFstCotangentSymbol_map_prodCongrProdEuclidean`).
  Unlike for `A_χ`, no invariance of `q₁`, `q₂` is needed. This is
  `TauCeti.prodMap_sectionUncutExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean`, and
  between Hermitian bundles
  `TauCeti.prodMap_sectionUncutExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`.

## Main definitions

* `TauCeti.sectionUncutExternalProductCotangentSymbol a a' b b'`: the uncut external product
  block `A`.
* `TauCeti.sectionExternalProductCotangentHomotopy χ q₁ q₂ a a' b b'`: the straight homotopy
  `τ ↦ (1 - τ) A + τ A_χ`.

## Main results

* `TauCeti.continuousOn_chartCotangentSymbol_sectionUncutExternalProductCotangentSymbol`: the
  readings of `A` are continuous.
* `TauCeti.prodMap_sectionUncutExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean` and
  `TauCeti.prodMap_sectionUncutExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`:
  `A` is invariant under products of diffeomorphisms when its entries are.
* `TauCeti.sectionExternalProductCotangentHomotopy_smul`,
  `TauCeti.continuousOn_chartCotangentSymbol_sectionExternalProductCotangentHomotopy`,
  `TauCeti.bijective_sectionExternalProductCotangentHomotopy_adjoint`: the homotopy is
  homogeneous, continuous and, between Hermitian bundles, bijective at nonzero covectors.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols) and §9, pp. 526–530 (the external product of
  elliptic operators).
-/

public section

noncomputable section

open Bundle Function Module Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

section Module

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)] [FiberBundle V₀ E₀] [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, AddCommGroup (F₀ y)]
  [∀ y, Module ℂ (F₀ y)] [∀ y, TopologicalSpace (F₀ y)] [FiberBundle W₀ F₀] [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, AddCommGroup (F₁ y)]
  [∀ y, Module ℂ (F₁ y)] [∀ y, TopologicalSpace (F₁ y)] [FiberBundle W₁ F₁] [VectorBundle ℂ W₁ F₁]

/-- The **uncut external product** of `a : E₀ → E₁`, `a' : E₁ → E₀` on the cotangent bundle of
`M₁` and `b : F₀ → F₁`, `b' : F₁ → F₀` on that of `M₂`: at a covector `ζ` of `M₁ × M₂` with
components `ξ` and `η`, the block

`[[a(x, ξ) ⊗ 1, -(1 ⊗ b'(y, η))], [1 ⊗ b(y, η), a'(x, ξ) ⊗ 1]]`

from `(E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁)_(x, y)` to `(E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁)_(x, y)`. It is the cut-off external
product `TauCeti.sectionExternalProductCotangentSymbol` with both cutoffs replaced by `1`. -/
def sectionUncutExternalProductCotangentSymbol
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p :=
  ((sectionLiftFstCotangentSymbol F₀ a p ζ).coprod
      (-sectionLiftSndCotangentSymbol E₁ b' p ζ)).prod
    ((sectionLiftSndCotangentSymbol E₀ b p ζ).coprod (sectionLiftFstCotangentSymbol F₁ a' p ζ))

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- The uncut external product sends `(w₁, w₂)` to `((a ⊗ 1) w₁ - (1 ⊗ b') w₂,
(1 ⊗ b) w₁ + (a' ⊗ 1) w₂)`. -/
@[simp]
theorem sectionUncutExternalProductCotangentSymbol_apply
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    sectionUncutExternalProductCotangentSymbol a a' b b' p ζ w =
      (sectionLiftFstCotangentSymbol F₀ a p ζ w.1 - sectionLiftSndCotangentSymbol E₁ b' p ζ w.2,
        sectionLiftSndCotangentSymbol E₀ b p ζ w.1 +
          sectionLiftFstCotangentSymbol F₁ a' p ζ w.2) := by
  simp [sectionUncutExternalProductCotangentSymbol, sub_eq_add_neg]

/-- The **straight homotopy from the uncut to the cut-off external product**: at the parameter
`τ`, the point `(1 - τ) A + τ A_χ` of the line through the uncut external product
`A = TauCeti.sectionUncutExternalProductCotangentSymbol a a' b b'` and the cut-off external product
`A_χ = TauCeti.sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b'`. Its entries are those of
`A_χ` with each cutoff `c` replaced by `(1 - τ) + τ c`. -/
def sectionExternalProductCotangentHomotopy (χ : ConicCutoff)
    (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
    (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (τ : ℝ) (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p :=
  (1 - τ : ℂ) • sectionUncutExternalProductCotangentSymbol a a' b b' p ζ +
    (τ : ℂ) • sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ

section Homotopy

variable (χ : ConicCutoff)
  (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)
  (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
  (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
  (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
  (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- The homotopy at `τ` is `(1 - τ) A + τ A_χ`. -/
theorem sectionExternalProductCotangentHomotopy_def (τ : ℝ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionExternalProductCotangentHomotopy χ q₁ q₂ a a' b b' τ p ζ =
      (1 - τ : ℂ) • sectionUncutExternalProductCotangentSymbol a a' b b' p ζ +
        (τ : ℂ) • sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ :=
  (rfl)

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- At the parameter `0` the homotopy is the uncut external product. -/
@[simp]
theorem sectionExternalProductCotangentHomotopy_zero :
    sectionExternalProductCotangentHomotopy χ q₁ q₂ a a' b b' 0 =
      sectionUncutExternalProductCotangentSymbol a a' b b' := by
  ext p ζ : 2
  simp [sectionExternalProductCotangentHomotopy_def]

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- At the parameter `1` the homotopy is the cut-off external product. -/
@[simp]
theorem sectionExternalProductCotangentHomotopy_one :
    sectionExternalProductCotangentHomotopy χ q₁ q₂ a a' b b' 1 =
      sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' := by
  ext p ζ : 2
  simp [sectionExternalProductCotangentHomotopy_def]

end Homotopy

/-! ### Invariance under products of diffeomorphisms -/

section Invariance

variable (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)
  (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- **Invariance of the uncut external product.** Let `h₁`, `h₂` and the fibre maps `A_X`, `B_X`,
`C_Y`, `D_Y` be as in
`TauCeti.prodMap_sectionExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean`. If the four
entries are invariant,

`A₁ ∘ a(h₁⁻¹ x, ξ ∘ dh₁) ∘ B₀ = a(x, ξ)`, `A₀ ∘ a'(h₁⁻¹ x, ξ ∘ dh₁) ∘ B₁ = a'(x, ξ)`,
`C₁ ∘ b(h₂⁻¹ y, η ∘ dh₂) ∘ D₀ = b(y, η)`, `C₀ ∘ b'(h₂⁻¹ y, η ∘ dh₂) ∘ D₁ = b'(y, η)`,

then `A(a, a', b, b')` is invariant under `h = (h₁, h₂)`:
`(A₁ ⊗ C₀ ⊕ A₀ ⊗ C₁) ∘ A(h⁻¹ p, ζ ∘ dh) ∘ (B₀ ⊗ D₀ ⊕ B₁ ⊗ D₁) = A(p, ζ)`. Unlike the cut-off
external product, this needs no invariance of functions `q₁`, `q₂`. -/
theorem prodMap_sectionUncutExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean
    (A₀ : ∀ x, E₀ (h₁.symm x) →ₗ[ℂ] E₀ x) (B₀ : ∀ x, E₀ x →ₗ[ℂ] E₀ (h₁.symm x))
    (A₁ : ∀ x, E₁ (h₁.symm x) →ₗ[ℂ] E₁ x) (B₁ : ∀ x, E₁ x →ₗ[ℂ] E₁ (h₁.symm x))
    (C₀ : ∀ y, F₀ (h₂.symm y) →ₗ[ℂ] F₀ y) (D₀ : ∀ y, F₀ y →ₗ[ℂ] F₀ (h₂.symm y))
    (C₁ : ∀ y, F₁ (h₂.symm y) →ₗ[ℂ] F₁ y) (D₁ : ∀ y, F₁ y →ₗ[ℂ] F₁ (h₂.symm y))
    (hAB₀ : ∀ x u, A₀ x (B₀ x u) = u) (hAB₁ : ∀ x u, A₁ x (B₁ x u) = u)
    (hCD₀ : ∀ y w, C₀ y (D₀ y w) = w) (hCD₁ : ∀ y w, C₁ y (D₁ y w) = w)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A₁ x (a (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B₀ x u)) = a x ξ u)
    (ha' : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A₀ x (a' (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B₁ x u)) = a' x ξ u)
    (hb : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C₁ y (b (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D₀ y w)) = b y η w)
    (hb' : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C₀ y (b' (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D₁ y w)) = b' y η w)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    LinearMap.prodMap
        (TensorProduct.map (A₁ p.1) (C₀ p.2) :
          ExternalTensor ℂ E₁ F₀ ((h₁.prodCongrProdEuclidean h₂).symm p) →ₗ[ℂ]
            ExternalTensor ℂ E₁ F₀ p)
        (TensorProduct.map (A₀ p.1) (C₁ p.2) :
          ExternalTensor ℂ E₀ F₁ ((h₁.prodCongrProdEuclidean h₂).symm p) →ₗ[ℂ]
            ExternalTensor ℂ E₀ F₁ p)
        (sectionUncutExternalProductCotangentSymbol a a' b b'
          ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (LinearMap.prodMap
            (TensorProduct.map (B₀ p.1) (D₀ p.2) : ExternalTensor ℂ E₀ F₀ p →ₗ[ℂ]
              ExternalTensor ℂ E₀ F₀ ((h₁.prodCongrProdEuclidean h₂).symm p))
            (TensorProduct.map (B₁ p.1) (D₁ p.2) : ExternalTensor ℂ E₁ F₁ p →ₗ[ℂ]
              ExternalTensor ℂ E₁ F₁ ((h₁.prodCongrProdEuclidean h₂).symm p)) w)) =
      sectionUncutExternalProductCotangentSymbol a a' b b' p ζ w := by
  obtain ⟨w₀, w₁⟩ := w
  simp only [sectionUncutExternalProductCotangentSymbol_apply, LinearMap.prodMap_apply, map_sub,
    map_add]
  -- Each entry is invariant on its own. As for the cut-off external product, the fibres of
  -- `E ⊠ F` at `h⁻¹ p` are those of `E` and `F` at `h₁⁻¹ p.1` and `h₂⁻¹ p.2` only up to unfolding,
  -- so the entries are combined by `exact` rather than rewritten.
  exact congrArg₂ Prod.mk
    (congrArg₂ (· - ·)
      (map_sectionLiftFstCotangentSymbol_map_prodCongrProdEuclidean h₁ h₂ A₁ B₀ C₀ D₀ hCD₀ a ha p
        ζ w₀)
      (map_sectionLiftSndCotangentSymbol_map_prodCongrProdEuclidean h₁ h₂ A₁ B₁ C₀ D₁ hAB₁ b' hb'
        p ζ w₁))
    (congrArg₂ (· + ·)
      (map_sectionLiftSndCotangentSymbol_map_prodCongrProdEuclidean h₁ h₂ A₀ B₀ C₁ D₀ hAB₀ b hb p
        ζ w₀)
      (map_sectionLiftFstCotangentSymbol_map_prodCongrProdEuclidean h₁ h₂ A₀ B₁ C₁ D₁ hCD₁ a' ha'
        p ζ w₁))

end Invariance

section Homogeneous

variable [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [T2Space M₂]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] {m : ℝ}
  {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
  {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
  {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
  {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}

/-- **The uncut external product is homogeneous.** If `a`, `a'`, `b` and `b'` are smooth
homogeneous symbols of degree `m`, then `A(c ζ) = c ^ m A(ζ)` for `c > 0`. -/
theorem sectionUncutExternalProductCotangentSymbol_smul
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (ha' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionUncutExternalProductCotangentSymbol a a' b b' p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionUncutExternalProductCotangentSymbol a a' b b' p ζ := by
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearMap.smul_apply, sectionUncutExternalProductCotangentSymbol_apply,
    sectionUncutExternalProductCotangentSymbol_apply, sectionLiftFstCotangentSymbol_smul ha p ζ hc,
    sectionLiftFstCotangentSymbol_smul ha' p ζ hc, sectionLiftSndCotangentSymbol_smul hb p ζ hc,
    sectionLiftSndCotangentSymbol_smul hb' p ζ hc]
  simp only [LinearMap.smul_apply, ← smul_sub, ← smul_add]
  -- Scalars act on the fibres of a direct sum componentwise.
  rfl

/-- **The homotopy from the uncut to the cut-off external product is homogeneous.** Let `q₁`, `q₂`
be smooth positively homogeneous functions of a common degree `k` on the cotangent bundles of `M₁`
and `M₂`. If `a`, `a'`, `b` and `b'` are smooth homogeneous symbols of degree `m`, then for every
real `τ` the point `(1 - τ) A + τ A_χ` of the homotopy from the uncut external product `A` to the
cut-off external product `A_χ` is positively homogeneous of degree `m`. -/
theorem sectionExternalProductCotangentHomotopy_smul (χ : ConicCutoff)
    {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ}
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (ha' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m) (τ : ℝ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionExternalProductCotangentHomotopy χ q₁ q₂ a a' b b' τ p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionExternalProductCotangentHomotopy χ q₁ q₂ a a' b b' τ p ζ := by
  rw [sectionExternalProductCotangentHomotopy_def, sectionExternalProductCotangentHomotopy_def,
    sectionUncutExternalProductCotangentSymbol_smul ha ha' hb hb' p ζ hc,
    sectionExternalProductCotangentSymbol_smul χ q₁ q₂ hq₁ hq₂ ha ha' hb hb' p ζ hc, smul_add,
    smul_comm _ ((c ^ m : ℝ) : ℂ), smul_comm (τ : ℂ) ((c ^ m : ℝ) : ℂ)]

end Homogeneous

section Continuous

variable [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [T2Space M₂]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
  [∀ x, Module ℝ (E₀ x)] [VectorBundle ℝ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  [∀ x, Module ℝ (E₁ x)] [VectorBundle ℝ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  [∀ y, Module ℝ (F₀ y)] [VectorBundle ℝ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  [∀ y, Module ℝ (F₁ y)] [VectorBundle ℝ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)] {m : ℝ}
  {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
  {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
  {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
  {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}

/-- **The uncut external product is continuous.** If `a`, `a'`, `b` and `b'` are smooth
homogeneous symbols of a positive degree `m`, the readings `θ(p) ψ(p) ℓ(T'(A(p, ζ) (T⁻¹ v)))` of
the uncut external product `A`, in trivializations `T` of `E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁` and `T'` of
`E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁` through smooth cutoffs `ψ`, `θ` supported in their base sets, are continuous
in every chart of the maximal atlas of `M₁ × M₂`, on the chart target times all frequencies. -/
theorem continuousOn_chartCotangentSymbol_sectionUncutExternalProductCotangentSymbol (hm : 0 < m)
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (ha' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m)
    (T : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁))) [MemTrivializationAtlas T]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hψ : tsupport ψ ⊆ T.baseSet)
    (v : ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (T' : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁))) [MemTrivializationAtlas T']
    (θ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hθ : tsupport θ ⊆ T'.baseSet)
    (ℓ : ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (fun p ζ ↦ ((θ p * ψ p : ℝ) : ℂ) *
        ℓ (T'.continuousLinearMapAt ℂ p
          (sectionUncutExternalProductCotangentSymbol a a' b b' p ζ (T.symm p v)))) e)
      (e.target ×ˢ univ) :=
  -- The entries are lifts from one factor, whose readings are continuous; the upper right entry
  -- is the negative of one.
  continuousOn_chartCotangentSymbol_prod_coprod
    (fun t _ ψ hψ v t' _ θ hθ ℓ ↦
      continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol hm ha t ψ hψ v t' θ hθ ℓ he)
    (fun t _ ψ hψ v t' _ θ hθ ℓ ↦
      (continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol hm hb' t ψ hψ v t' θ hθ ℓ
        he).neg.congr fun z _ ↦ by simp [chartCotangentSymbol_apply])
    (fun t _ ψ hψ v t' _ θ hθ ℓ ↦
      continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol hm hb t ψ hψ v t' θ hθ ℓ he)
    (fun t _ ψ hψ v t' _ θ hθ ℓ ↦
      continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol hm ha' t ψ hψ v t' θ hθ ℓ
        he)
    T ψ hψ v T' θ hθ ℓ

variable [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p)]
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

/-- **The homotopy from the uncut to the cut-off external product is continuous.** Let `q₁`, `q₂`
be smooth positively homogeneous functions of a common degree `k > 0` on the cotangent bundles of
`M₁` and `M₂`, positive at nonzero covectors, and let `a`, `a'`, `b`, `b'` be smooth homogeneous
symbols of a positive degree `m`. The readings of the points `(1 - τ) A + τ A_χ` of the homotopy
from the uncut external product `A` to the cut-off external product `A_χ`, in trivializations
through smooth cutoffs supported in their base sets, are jointly continuous in the parameter `τ`,
the position and the nonzero frequency, in every chart of the maximal atlas of `M₁ × M₂`. -/
theorem continuousOn_chartCotangentSymbol_sectionExternalProductCotangentHomotopy
    (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) (hm : 0 < m)
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (ha' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m)
    (T : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁))) [MemTrivializationAtlas T]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hψ : tsupport ψ ⊆ T.baseSet)
    (v : ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (T' : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁))) [MemTrivializationAtlas T']
    (θ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hθ : tsupport θ ⊆ T'.baseSet)
    (ℓ : ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (fun q : ℝ × CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
        chartCotangentSymbol (fun p ζ ↦ ((θ p * ψ p : ℝ) : ℂ) * ℓ (T'.continuousLinearMapAt ℂ p
          (sectionExternalProductCotangentHomotopy χ q₁ q₂ a a' b b' q.1 p ζ (T.symm p v)))) e q.2)
      (univ ×ˢ (e.target ×ˢ {η | η ≠ 0})) := by
  have hA := continuousOn_chartCotangentSymbol_sectionUncutExternalProductCotangentSymbol hm ha ha'
    hb hb' T ψ hψ v T' θ hθ ℓ he
  have hAχ := ((mem_homogeneousCotangentSymbols_iff.1 (mem_sectionHomogeneousCotangentSymbols_iff.1
    (sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁
      hq₂ hq₁pos hq₂pos ha ha' hb hb') T ψ hψ v T' θ hθ ℓ)).2.2 e he).continuousOn
  -- The reading of a point of the homotopy is the same combination of the readings of the ends.
  have hτ : Continuous fun q : ℝ × CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (q.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
  set S := univ ×ˢ (e.target ×ˢ {η : CoordinateSpace (n₁ + n₂) | η ≠ 0})
  refine ((((continuous_const (y := (1 : ℂ))).sub hτ).continuousOn.mul
    (hA.comp continuousOn_snd fun q (hq : q ∈ S) ↦ ⟨hq.2.1, mem_univ _⟩)).add
    (hτ.continuousOn.mul (hAχ.comp continuousOn_snd fun q (hq : q ∈ S) ↦ hq.2))).congr
    fun q _ ↦ ?_
  simp only [chartCotangentSymbol_apply, sectionExternalProductCotangentHomotopy_def, Pi.add_apply,
    Pi.mul_apply, Pi.sub_apply, comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, smul_eq_mul]
  ring

end Continuous

end Module

section Hermitian

/-! ### The homotopy between Hermitian bundles -/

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

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)
  (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
  (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)

/-- The uncut external product `A(a, a†, b, b†)` is the block
`[[a(x, ξ) ⊗ 1, -(1 ⊗ b(y, η)†)], [1 ⊗ b(y, η), a(x, ξ)† ⊗ 1]]` of tensor products of linear maps
between the fibres `E p.1 ⊗[ℂ] F p.2`. -/
theorem sectionUncutExternalProductCotangentSymbol_adjoint {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} [FiniteDimensional ℂ (E₀ p.1)]
    [FiniteDimensional ℂ (E₁ p.1)] [FiniteDimensional ℂ (F₀ p.2)] [FiniteDimensional ℂ (F₁ p.2)] :
    sectionUncutExternalProductCotangentSymbol a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ =
      (((a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint (b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        (((b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint (a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  simp only [sectionUncutExternalProductCotangentSymbol, sectionLiftFstCotangentSymbol_def,
    sectionLiftSndCotangentSymbol_def, sectionSymbolAdjoint_eq]
  -- The sides differ only in whether the fibres are written `ExternalTensor ℂ E F p` or
  -- `E p.1 ⊗[ℂ] F p.2`, which `rfl` unfolds.
  rfl

/-- On the cone `0 ≤ q₂(y, η) ≤ q₁(x, ξ)` with `q₁(x, ξ) > 0`, the point `(1 - τ) A + τ A_χ` of
the homotopy from the uncut to the cut-off external product of `a`, `a†`, `b`, `b†` is the block of
`a(x, ξ)` and `C b(y, η)`, with `C = (1 - τ) + τ χ(q₂ / (q₁ + q₂))`. -/
private theorem sectionExternalProductCotangentHomotopy_adjoint_of_le
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    [FiniteDimensional ℂ (E₀ p.1)] [FiniteDimensional ℂ (E₁ p.1)] [FiniteDimensional ℂ (F₀ p.2)]
    [FiniteDimensional ℂ (F₁ p.2)] (τ : ℝ)
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    sectionExternalProductCotangentHomotopy χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) τ p ζ =
      (((a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint ((((1 - τ) + τ * χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℝ) : ℂ) •
              b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        ((((((1 - τ) + τ * χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℝ) : ℂ) •
              b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint (a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  -- The three blocks share the diagonal entries, and their off-diagonal entries are multiples of
  -- `1 ⊗ b` and `1 ⊗ b†`; the block is real-linear in its two entries.
  set c : ℝ := χ (q₂ p.2 (prodCotangentSnd p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ)))
  set x := a p.1 (prodCotangentFst p ζ)
  set y := b p.2 (prodCotangentSnd p ζ)
  have hx : ((1 - τ : ℝ) : ℂ) • x + (τ : ℂ) • x = x := by push_cast; module
  have hy : ((1 - τ : ℝ) : ℂ) • y + (τ : ℂ) • ((c : ℂ) • y) = (((1 - τ) + τ * c : ℝ) : ℂ) • y := by
    push_cast; module
  have key := LinearMap.smul_add_smul_prod_coprod_rTensor_lTensor (1 - τ) τ x x y ((c : ℂ) • y)
  -- The real coefficients of the general lemma are cast to `ℂ` through `RCLike.ofReal`.
  rw [RCLike.ofReal_eq_complex_ofReal, hx, hy, Complex.ofReal_sub, Complex.ofReal_one] at key
  rw [sectionExternalProductCotangentHomotopy_def,
    sectionUncutExternalProductCotangentSymbol_adjoint,
    sectionExternalProductCotangentSymbol_adjoint_of_le χ q₁ q₂ a b hpos hnonneg hle]
  exact key

/-- On the cone `0 ≤ q₁(x, ξ) ≤ q₂(y, η)` with `q₂(y, η) > 0`, the point `(1 - τ) A + τ A_χ` of
the homotopy from the uncut to the cut-off external product of `a`, `a†`, `b`, `b†` is the block of
`C a(x, ξ)` and `b(y, η)`, with `C = (1 - τ) + τ χ(q₁ / (q₁ + q₂))`. -/
private theorem sectionExternalProductCotangentHomotopy_adjoint_of_ge
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    [FiniteDimensional ℂ (E₀ p.1)] [FiniteDimensional ℂ (E₁ p.1)] [FiniteDimensional ℂ (F₀ p.2)]
    [FiniteDimensional ℂ (F₁ p.2)] (τ : ℝ)
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    sectionExternalProductCotangentHomotopy χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) τ p ζ =
      ((((((1 - τ) + τ * χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℝ) : ℂ) •
              a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint (b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        (((b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint ((((1 - τ) + τ * χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℝ) : ℂ) •
              a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  -- The three blocks share the off-diagonal entries, and their diagonal entries are multiples of
  -- `a ⊗ 1` and `a† ⊗ 1`; the block is real-linear in its two entries.
  set c : ℝ := χ (q₁ p.1 (prodCotangentFst p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ)))
  set x := a p.1 (prodCotangentFst p ζ)
  set y := b p.2 (prodCotangentSnd p ζ)
  have hx : ((1 - τ : ℝ) : ℂ) • x + (τ : ℂ) • ((c : ℂ) • x) = (((1 - τ) + τ * c : ℝ) : ℂ) • x := by
    push_cast; module
  have hy : ((1 - τ : ℝ) : ℂ) • y + (τ : ℂ) • y = y := by push_cast; module
  have key := LinearMap.smul_add_smul_prod_coprod_rTensor_lTensor (1 - τ) τ x ((c : ℂ) • x) y y
  -- The real coefficients of the general lemma are cast to `ℂ` through `RCLike.ofReal`.
  rw [RCLike.ofReal_eq_complex_ofReal, hx, hy, Complex.ofReal_sub, Complex.ofReal_one] at key
  rw [sectionExternalProductCotangentHomotopy_def,
    sectionUncutExternalProductCotangentSymbol_adjoint,
    sectionExternalProductCotangentSymbol_adjoint_of_ge χ q₁ q₂ a b hpos hnonneg hle]
  exact key

/-- **Invariance of the uncut external product between Hermitian bundles.** Let `h₁`, `h₂` and
the fibre maps `A_X`, `B_X`, `C_Y`, `D_Y` be as in
`TauCeti.prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`, with
`A_X x = (B_X x)†` and `C_Y y = (D_Y y)†`, as for an action by fibrewise unitary maps. If `a` and
`b` are invariant, `A₁ ∘ a(h₁⁻¹ x, ξ ∘ dh₁) ∘ B₀ = a(x, ξ)` and
`C₁ ∘ b(h₂⁻¹ y, η ∘ dh₂) ∘ D₀ = b(y, η)`, then so are `a†` and `b†`
(`TauCeti.apply_sectionSymbolAdjoint_apply`), and `A(a, a†, b, b†)` is invariant under
`h = (h₁, h₂)`:
`(A₁ ⊗ C₀ ⊕ A₀ ⊗ C₁) ∘ A(h⁻¹ p, ζ ∘ dh) ∘ (B₀ ⊗ D₀ ⊕ B₁ ⊗ D₁) = A(p, ζ)`. -/
theorem prodMap_sectionUncutExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean
    (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)
    (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)
    (A₀ : ∀ x, E₀ (h₁.symm x) →ₗ[ℂ] E₀ x) (B₀ : ∀ x, E₀ x →ₗ[ℂ] E₀ (h₁.symm x))
    (A₁ : ∀ x, E₁ (h₁.symm x) →ₗ[ℂ] E₁ x) (B₁ : ∀ x, E₁ x →ₗ[ℂ] E₁ (h₁.symm x))
    (C₀ : ∀ y, F₀ (h₂.symm y) →ₗ[ℂ] F₀ y) (D₀ : ∀ y, F₀ y →ₗ[ℂ] F₀ (h₂.symm y))
    (C₁ : ∀ y, F₁ (h₂.symm y) →ₗ[ℂ] F₁ y) (D₁ : ∀ y, F₁ y →ₗ[ℂ] F₁ (h₂.symm y))
    (hAB₀ : ∀ x u, A₀ x (B₀ x u) = u) (hAB₁ : ∀ x u, A₁ x (B₁ x u) = u)
    (hCD₀ : ∀ y w, C₀ y (D₀ y w) = w) (hCD₁ : ∀ y w, C₁ y (D₁ y w) = w)
    (hA₀ : ∀ x u v, inner ℂ (A₀ x u) v = inner ℂ u (B₀ x v))
    (hA₁ : ∀ x u v, inner ℂ (A₁ x u) v = inner ℂ u (B₁ x v))
    (hC₀ : ∀ y u v, inner ℂ (C₀ y u) v = inner ℂ u (D₀ y v))
    (hC₁ : ∀ y u v, inner ℂ (C₁ y u) v = inner ℂ u (D₁ y v))
    (ha : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A₁ x (a (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B₀ x u)) = a x ξ u)
    (hb : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C₁ y (b (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D₀ y w)) = b y η w)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    LinearMap.prodMap
        (TensorProduct.map (A₁ p.1) (C₀ p.2) :
          ExternalTensor ℂ E₁ F₀ ((h₁.prodCongrProdEuclidean h₂).symm p) →ₗ[ℂ]
            ExternalTensor ℂ E₁ F₀ p)
        (TensorProduct.map (A₀ p.1) (C₁ p.2) :
          ExternalTensor ℂ E₀ F₁ ((h₁.prodCongrProdEuclidean h₂).symm p) →ₗ[ℂ]
            ExternalTensor ℂ E₀ F₁ p)
        (sectionUncutExternalProductCotangentSymbol a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (LinearMap.prodMap
            (TensorProduct.map (B₀ p.1) (D₀ p.2) : ExternalTensor ℂ E₀ F₀ p →ₗ[ℂ]
              ExternalTensor ℂ E₀ F₀ ((h₁.prodCongrProdEuclidean h₂).symm p))
            (TensorProduct.map (B₁ p.1) (D₁ p.2) : ExternalTensor ℂ E₁ F₁ p →ₗ[ℂ]
              ExternalTensor ℂ E₁ F₁ ((h₁.prodCongrProdEuclidean h₂).symm p)) w)) =
      sectionUncutExternalProductCotangentSymbol a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ w :=
  -- The adjoints are transported as for the cut-off external product.
  prodMap_sectionUncutExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean h₁ h₂ A₀ B₀ A₁
    B₁ C₀ D₀ C₁ D₁ hAB₀ hAB₁ hCD₀ hCD₁ ha
    (fun x _ u ↦ apply_sectionSymbolAdjoint_apply _ _ _ _ (hA₀ x)
      (fun w z ↦ by rw [← inner_conj_symm, ← hA₁, inner_conj_symm]) (ha x _) u)
    hb
    (fun y _ w ↦ apply_sectionSymbolAdjoint_apply _ _ _ _ (hC₀ y)
      (fun w z ↦ by rw [← inner_conj_symm, ← hC₁, inner_conj_symm]) (hb y _) w)
    p ζ w

/-- **The homotopy from the uncut to the cut-off external product consists of elliptic symbols.**
Let `E₀`, `E₁`, `F₀`, `F₁` be Hermitian, let `q₁` and `q₂` vanish at the zero covector and be
positive at nonzero covectors, and let `a(x, ξ)` and `b(y, η)` be bijective at nonzero covectors.
Then for every real `τ`, in particular every `τ ∈ [0, 1]`, the point `(1 - τ) A + τ A_χ` of the
line through the uncut external product `A` of `a`, `a†`, `b`, `b†` and the cut-off external
product `A_χ` is bijective at every nonzero covector of `M₁ × M₂`: on the cone where the first
cutoff is `1`, it is the external product block of the invertible `a(x, ξ)` and of a multiple of
`b(y, η)`, whatever the multiple. -/
theorem bijective_sectionExternalProductCotangentHomotopy_adjoint
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ)
    (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) (ha : ∀ x ξ, ξ ≠ 0 → Bijective (a x ξ))
    (hb : ∀ y η, η ≠ 0 → Bijective (b y η)) (τ : ℝ) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Bijective (sectionExternalProductCotangentHomotopy χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
      (sectionSymbolAdjoint W₀ W₁ b) τ p ζ) := by
  have := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
  have := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
  have := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
  have := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
  exact bijective_of_eq_prod_coprod_rTensor_lTensor_adjoint q₁ q₂ a b hq₁0 hq₂0 hq₁pos hq₂pos ha
    hb hζ (fun hpos hnonneg hle ↦
      ⟨_, sectionExternalProductCotangentHomotopy_adjoint_of_le χ q₁ q₂ a b τ hpos hnonneg hle⟩)
    fun hpos hnonneg hle ↦
      ⟨_, sectionExternalProductCotangentHomotopy_adjoint_of_ge χ q₁ q₂ a b τ hpos hnonneg hle⟩

end Hermitian

end TauCeti
