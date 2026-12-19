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
import TauCeti.LinearAlgebra.Isomorphisms

/-!
# The cut-off external product of bundle-valued symbols

Let `M₁` and `M₂` be manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, charted on `ℝⁿ¹⁺ⁿ²` by products of
charts (`TauCeti.prodEuclideanChartedSpace`), let `E₀`, `E₁` be complex vector bundles over `M₁`
and `F₀`, `F₁` complex vector bundles over `M₂`, all with finite-dimensional model fibres. A
covector `ζ` of `M₁ × M₂` at `(x, y)` has the components `ξ` on `T_xM₁` and `η` on `T_yM₂`
(`TauCeti.prodCotangentFst`, `TauCeti.prodCotangentSnd`).

For families of linear maps `a(x, ξ) : E₀ → E₁` and `a'(x, ξ) : E₁ → E₀` on the cotangent bundle
of `M₁` and `b(y, η) : F₀ → F₁` and `b'(y, η) : F₁ → F₀` on that of `M₂`, for instance the
principal symbols `σ_P`, `σ_P*` of an operator `P : Γ(E₀) → Γ(E₁)` and its adjoint and `σ_Q`,
`σ_Q*` of `Q : Γ(F₀) → Γ(F₁)`, the **cut-off external product**
(`TauCeti.sectionExternalProductCotangentSymbol`) is the block

`A_χ = [[a ⊗ 1, -(1 ⊗ b')], [1 ⊗ b, a' ⊗ 1]] : E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁ → E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`

over `M₁ × M₂`, in which the entries lifted from `M₁` carry the conic cutoff
`χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η)))` and those lifted from `M₂` the cutoff
`χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η)))`: its entries are the cut-off lifts
`TauCeti.sectionConicCutoffFstCotangentSymbol` and `TauCeti.sectionConicCutoffSndCotangentSymbol`.
Here `q₁` and `q₂` are smooth positively homogeneous functions of a common degree `k > 0`, positive
at nonzero covectors, such as the squared lengths `|ξ|²` and `|η|²` of covectors for Riemannian
metrics. For those, and for `a' = a†` and `b' = b†` (fibrewise adjoints for Hermitian metrics),
`A_χ` is the bundle form of the Euclidean cut-off external product
`TauCeti.HomogeneousSymbol.externalProduct`, and the uncut block is Atiyah and Singer's
representative of the external product of the symbols of `P` and `Q`.

* **Symbols.** If `a`, `a'`, `b` and `b'` are smooth homogeneous symbols of degree `m`, then so is
  `A_χ`, between the direct sums of external tensor products over `M₁ × M₂`
  (`TauCeti.sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`).
* **Normalized factors.** Suppose `a' a = a a' = q₁` and `b' b = b b' = q₂` at nonzero covectors,
  as for the normalizations `σ† σ = σ σ† = |ξ| ^ 2` of elliptic symbols of order `1`
  (`TauCeti.adjoint_smul_sectionSymbolPolarFactor_comp_smul_sectionSymbolPolarFactor`). The block
  `A_χ(a', a, -b, -b')`, which for `a' = a†` and `b' = b†` is the fibrewise adjoint of `A_χ` for
  the tensor product Hermitian metrics, as in `ContinuousLinearMap.adjoint_externalProductBlock`,
  is an inverse of `A_χ` up to the scalar
  `χ(q₁ / d)² q₁ + χ(q₂ / d)² q₂`, `d = q₁ + q₂`
  (`TauCeti.sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol`).
  The cross terms cancel because `a ⊗ 1` and `1 ⊗ b` commute. At a nonzero covector one of the
  two cutoffs is `1`, so the scalar is at least `d / 2 > 0` (`TauCeti.ConicCutoff.add_le_two_mul`)
  and `A_χ` is bijective (`TauCeti.bijective_sectionExternalProductCotangentSymbol`).
* **Hermitian bundles.** For Hermitian `E₀`, `E₁`, `F₀`, `F₁` and the fibrewise adjoints
  `a' = a†`, `b' = b†` (`TauCeti.sectionSymbolAdjoint`), no normalization is needed. `A_χ` is a
  smooth homogeneous symbol as soon as `a` and `b` are and the Hermitian metrics are smooth
  (`TauCeti.sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols`).
  If `a` and `b` are bijective at nonzero covectors, so is `A_χ`
  (`TauCeti.bijective_sectionExternalProductCotangentSymbol_adjoint`): at a nonzero covector one
  of the two ratios is at least `1/2`, say the first, so `c₁ = 1` and `ξ ≠ 0`, and `A_χ` is the
  external product block of the invertible `a(x, ξ)` and of `c₂ b(y, η)`
  (`TauCeti.sectionExternalProductCotangentSymbol_adjoint_of_le`, and
  `TauCeti.sectionExternalProductCotangentSymbol_adjoint_of_ge` on the other cone), which in
  finite dimensions is invertible
  (`LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left`).
* **Changing the cutoff.** `A_χ` is affine in `χ`: for the convex combination
  `χ_s = (1 - s) χ₀ + s χ₁` of two conic cutoffs (`TauCeti.ConicCutoff.lineMap`),
  `A_{χ_s} = (1 - s) A_{χ₀} + s A_{χ₁}`
  (`TauCeti.sectionExternalProductCotangentSymbol_conicCutoffLineMap`). So for normalized factors
  the segment from `A_{χ₀}` to `A_{χ₁}` consists of bijective symbols at nonzero covectors
  (`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`), and the index of a
  quantization of `A_χ` does not depend on `χ`.
* **Invariance.** Let diffeomorphisms `h₁` of `M₁` and `h₂` of `M₂` act on the fibres of the four
  bundles through linear maps with right inverses. If `q₁`, `q₂` and the four entries are
  invariant, then so is `A_χ` under `h = (h₁, h₂)`, acting on the even and odd direct sums through
  the direct sums of the tensor products of the fibre maps
  (`TauCeti.map_sectionExternalProductCotangentSymbol_map_prodCongrProdEuclidean`). For Hermitian
  bundles and linear isometric fibre maps, invariance of `a` and `b` suffices, since their adjoints
  are then invariant too
  (`TauCeti.map_sectionExternalProductCotangentSymbol_adjoint_map_prodCongrProdEuclidean`). For a
  product action of `G × H` this is the invariance under which Haar averaging turns a
  quantization of `A_χ` into an equivariant operator with principal symbol `A_χ`
  (`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`).
* **Quantization.** On a compact product, `A_χ` is then the principal symbol of an elliptic
  classical pseudodifferential operator of order `m` between the direct sums of external tensor
  products
  (`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol`, and
  for Hermitian bundles and bijective factors,
  `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_adjoint`
  ).

Smooth sections over `M₁ × M₂` need the external tensor products as real smooth vector bundles.
These structures are instance arguments here; for Hermitian bundles they come from restricting
scalars (`ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace`).

## Main definitions

* `TauCeti.sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b'`: the cut-off external product
  block `A_χ`.

## Main results

* `TauCeti.sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`: `A_χ` is
  a smooth homogeneous symbol.
* `TauCeti.sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol`: for
  normalized factors, `A_χ(a', a, -b, -b') A_χ(a, a', b, b')` is a scalar.
* `TauCeti.bijective_sectionExternalProductCotangentSymbol`: for normalized factors, `A_χ` is
  bijective at nonzero covectors.
* `TauCeti.sectionExternalProductCotangentSymbol_conicCutoffLineMap`: `A_χ` is affine in `χ`.
* `TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`: for normalized factors,
  the segment between the cut-off external products for two conic cutoffs is bijective at
  nonzero covectors.
* `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol`: on a
  compact product, `A_χ` is the principal symbol of an elliptic operator.
* `TauCeti.map_sectionExternalProductCotangentSymbol_map_prodCongrProdEuclidean`: `A_χ` is
  invariant under products of diffeomorphisms when its data are.
* `TauCeti.bijective_sectionExternalProductCotangentSymbol_adjoint`: for Hermitian
  bundles, `A_χ(a, a†, b, b†)` is bijective at nonzero covectors when `a` and `b` are.
* `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_adjoint`:
  on a compact product, `A_χ(a, a†, b, b†)` for elliptic `a`, `b` is the principal symbol of an
  elliptic operator.
* `TauCeti.map_sectionExternalProductCotangentSymbol_adjoint_map_prodCongrProdEuclidean`: for
  isometric fibre maps, `A_χ(a, a†, b, b†)` is invariant when `a`, `b`, `q₁` and `q₂` are.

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

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

/-- A normalized pair `g ∘ f = q • 1` at nonzero covectors, cut off by `χ(q / d)`: since `q`
vanishes at the zero covector, where `χ(0) = 0`, the cut-off identity
`χ(q / d) g(f u) = χ(q / d) q u` holds at every covector. -/
private theorem conicCutoff_smul_apply_apply {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (CoordinateSpace n) N] {X Y : N → Type*} [∀ x, AddCommGroup (X x)]
    [∀ x, Module ℂ (X x)] [∀ x, AddCommGroup (Y x)] [∀ x, Module ℂ (Y x)]
    {q : (x : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ} (hq0 : ∀ x, q x 0 = 0)
    {f : (x : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → X x →ₗ[ℂ] Y x}
    {g : (x : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → Y x →ₗ[ℂ] X x}
    (h : ∀ x ξ, ξ ≠ 0 → g x ξ ∘ₗ f x ξ = (q x ξ : ℂ) • LinearMap.id) (x : N)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (d : ℝ) (u : X x) :
    (χ (q x ξ / d) : ℂ) • g x ξ (f x ξ u) = ((χ (q x ξ / d) : ℂ) * q x ξ) • u := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hq0, χ.apply_zero]
  · rw [← LinearMap.comp_apply, h x ξ hξ, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]

/-- A function on the fibres of a family that vanishes at `0` and is positive elsewhere, such as
`q₁` or `q₂` on covectors, is nonnegative. -/
private theorem nonneg_of_apply_zero_of_pos {X : Type*} {V : X → Type*} [∀ x, Zero (V x)]
    {q : (x : X) → V x → ℝ} (hq0 : ∀ x, q x 0 = 0) (hqpos : ∀ x ξ, ξ ≠ 0 → 0 < q x ξ) (x : X)
    (ξ : V x) : 0 ≤ q x ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact (hq0 x).ge
  · exact (hqpos x ξ hξ).le

/-- The **cut-off external product** of `a : E₀ → E₁`, `a' : E₁ → E₀` on the cotangent bundle of
`M₁` and `b : F₀ → F₁`, `b' : F₁ → F₀` on that of `M₂`: at a covector `ζ` of `M₁ × M₂` with
components `ξ` and `η`, the block

`[[c₁ a(x, ξ) ⊗ 1, -c₂ 1 ⊗ b'(y, η)], [c₂ 1 ⊗ b(y, η), c₁ a'(x, ξ) ⊗ 1]]`

from `(E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁)_(x, y)` to `(E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁)_(x, y)`, with the conic cutoffs
`c₁ = χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η)))` and `c₂ = χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η)))`. -/
def sectionExternalProductCotangentSymbol
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p :=
  ((sectionConicCutoffFstCotangentSymbol F₀ χ q₁ q₂ a p ζ).coprod
      (-sectionConicCutoffSndCotangentSymbol E₁ χ q₁ q₂ b' p ζ)).prod
    ((sectionConicCutoffSndCotangentSymbol E₀ χ q₁ q₂ b p ζ).coprod
      (sectionConicCutoffFstCotangentSymbol F₁ χ q₁ q₂ a' p ζ))

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- The cut-off external product sends `(w₁, w₂)` to `(c₁ (a ⊗ 1) w₁ - c₂ (1 ⊗ b') w₂,
c₂ (1 ⊗ b) w₁ + c₁ (a' ⊗ 1) w₂)`, in terms of the cut-off lifts of the four entries. -/
@[simp]
theorem sectionExternalProductCotangentSymbol_apply
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ w =
      (sectionConicCutoffFstCotangentSymbol F₀ χ q₁ q₂ a p ζ w.1 -
          sectionConicCutoffSndCotangentSymbol E₁ χ q₁ q₂ b' p ζ w.2,
        sectionConicCutoffSndCotangentSymbol E₀ χ q₁ q₂ b p ζ w.1 +
          sectionConicCutoffFstCotangentSymbol F₁ χ q₁ q₂ a' p ζ w.2) := by
  simp [sectionExternalProductCotangentSymbol, sub_eq_add_neg]

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- **The cut-off external product of normalized factors is invertible up to a scalar.** Suppose
`q₁` and `q₂` vanish at the zero covector and that `a' a = a a' = q₁` and `b' b = b b' = q₂` at
nonzero covectors. Then at every covector `ζ` of `M₁ × M₂`, with components `ξ` and `η`,

`A_χ(a', a, -b, -b') A_χ(a, a', b, b') = χ(q₁ / d)² q₁ + χ(q₂ / d)² q₂`, `d = q₁ + q₂`,

where `q₁ = q₁(x, ξ)` and `q₂ = q₂(y, η)`. Replacing `(a, a', b, b')` by `(a', a, -b, -b')` gives
the same identity in the other order. -/
theorem sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a' a (-b) (-b') p ζ ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ =
      ((χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) ^ 2 *
          q₁ p.1 (prodCotangentFst p ζ) +
        χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) ^ 2 *
          q₂ p.2 (prodCotangentSnd p ζ) : ℝ) : ℂ) • LinearMap.id := by
  set ξ := prodCotangentFst p ζ with hξ
  set η := prodCotangentSnd p ζ with hη
  set d := q₁ p.1 ξ + q₂ p.2 η with hd
  -- The cut-off normalizations `χ(q₁ / d) a' a = χ(q₁ / d) q₁` and their three siblings.
  have hA := conicCutoff_smul_apply_apply χ hq₁0 ha p.1 ξ d
  have hA' := conicCutoff_smul_apply_apply χ hq₁0 ha' p.1 ξ d
  have hB := conicCutoff_smul_apply_apply χ hq₂0 hb p.2 η d
  have hB' := conicCutoff_smul_apply_apply χ hq₂0 hb' p.2 η d
  -- Compare both sides on pure tensors in each of the four blocks.
  refine LinearMap.prod_ext ?_ ?_ <;>
    refine ExternalTensor.linearMap_ext fun u w ↦ Prod.ext ?_ ?_ <;>
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      sectionExternalProductCotangentSymbol_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Prod.smul_mk, map_zero, sub_zero, zero_sub, add_zero, zero_add, map_neg,
      map_smul, sectionConicCutoffFstCotangentSymbol_tmul,
      sectionConicCutoffSndCotangentSymbol_tmul, Pi.neg_apply, LinearMap.neg_apply,
      ExternalTensor.tmul_neg, smul_neg, neg_neg, smul_smul, sub_neg_eq_add, smul_zero,
      ← hξ, ← hη, ← hd, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  · -- The diagonal block on `E₀ ⊠ F₀` is `χ(q₁ / d)² a' a ⊗ 1 + χ(q₂ / d)² 1 ⊗ b' b`.
    have h₁ := congrArg (· ⊗ₜ[ℂ] w : E₀ p.1 → ExternalTensor ℂ E₀ F₀ p) (hA u)
    have h₂ := congrArg (u ⊗ₜ[ℂ] · : F₀ p.2 → ExternalTensor ℂ E₀ F₀ p) (hB w)
    simp only [← ExternalTensor.smul_tmul', ExternalTensor.tmul_smul] at h₁ h₂
    linear_combination (norm := module) (χ (q₁ p.1 ξ / d) : ℂ) • h₁ + (χ (q₂ p.2 η / d) : ℂ) • h₂
  · -- The off-diagonal blocks vanish, since `a ⊗ 1` and `1 ⊗ b` commute.
    module
  · module
  · -- The diagonal block on `E₁ ⊠ F₁` is `χ(q₂ / d)² 1 ⊗ b b' + χ(q₁ / d)² a a' ⊗ 1`.
    have h₁ := congrArg (· ⊗ₜ[ℂ] w : E₁ p.1 → ExternalTensor ℂ E₁ F₁ p) (hA' u)
    have h₂ := congrArg (u ⊗ₜ[ℂ] · : F₁ p.2 → ExternalTensor ℂ E₁ F₁ p) (hB' w)
    simp only [← ExternalTensor.smul_tmul', ExternalTensor.tmul_smul] at h₁ h₂
    linear_combination (norm := module) (χ (q₁ p.1 ξ / d) : ℂ) • h₁ + (χ (q₂ p.2 η / d) : ℂ) • h₂

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- **The cut-off external product of normalized factors is elliptic.** Suppose `q₁` and `q₂`
vanish at the zero covector and are positive at nonzero covectors, and that `a' a = a a' = q₁` and
`b' b = b b' = q₂` at nonzero covectors. Then `A_χ(a, a', b, b')` is bijective at every nonzero
covector of `M₁ × M₂`. -/
theorem bijective_sectionExternalProductCotangentSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id)
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Function.Bijective (sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ) := by
  -- The block `N = A_χ(a', a, -b, -b')` is an inverse of `A_χ(a, a', b, b')` up to the scalar `s`,
  -- on both sides.
  have hNM := sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol χ q₁
    q₂ hq₁0 hq₂0 ha ha' hb hb' p ζ
  have hMN := sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol χ q₁
    q₂ hq₁0 hq₂0 (a := a') (a' := a) (b := -b) (b' := -b') ha' ha
    (fun y η hη ↦ by simpa using hb y η hη) (fun y η hη ↦ by simpa using hb' y η hη) p ζ
  rw [neg_neg, neg_neg] at hMN
  -- `s > 0`: the cutoff of the larger of `q₁`, `q₂` is `1`, and `q₁ + q₂ > 0` since `ζ ≠ 0`.
  have hnn₁ := nonneg_of_apply_zero_of_pos hq₁0 hq₁pos p.1 (prodCotangentFst p ζ)
  have hnn₂ := nonneg_of_apply_zero_of_pos hq₂0 hq₂pos p.2 (prodCotangentSnd p ζ)
  have hsum : 0 < q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ) := by
    by_contra! h
    refine hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 ⟨?_, ?_⟩)
    · by_contra hξ
      linarith [hq₁pos _ _ hξ]
    · by_contra hη
      linarith [hq₂pos _ _ hη]
  have hs := χ.add_le_two_mul hnn₁ hnn₂
  exact LinearMap.bijective_of_comp_eq_smul
    (Complex.ofReal_ne_zero.2 (ne_of_gt (by linarith))).isUnit hNM hMN

/-! ### Changing the cutoff -/

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- **The cut-off external product is affine in the cutoff.** For the convex combination
`χ_s = (1 - s) χ₀ + s χ₁` of two conic cutoffs (`TauCeti.ConicCutoff.lineMap`),
`A_{χ_s} = (1 - s) A_{χ₀} + s A_{χ₁}`, since each entry of `A_χ` is a cutoff value times a map
that does not depend on `χ`. -/
theorem sectionExternalProductCotangentSymbol_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff)
    (s : unitInterval)
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionExternalProductCotangentSymbol (χ₀.lineMap χ₁ s) q₁ q₂ a a' b b' p ζ =
      (1 - ((s : ℝ) : ℂ)) • sectionExternalProductCotangentSymbol χ₀ q₁ q₂ a a' b b' p ζ +
        ((s : ℝ) : ℂ) • sectionExternalProductCotangentSymbol χ₁ q₁ q₂ a a' b b' p ζ := by
  refine LinearMap.ext fun w ↦ Prod.ext ?_ ?_ <;>
    simp only [sectionExternalProductCotangentSymbol_apply, LinearMap.add_apply,
      LinearMap.smul_apply, sectionConicCutoffFstCotangentSymbol_conicCutoffLineMap,
      sectionConicCutoffSndCotangentSymbol_conicCutoffLineMap, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] <;>
    module

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- **The segment between two cut-off external products is elliptic.** Suppose `q₁` and `q₂`
vanish at the zero covector and are positive at nonzero covectors, and that `a' a = a a' = q₁` and
`b' b = b b' = q₂` at nonzero covectors. Then for every `τ ∈ [0, 1]` and two conic cutoffs `χ₀`,
`χ₁`, the combination `(1 - τ) A_{χ₀} + τ A_{χ₁}` is bijective at every nonzero covector of
`M₁ × M₂`: it is the cut-off external product for the conic cutoff `(1 - τ) χ₀ + τ χ₁`. This is
the hypothesis of the homotopy invariance of the index along a segment
(`TauCeti.index_sectionChartSobolevExtension_eq_of_segment`). -/
theorem bijective_smul_add_smul_sectionExternalProductCotangentSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (χ₀ χ₁ : ConicCutoff) (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id) {τ : ℝ}
    (hτ : τ ∈ Icc 0 1) {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hζ : ζ ≠ 0) :
    Function.Bijective ((1 - τ : ℂ) • sectionExternalProductCotangentSymbol χ₀ q₁ q₂ a a' b b' p ζ +
      (τ : ℂ) • sectionExternalProductCotangentSymbol χ₁ q₁ q₂ a a' b b' p ζ) := by
  have h := sectionExternalProductCotangentSymbol_conicCutoffLineMap q₁ q₂ χ₀ χ₁ ⟨τ, hτ⟩ a a' b b'
    p ζ
  rw [Subtype.coe_mk] at h
  rw [← h]
  exact bijective_sectionExternalProductCotangentSymbol _ q₁ q₂ hq₁0 hq₂0 hq₁pos hq₂pos ha ha' hb
    hb' hζ

/-! ### Invariance under products of diffeomorphisms -/

section Invariance

variable (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)
  (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- **Invariance of the cut-off external product.** Let `h₁` and `h₂` be diffeomorphisms of `M₁`
and `M₂`, read on the fibres through linear maps `Aᵢ x : Eᵢ (h₁⁻¹ x) → Eᵢ x` with right inverses
`Bᵢ x : Eᵢ x → Eᵢ (h₁⁻¹ x)`, and `Cᵢ y : Fᵢ (h₂⁻¹ y) → Fᵢ y` with right inverses
`Dᵢ y : Fᵢ y → Fᵢ (h₂⁻¹ y)`. Suppose that `q₁` and `q₂` are invariant under `h₁` and `h₂` and that
the four entries are invariant:

`A₁ ∘ a(h₁⁻¹ x, ξ ∘ dh₁) ∘ B₀ = a(x, ξ)`, `A₀ ∘ a'(h₁⁻¹ x, ξ ∘ dh₁) ∘ B₁ = a'(x, ξ)`,
`C₁ ∘ b(h₂⁻¹ y, η ∘ dh₂) ∘ D₀ = b(y, η)`, `C₀ ∘ b'(h₂⁻¹ y, η ∘ dh₂) ∘ D₁ = b'(y, η)`.

Then `A_χ(a, a', b, b')` is invariant under `h = (h₁, h₂)` acting on `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` through
`(B₀ ⊗ D₀) × (B₁ ⊗ D₁)` and on `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` through `(A₁ ⊗ C₀) × (A₀ ⊗ C₁)`:

`((A₁ ⊗ C₀) × (A₀ ⊗ C₁)) ∘ A_χ(h⁻¹ p, ζ ∘ dh) ∘ ((B₀ ⊗ D₀) × (B₁ ⊗ D₁)) = A_χ(p, ζ)`.

For a product action of `G × H` this is the invariance of the principal symbol that Haar averaging
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`) asks for. -/
theorem map_sectionExternalProductCotangentSymbol_map_prodCongrProdEuclidean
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
    (hq₁ : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ (h₁.symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x))) =
        q₁ x ξ)
    (hq₂ : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ (h₂.symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y))) =
        q₂ y η)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    (LinearMap.prodMap (TensorProduct.map (A₁ p.1) (C₀ p.2))
        (TensorProduct.map (A₀ p.1) (C₁ p.2)) :
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) ((h₁.prodCongrProdEuclidean h₂).symm p)
          →ₗ[ℂ] (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p)
        (sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b'
          ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          ((LinearMap.prodMap (TensorProduct.map (B₀ p.1) (D₀ p.2))
              (TensorProduct.map (B₁ p.1) (D₁ p.2)) :
              (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
                (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
                  ((h₁.prodCongrProdEuclidean h₂).symm p)) w)) =
      sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ w := by
  -- Each of the four entries is a cut-off lift, whose invariance is
  -- `map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean` or its `Snd` sibling.
  simp only [sectionExternalProductCotangentSymbol_apply, LinearMap.prodMap_apply, Prod.mk.injEq,
    map_sub, map_add]
  -- In the invariance lemmas of the entries the tensor maps start at `E (h₁⁻¹ x) ⊗ G (h₂⁻¹ y)`,
  -- here at the fibre of `E ⊠ G` over `h⁻¹ p`. These agree once `h⁻¹ p` unfolds to
  -- `(h₁⁻¹ x, h₂⁻¹ y)`, so the lemmas are used through `exact` rather than `rw`.
  exact ⟨congrArg₂ (· - ·)
      (map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₁ B₀ C₀
        D₀ hCD₀ a ha hq₁ hq₂ p ζ w.1)
      (map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₁ B₁ C₀
        D₁ hAB₁ b' hb' hq₁ hq₂ p ζ w.2),
    congrArg₂ (· + ·)
      (map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₀ B₀ C₁
        D₀ hAB₀ b hb hq₁ hq₂ p ζ w.1)
      (map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₀ B₁ C₁
        D₁ hCD₁ a' ha' hq₁ hq₂ p ζ w.2)⟩

end Invariance

section Symbol

variable [T2Space M₁] [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
  [∀ x, Module ℝ (E₀ x)] [VectorBundle ℝ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  [∀ x, Module ℝ (E₁ x)] [VectorBundle ℝ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  [∀ y, Module ℝ (F₀ y)] [VectorBundle ℝ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  [∀ y, Module ℝ (F₁ y)] [VectorBundle ℝ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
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

/-- **The cut-off external product is a symbol.** Let `q₁` and `q₂` be smooth positively
homogeneous functions of a common degree `k > 0` on the cotangent bundles of `M₁` and `M₂`,
positive at nonzero covectors. If `a`, `a'`, `b` and `b'` are smooth homogeneous symbols of degree
`m`, then their cut-off external product `A_χ` is a smooth homogeneous symbol of degree `m` from
`E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁` to `E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁` on `M₁ × M₂`. -/
theorem sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols {k m : ℝ}
    (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (ha' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂)
        (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  exact prod_coprod_mem_sectionHomogeneousCotangentSymbols
    (sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂
      hq₁pos hq₂pos ha)
    (neg_mem (sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂
      hk hq₁ hq₂ hq₁pos hq₂pos hb'))
    (sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁
      hq₂ hq₁pos hq₂pos hb)
    (sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂
      hq₁pos hq₂pos ha')

/-- **Quantization of the cut-off external product.** On compact `M₁` and `M₂`, let `q₁`, `q₂` be
smooth positively homogeneous functions of a common degree `k > 0`, positive at nonzero
covectors, and let `a`, `a'`, `b`, `b'` be smooth homogeneous symbols of degree `m` with
`a' a = a a' = q₁` and `b' b = b b' = q₂` at nonzero covectors. Then there is an elliptic classical
pseudodifferential operator of order `m` from `Γ(E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁)` to
`Γ(E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁)` over `M₁ × M₂` whose principal symbol is the cut-off external product
`A_χ(a, a', b, b')`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol
    [CompactSpace M₁] [CompactSpace M₂] {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (hsa : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hsa' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hsb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hsb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m)
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
    ∃ P ∈ sectionClassicalPseudodifferentialOperators (n := n₁ + n₂)
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (E := ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (F := ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m,
      sectionClassicalPrincipalSymbol m P =
          sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' ∧
        IsSectionClassicalElliptic m P := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  have hq₁0 : ∀ x, q₁ x 0 = 0 := fun x ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x)
  have hq₂0 : ∀ y, q₂ y 0 = 0 := fun y ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y)
  obtain ⟨P, hP, hPs⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
      (sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁
        hq₂ hq₁pos hq₂pos hsa hsa' hsb hsb') isCompact_univ fun p hp ↦ absurd (mem_univ p) hp
  refine ⟨P, hP, hPs, isSectionClassicalElliptic_iff.2 fun p ↦
    isSectionClassicalEllipticAt_iff.2 fun ζ hζ ↦ ?_⟩
  rw [hPs]
  exact bijective_sectionExternalProductCotangentSymbol χ q₁ q₂ hq₁0 hq₂0 hq₁pos hq₂pos ha ha' hb
    hb' hζ

end Symbol

end Module

section Hermitian

/-! ### The cut-off external product of symbols between Hermitian bundles

For Hermitian bundles, the entries `a'` and `b'` of `A_χ` are the fibrewise adjoints of `a` and
`b`, and the block is invertible at nonzero covectors as soon as `a` and `b` are. -/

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

/-- On the cone `0 ≤ q₂(y, η) ≤ q₁(x, ξ)` with `q₁(x, ξ) > 0`, the first cutoff is `1`, and the
cut-off external product `A_χ(a, a†, b, b†)` is the block of `a(x, ξ)` and `c₂ b(y, η)`. -/
theorem sectionExternalProductCotangentSymbol_adjoint_of_le {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} [FiniteDimensional ℂ (E₀ p.1)]
    [FiniteDimensional ℂ (E₁ p.1)] [FiniteDimensional ℂ (F₀ p.2)] [FiniteDimensional ℂ (F₁ p.2)]
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ =
      (((a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint ((χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
              b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        ((((χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
              b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint (a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  simp only [sectionExternalProductCotangentSymbol,
    sectionConicCutoffFstCotangentSymbol_of_le χ q₁ q₂ _ hpos hnonneg hle,
    sectionConicCutoffSndCotangentSymbol_def, sectionSymbolAdjoint_eq, map_smulₛₗ,
    Complex.conj_ofReal, LinearMap.lTensor_smul]
  -- The sides differ only in whether the fibres are written `ExternalTensor ℂ E F p` or
  -- `E p.1 ⊗[ℂ] F p.2`, which `rfl` unfolds.
  rfl

/-- On the cone `0 ≤ q₁(x, ξ) ≤ q₂(y, η)` with `q₂(y, η) > 0`, the second cutoff is `1`, and the
cut-off external product `A_χ(a, a†, b, b†)` is the block of `c₁ a(x, ξ)` and `b(y, η)`. -/
theorem sectionExternalProductCotangentSymbol_adjoint_of_ge {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} [FiniteDimensional ℂ (E₀ p.1)]
    [FiniteDimensional ℂ (E₁ p.1)] [FiniteDimensional ℂ (F₀ p.2)] [FiniteDimensional ℂ (F₁ p.2)]
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ =
      ((((χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
              a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint (b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        (((b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint ((χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
              a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  simp only [sectionExternalProductCotangentSymbol,
    sectionConicCutoffSndCotangentSymbol_of_le χ q₁ q₂ _ hpos hnonneg hle,
    sectionConicCutoffFstCotangentSymbol_def, sectionSymbolAdjoint_eq, map_smulₛₗ,
    Complex.conj_ofReal, LinearMap.rTensor_smul]
  -- The sides differ only in whether the fibres are written `ExternalTensor ℂ E F p` or
  -- `E p.1 ⊗[ℂ] F p.2`, which `rfl` unfolds.
  rfl

/-- **The cut-off external product of elliptic symbols between Hermitian bundles is elliptic.**
Let `q₁` and `q₂` vanish at the zero covector and be positive at nonzero covectors. If `a(x, ξ)`
and `b(y, η)` are bijective at nonzero covectors, then so is `A_χ(a, a†, b, b†)` at every nonzero
covector of `M₁ × M₂`: one of the two cutoffs is `1` there, and an external product block with an
invertible factor is invertible. -/
theorem bijective_sectionExternalProductCotangentSymbol_adjoint
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ)
    (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) (ha : ∀ x ξ, ξ ≠ 0 → Bijective (a x ξ))
    (hb : ∀ y η, η ≠ 0 → Bijective (b y η)) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Bijective (sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
      (sectionSymbolAdjoint W₀ W₁ b) p ζ) := by
  have := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
  have := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
  have := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
  have := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
  have hq₁nonneg := nonneg_of_apply_zero_of_pos hq₁0 hq₁pos p.1 (prodCotangentFst p ζ)
  have hq₂nonneg := nonneg_of_apply_zero_of_pos hq₂0 hq₂pos p.2 (prodCotangentSnd p ζ)
  -- One of the components of `ζ` is nonzero, and the larger of `q₁` and `q₂` is positive.
  have hne : prodCotangentFst p ζ ≠ 0 ∨ prodCotangentSnd p ζ ≠ 0 := by
    by_contra! h
    exact hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 h)
  rcases le_total (q₂ p.2 (prodCotangentSnd p ζ)) (q₁ p.1 (prodCotangentFst p ζ)) with hle | hle
  · have hξ : prodCotangentFst p ζ ≠ 0 := fun h ↦ by
      have hη := hq₂pos _ _ (hne.resolve_left (not_not.2 h))
      rw [h, hq₁0] at hle
      linarith
    rw [sectionExternalProductCotangentSymbol_adjoint_of_le χ q₁ q₂ a b
      (hq₁pos _ _ hξ) hq₂nonneg hle]
    exact LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left (ha _ _ hξ) _
  · have hη : prodCotangentSnd p ζ ≠ 0 := fun h ↦ by
      have hξ := hq₁pos _ _ (hne.resolve_right (not_not.2 h))
      rw [h, hq₂0] at hle
      linarith
    rw [sectionExternalProductCotangentSymbol_adjoint_of_ge χ q₁ q₂ a b
      (hq₂pos _ _ hη) hq₁nonneg hle]
    exact LinearMap.bijective_prod_coprod_rTensor_lTensor_of_right _ (hb _ _ hη)

/-- **Invariance of the cut-off external product between Hermitian bundles.** Let `h₁` and `h₂` be
diffeomorphisms of `M₁` and `M₂`, read on the fibres through linear isometric equivalences
`Aᵢ x : Eᵢ (h₁⁻¹ x) → Eᵢ x` and `Cᵢ y : Fᵢ (h₂⁻¹ y) → Fᵢ y`. If `q₁` and `q₂` are invariant under
`h₁` and `h₂`, and `a` and `b` are invariant,

`A₁ ∘ a(h₁⁻¹ x, ξ ∘ dh₁) ∘ A₀⁻¹ = a(x, ξ)` and `C₁ ∘ b(h₂⁻¹ y, η ∘ dh₂) ∘ C₀⁻¹ = b(y, η)`,

then so are their fibrewise adjoints (`TauCeti.map_sectionSymbolAdjoint_map_symm`), and
`A_χ(a, a†, b, b†)` is invariant under `h = (h₁, h₂)`:

`((A₁ ⊗ C₀) × (A₀ ⊗ C₁)) ∘ A_χ(h⁻¹ p, ζ ∘ dh) ∘ ((A₀⁻¹ ⊗ C₀⁻¹) × (A₁⁻¹ ⊗ C₁⁻¹)) = A_χ(p, ζ)`. -/
theorem map_sectionExternalProductCotangentSymbol_adjoint_map_prodCongrProdEuclidean
    (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)
    (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)
    (A₀ : ∀ x, E₀ (h₁.symm x) ≃ₗᵢ[ℂ] E₀ x) (A₁ : ∀ x, E₁ (h₁.symm x) ≃ₗᵢ[ℂ] E₁ x)
    (C₀ : ∀ y, F₀ (h₂.symm y) ≃ₗᵢ[ℂ] F₀ y) (C₁ : ∀ y, F₁ (h₂.symm y) ≃ₗᵢ[ℂ] F₁ y)
    (ha : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A₁ x (a (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        ((A₀ x).symm u)) = a x ξ u)
    (hb : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C₁ y (b (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        ((C₀ y).symm w)) = b y η w)
    (hq₁ : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ (h₁.symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x))) =
        q₁ x ξ)
    (hq₂ : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ (h₂.symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y))) =
        q₂ y η)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    (LinearMap.prodMap
        (TensorProduct.map (A₁ p.1 : E₁ (h₁.symm p.1) →ₗ[ℂ] E₁ p.1)
          (C₀ p.2 : F₀ (h₂.symm p.2) →ₗ[ℂ] F₀ p.2))
        (TensorProduct.map (A₀ p.1 : E₀ (h₁.symm p.1) →ₗ[ℂ] E₀ p.1)
          (C₁ p.2 : F₁ (h₂.symm p.2) →ₗ[ℂ] F₁ p.2)) :
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) ((h₁.prodCongrProdEuclidean h₂).symm p)
          →ₗ[ℂ] (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p)
        (sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          ((LinearMap.prodMap
              (TensorProduct.map ((A₀ p.1).symm : E₀ p.1 →ₗ[ℂ] E₀ (h₁.symm p.1))
                ((C₀ p.2).symm : F₀ p.2 →ₗ[ℂ] F₀ (h₂.symm p.2)))
              (TensorProduct.map ((A₁ p.1).symm : E₁ p.1 →ₗ[ℂ] E₁ (h₁.symm p.1))
                ((C₁ p.2).symm : F₁ p.2 →ₗ[ℂ] F₁ (h₂.symm p.2))) :
              (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
                (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
                  ((h₁.prodCongrProdEuclidean h₂).symm p)) w)) =
      sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ w := by
  -- The entries `a†` and `b†` are invariant because `a` and `b` are and the fibre maps are
  -- isometric.
  have ha' (x : M₁) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) (u : E₁ x) :
      A₀ x (sectionSymbolAdjoint V₀ V₁ a (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        ((A₁ x).symm u)) = sectionSymbolAdjoint V₀ V₁ a x ξ u :=
    map_sectionSymbolAdjoint_map_symm (A₁ x) (A₀ x) (ha x ξ) u
  have hb' (y : M₂) (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) (w : F₁ y) :
      C₀ y (sectionSymbolAdjoint W₀ W₁ b (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        ((C₁ y).symm w)) = sectionSymbolAdjoint W₀ W₁ b y η w :=
    map_sectionSymbolAdjoint_map_symm (C₁ y) (C₀ y) (hb y η) w
  exact map_sectionExternalProductCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂
    (fun x ↦ (A₀ x : E₀ (h₁.symm x) →ₗ[ℂ] E₀ x))
    (fun x ↦ ((A₀ x).symm : E₀ x →ₗ[ℂ] E₀ (h₁.symm x)))
    (fun x ↦ (A₁ x : E₁ (h₁.symm x) →ₗ[ℂ] E₁ x))
    (fun x ↦ ((A₁ x).symm : E₁ x →ₗ[ℂ] E₁ (h₁.symm x)))
    (fun y ↦ (C₀ y : F₀ (h₂.symm y) →ₗ[ℂ] F₀ y))
    (fun y ↦ ((C₀ y).symm : F₀ y →ₗ[ℂ] F₀ (h₂.symm y)))
    (fun y ↦ (C₁ y : F₁ (h₂.symm y) →ₗ[ℂ] F₁ y))
    (fun y ↦ ((C₁ y).symm : F₁ y →ₗ[ℂ] F₁ (h₂.symm y)))
    (fun x ↦ (A₀ x).apply_symm_apply) (fun x ↦ (A₁ x).apply_symm_apply)
    (fun y ↦ (C₀ y).apply_symm_apply) (fun y ↦ (C₁ y).apply_symm_apply) ha ha' hb hb' hq₁ hq₂ p ζ w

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

/-- **The cut-off external product between Hermitian bundles is a smooth homogeneous symbol.** Let
`q₁` and `q₂` be smooth positively homogeneous functions of a common degree `k > 0` on the
cotangent bundles of `M₁` and `M₂`, positive at nonzero covectors, and let the Hermitian
structures of `E₀`, `E₁`, `F₀`, `F₁` be smooth. If `a` and `b` are smooth homogeneous symbols of a
common degree `m`, then `A_χ(a, a†, b, b†)` is a smooth homogeneous symbol of degree `m` from
`E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` on `M₁ × M₂`. -/
theorem sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols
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
    sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂)
        (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m :=
  sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂
    hq₁pos hq₂pos ha (sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols ha hE₀ hE₁) hb
    (sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols hb hF₀ hF₁)

/-- **Quantizing the cut-off external product between Hermitian bundles.** Let `M₁` and `M₂` be
compact, and let the data be as in
`TauCeti.sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols`.
If moreover `a(x, ξ)` and `b(y, η)` are bijective at nonzero covectors, as the principal symbols of
elliptic operators are, then there is an elliptic classical pseudodifferential operator of order `m`
from `Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁)` to `Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` on `M₁ × M₂` whose principal symbol is the
cut-off external product `A_χ(a, a†, b, b†)`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_adjoint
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
          sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
            (sectionSymbolAdjoint W₀ W₁ b) ∧
        IsSectionClassicalElliptic m P := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨P, hP, hPs⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
      (sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols
        χ q₁ q₂ a b hk hq₁ hq₂ hq₁pos hq₂pos ha hb hE₀ hE₁ hF₀ hF₁) isCompact_univ
      fun p hp ↦ absurd (mem_univ p) hp
  refine ⟨P, hP, hPs, isSectionClassicalElliptic_iff.2 fun p ↦
    isSectionClassicalEllipticAt_iff.2 fun ζ hζ ↦ ?_⟩
  rw [hPs]
  exact bijective_sectionExternalProductCotangentSymbol_adjoint χ q₁ q₂ a b
    (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x))
    (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y))
    hq₁pos hq₂pos ha' hb' hζ

end Smooth

end Hermitian

end TauCeti
