/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.Average
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.ContinuousHomotopy
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PolarDecomposition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Uncut
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Segment
public import TauCeti.MeasureTheory.Function.LpSection.Action.ContMDiff
import TauCeti.Geometry.Diffeomorphism.Action
import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
import TauCeti.LinearAlgebra.LinearMap.Segment

/-!
# The equivariant index of a quantization of the cut-off external product

Let `M₁` and `M₂` be compact manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, with `M₁ × M₂` charted on
`ℝⁿ¹⁺ⁿ²` by products of charts (`TauCeti.prodEuclideanChartedSpace`), and let `E₀`, `E₁` be
Hermitian vector bundles over `M₁` and `F₀`, `F₁` Hermitian vector bundles over `M₂`. The external
tensor products carry the tensor product metrics (`TauCeti.ExternalTensor.instInnerProductSpace`),
and the even and odd bundles

`E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`

over `M₁ × M₂` carry the orthogonal sums of these metrics (`TauCeti.HermitianSum`). For symbols
`a : E₀ → E₁`, `a' : E₁ → E₀` on `M₁` and `b : F₀ → F₁`, `b' : F₁ → F₀` on `M₂`, normalized by
`a' a = a a' = s₁` and `b' b = b b' = s₂` at nonzero covectors for positive `s₁`, `s₂`, and a
conic cutoff `χ` applied to the ratios `q₁ / (q₁ + q₂)` and `q₂ / (q₁ + q₂)` of functions `q₁`,
`q₂` on the covectors, vanishing at zero and positive elsewhere, the cut-off external product `A_χ`
(`TauCeti.sectionExternalProductCotangentSymbol`) is a symbol from the even to the odd bundle, read
on the fibres of the orthogonal sums through their identifications with products
(`TauCeti.HermitianSum.toProd`).

Let a compact group `G` act on `M₁ × M₂`, preserving a measure with a smooth positive density, and
on the even and odd bundles by fibrewise linear isometries, and let `P : Γ(even) → Γ(odd)` be an
equivariant classical pseudodifferential operator of order `m ≥ 0` with principal symbol `A_χ`. Its
equivariant index `[ker P] - [coker P]` (`TauCeti.sectionChartSobolevEquivariantIndex`) is defined,
since `P` is elliptic
(`TauCeti.isSectionClassicalElliptic_of_sectionExternalProductCotangentSymbol`).
This file proves that it depends neither on the auxiliary cutoff `χ` nor on the functions `q₁`,
`q₂` in its ratios nor on a positive rescaling of the factors, the equivariant form of
`TauCeti.index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol`: the
straight line from `A_{χ₀}(a, a', b, b')` to `A_{χ₁}(r₁ a, r₁ a', r₂ b, r₂ b')`, with cutoffs read
with other functions `q₁'`, `q₂'`, consists of symbols bijective at nonzero covectors
(`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`), and
the equivariant index is constant along such a segment of elliptic symbols
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_segment`).

Nor does it change along straight-line homotopies of the factors. For Hermitian factors, `a' = a†`
and `b' = b†`, no normalization is needed: if the segments from `a₀` to `a₁` and from `b₀` to `b₁`
consist of symbols bijective at nonzero covectors, then so does the segment from
`A_{χ₀}(a₀, a₀†, b₀, b₀†)` to `A_{χ₁}(a₁, a₁†, b₁, b₁†)`
(`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol_adjoint`). In particular
elliptic symbols `a` and `b` may be rescaled by positive functions and replaced by positive
multiples `w₁ U_a`, `w₂ U_b` of their polar factors, which are normalized
(`TauCeti.bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor`). For principal symbols
`a = σ_P` and `b = σ_Q` of orders `m₁` and `m₂`, this passes from `|ξ| ^ (1 - m₁) σ_P` and
`|η| ^ (1 - m₂) σ_Q`, of order one, to the normalized symbols `|ξ| U_a` and `|η| U_b`.

An operator need not have a cut-off external product as principal symbol to be compared with the
quantizations of `A_χ`. Let `G` be a compact Lie group acting smoothly on `M₁ × M₂` and on the even
and odd bundles (`TauCeti.IsometricBundleAction.IsContMDiff`). For Hermitian factors, `a' = a†` and
`b' = b†` with `a`, `b` smooth, homogeneous of a positive degree `m` and bijective at nonzero
covectors, let `A` be the uncut external product
(`TauCeti.sectionUncutExternalProductCotangentSymbol`), which need not be smooth.
If a classical operator `P`, not necessarily equivariant, has principal symbol positive relative to
`A`, then every equivariant average `Q` of `P`, such as its Haar average, is elliptic and has the
equivariant index of an equivariant elliptic operator `R` with principal symbol `A_χ`, provided the
actions intertwine `A` and `A_χ`
(`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos`). The straight
homotopy from `A` to `A_χ` (`TauCeti.sectionExternalProductCotangentHomotopy`) is continuous,
homogeneous and bijective at nonzero covectors, so the comparison of
`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral` applies to
it. This is how classical approximations of the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q`, whose
principal symbol is `A`, are compared with the quantized `A_χ`.

The operator approximated need not be pseudodifferential. Let
`T : H^m(M₁ × M₂; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁, μ)` be bounded, with `[x] ↦ T x`
closed in `L²`, equivariant and Fredholm on its graph space, so that it has an equivariant index.
There is a `δ > 0`, depending only on `T` and the action of `G`, with the following property.
For every cut-off external product `A_χ` of normalized symbols such that the actions intertwine `A`
and `A_χ`, and every classical operator `P` within `δ` of `T` in the operator norm `H^m → L²` whose
principal symbol is positive relative to the uncut `A`, the equivariant index of `T` is that of
every equivariant elliptic operator `R` with principal symbol `A_χ`; this is
`TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`.
The Haar average of `P` has the equivariant index of `T`
(`TauCeti.exists_pos_sectionChartSobolevEquivariantIndex_eq_of_norm_sub_lt`) and, by the previous
result, that of `R`. For the even-to-odd block `D⁺` of `D_P ⊗ 1 + Γ ⊗ D_Q`, read on
`H¹(M₁ × M₂)`, with its classical approximations `D_ε⁺`, this is the comparison of `D⁺` with the
equivariant quantization of `A_χ`.

## Main results

* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol`: two
  equivariant elliptic classical operators of order `m ≥ 0` on `M₁ × M₂` whose principal symbols
  are cut-off external products of the same normalized factors, up to positive rescaling, for two
  conic cutoffs and two choices of the functions in the ratios have the same equivariant index.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol_adjoint`:
  the equivariant index of a quantization of a positive multiple of `A_χ(a, a†, b, b†)` is invariant
  under straight-line homotopies of elliptic symbols in `a` and `b`.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_eq_smul_sectionSymbolPolarFactor`: it does not
  change when positive multiples of `a` and `b` are replaced by positive multiples of their polar
  factors.
* `TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos`: an equivariant
  average of an operator positive relative to the uncut external product `A` has the equivariant
  index of an equivariant operator with principal symbol `A_χ`.
* `TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`
  states that a closed equivariant Fredholm operator `H^m → L²` has the equivariant index of every
  equivariant operator with principal symbol `A_χ` as soon as it is within some `δ > 0`, depending
  only on the operator and the action, of a classical operator positive relative to `A`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols), §6 (homotopy invariance of the equivariant index)
  and §9, pp. 526–530 (the external product of elliptic operators).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℂ W₁ F₁]

omit [T2Space M₁] [T2Space M₂] in
/-- If a point of the segment between two maps of the fibres of `E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁` and
`E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁` is bijective, so is that point of the segment between the same maps read on
the fibres of the orthogonal sums. -/
private theorem bijective_smul_add_smul_toProd_symm_comp_comp_toProd {p : M₁ × M₂}
    {S₀ S₁ : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p} {τ : ℝ}
    (h : Function.Bijective ((1 - τ : ℂ) • S₀ + (τ : ℂ) • S₁)) :
    Function.Bijective ((1 - τ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ S₀ ∘ₗ
        (HermitianSum.toProd p).toLinearMap) +
      (τ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ S₁ ∘ₗ
        (HermitianSum.toProd p).toLinearMap)) := by
  convert (HermitianSum.toProd (𝕜 := ℂ) (E₁ := ExternalTensor ℂ E₁ F₀)
    (E₂ := ExternalTensor ℂ E₀ F₁) p).symm.bijective.comp
      (h.comp (HermitianSum.toProd (𝕜 := ℂ) (E₁ := ExternalTensor ℂ E₀ F₀)
        (E₂ := ExternalTensor ℂ E₁ F₁) p).bijective) using 1
  funext w
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Function.comp_apply, map_add, map_smul]

/-- The homotopy from the uncut to the cut-off external product, read on the fibres of the
orthogonal sums, is continuous. This is
`TauCeti.continuousOn_chartCotangentSymbol_sectionExternalProductCotangentHomotopy` for the real
smooth structures of the external tensor products restricted from their complex ones; the statement
does not involve these structures. -/
private theorem continuousOn_chartCotangentSymbol_toProd_sectionExternalProductCotangentHomotopy
    [VectorBundle ℝ V₀ E₀] [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
    [VectorBundle ℝ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
    [VectorBundle ℝ W₀ F₀] [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
    [VectorBundle ℝ W₁ F₁] [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
    (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) {m : ℝ} (hm : 0 < m)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (ha' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m)
    (T : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))))
    [MemTrivializationAtlas T]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hψ : tsupport ψ ⊆ T.baseSet)
    (v : ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (T' : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))))
    [MemTrivializationAtlas T']
    (θ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hθ : tsupport θ ⊆ T'.baseSet)
    (ℓ : ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (fun q : ℝ × CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
        chartCotangentSymbol (fun p ζ ↦ ((θ p * ψ p : ℝ) : ℂ) * ℓ (T'.continuousLinearMapAt ℂ p
          (((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
            sectionExternalProductCotangentHomotopy χ q₁ q₂ a a' b b' q.1 p ζ ∘ₗ
              (HermitianSum.toProd p).toLinearMap) (T.symm p v)))) e q.2)
      (Set.univ ×ˢ (e.target ×ˢ {η | η ≠ 0})) := by
  -- The external tensor products as real smooth bundles, by restriction of scalars.
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- The trivializations of the orthogonal sums are those of the direct sums.
  let T₁ : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)) := T
  let T₁' : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁)) := T'
  have : MemTrivializationAtlas T₁ := ‹MemTrivializationAtlas T›
  have : MemTrivializationAtlas T₁' := ‹MemTrivializationAtlas T'›
  -- `HermitianSum.toProd` is the identity on fibres, so the reading is that of the homotopy.
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, HermitianSum.toProd_apply,
    HermitianSum.toProd_symm_apply]
  exact continuousOn_chartCotangentSymbol_sectionExternalProductCotangentHomotopy χ hk hq₁ hq₂
    hq₁pos hq₂pos hm ha ha' hb hb' T₁ ψ hψ v T₁' θ hθ ℓ he

omit [T2Space M₁] [T2Space M₂] in
/-- The homotopy from the uncut to the cut-off external product, read on the fibres of the
orthogonal sums, is bijective at nonzero covectors. -/
private theorem bijective_toProd_sectionExternalProductCotangentHomotopy_adjoint (χ : ConicCutoff)
    {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ}
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ x ξ, ξ ≠ 0 → Function.Bijective (a x ξ))
    (hb : ∀ y η, η ≠ 0 → Function.Bijective (b y η)) (τ : ℝ)
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Function.Bijective ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
      sectionExternalProductCotangentHomotopy χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) τ p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap) :=
  (HermitianSum.toProd p).symm.bijective.comp
    ((bijective_sectionExternalProductCotangentHomotopy_adjoint χ q₁ q₂ a b
      (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x))
      (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y))
      hq₁pos hq₂pos ha hb τ hζ).comp (HermitianSum.toProd p).bijective)

-- The real smooth structures of the two orthogonal sums are hypotheses. Instance search finds the
-- real structure of a fibre of a complex external tensor product through the tensor product of
-- modules, which is not reducibly the restriction of the complex structure of its metric used by
-- the real structure of `TauCeti.HermitianSum`, so the latter cannot be inferred from hypotheses on
-- the summands.
variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]

/-! ### The equivariant index -/

variable [CompactSpace M₁] [SecondCountableTopology M₁] [MeasurableSpace M₁] [BorelSpace M₁]
  [CompactSpace M₂] [SecondCountableTopology M₂] [MeasurableSpace M₂] [BorelSpace M₂]
  [ContinuousFiberNorm V₀ E₀] [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm W₀ F₀]
  [ContinuousFiberNorm W₁ F₁]
  {μ : Measure (M₁ × M₂)} [IsFiniteMeasure μ]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace (n₁ + n₂)) μ}
  {κ ι ν ο : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype ο]
  {e : κ → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : κ → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {β : Module.Basis ι ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {e' : ν → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ν → Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)))}
  [∀ j, MemTrivializationAtlas (t' j)]
  {θ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hθ : ∀ j, tsupport (θ j) ⊆ (t' j).baseSet}
  {β' : Module.Basis ο ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hθφ : ∀ j, ∀ y ∈ tsupport (φ j), θ j ((e' j).symm y) = 1}
  {G : Type*} [Group G] [MulAction G (M₁ × M₂)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  {Φ : IsometricBundleAction ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)) G}
  {Ψ : IsometricBundleAction ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) G}
  {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}

/-- **The equivariant index of a quantization of the cut-off external product does not depend on
the cutoff or on the normalization.** On compact `M₁` and `M₂`, let `q₁`, `q₂` and `q₁'`, `q₂'`
vanish at the zero covector and be positive at nonzero covectors, and let `a' a = a a' = s₁` and
`b' b = b b' = s₂` at nonzero covectors, for functions `s₁`, `s₂` positive there, which need not be
`q₁`, `q₂`. Let `c = r₁ a`, `c' = r₁ a'`, `d = r₂ b` and `d' = r₂ b'` at nonzero covectors, for
functions `r₁`, `r₂` positive there. Let a compact group `G` act on `M₁ × M₂`, preserving `μ`, and
on `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`, with the orthogonal sums of the metrics, by
fibrewise linear isometries with strongly continuous representations on the `L²` sections. If `P`
and `R` are equivariant elliptic classical pseudodifferential operators of order `m ≥ 0` between
these bundles whose principal symbols are `A_{χ₀}(a, a', b, b')`, with cutoffs read with `q₁`,
`q₂`, and `A_{χ₁}(c, c', d, d')`, with cutoffs read with `q₁'`, `q₂'`, then `P` and `R` have the
same equivariant index. Their ellipticity follows from their principal symbols
(`TauCeti.isSectionClassicalElliptic_of_sectionExternalProductCotangentSymbol`); since the index
takes it as a proof argument, any proofs may be supplied. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol
    (χ₀ χ₁ : ConicCutoff)
    {q₁ q₁' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ q₂' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (hq₁'0 : ∀ x, q₁' x 0 = 0) (hq₂'0 : ∀ y, q₂' y 0 = 0)
    (hq₁'pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁' x ξ) (hq₂'pos : ∀ y η, η ≠ 0 → 0 < q₂' y η)
    {s₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {s₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hs₁ : ∀ x ξ, ξ ≠ 0 → 0 < s₁ x ξ) (hs₂ : ∀ y η, η ≠ 0 → 0 < s₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (s₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (s₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (s₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (s₂ y η : ℂ) • LinearMap.id)
    {c : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {c' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {d : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {d' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    {r₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {r₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hr₁ : ∀ x ξ, ξ ≠ 0 → 0 < r₁ x ξ) (hr₂ : ∀ y η, η ≠ 0 → 0 < r₂ y η)
    (hc : ∀ x ξ, ξ ≠ 0 → c x ξ = (r₁ x ξ : ℂ) • a x ξ)
    (hc' : ∀ x ξ, ξ ≠ 0 → c' x ξ = (r₁ x ξ : ℂ) • a' x ξ)
    (hd : ∀ y η, η ≠ 0 → d y η = (r₂ y η : ℂ) • b y η)
    (hd' : ∀ y η, η ≠ 0 → d' y η = (r₂ y η : ℂ) • b' y η) {m : ℝ} (hm : 0 ≤ m)
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) (hRe : IsSectionClassicalElliptic m R)
    (hPA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m P p ζ =
      (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ₀ q₁ q₂ a a' b b' p ζ ∘ₗ
          (HermitianSum.toProd p).toLinearMap)
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ₁ q₁' q₂' c c' d d' p ζ ∘ₗ
          (HermitianSum.toProd p).toLinearMap)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯,
        ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm Φ Ψ
        hμG hR hRe hΦ hRG hcE hcF := by
  refine sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β'
    hφ hθφ hm Φ Ψ hμG hP hPe hR hRe hΦ hPG hRG hcE hcF fun τ hτ p ζ hζ ↦ ?_
  -- The segment between the two symbols is the segment between `A_{χ₀}` and `A_{χ₁}`, read
  -- through the identifications of the fibres with products.
  rw [hPA p ζ hζ, hRA p ζ hζ]
  exact bijective_smul_add_smul_toProd_symm_comp_comp_toProd
    (bijective_smul_add_smul_sectionExternalProductCotangentSymbol χ₀ q₁ q₂ χ₁ q₁' q₂' hq₁0 hq₂0
      hq₁pos hq₂pos hq₁'0 hq₂'0 hq₁'pos hq₂'pos hs₁ hs₂ ha ha' hb hb' hr₁ hr₂ hc hc' hd hd' hτ hζ)

/-- **The equivariant index of a quantized cut-off external product is invariant under
straight-line homotopies of its factors.** On compact `M₁` and `M₂`, let `q₁`, `q₂` and `q₁'`,
`q₂'` vanish at the zero covector and be positive at nonzero covectors. Let `a₀, a₁ : E₀ → E₁` and
`b₀, b₁ : F₀ → F₁` be families of linear maps on the cotangent bundles such that
`(1 - τ) a₀ + τ a₁` and `(1 - τ) b₀ + τ b₁` are bijective at nonzero covectors for every
`τ ∈ [0, 1]`; no normalization of the factors is assumed. In the setting of
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol`, if `P`
and `R` are equivariant elliptic classical pseudodifferential operators of order `m ≥ 0` with
principal symbols `s₀ A_{χ₀}(a₀, a₀†, b₀, b₀†)`, with cutoffs read with `q₁`, `q₂`, and
`s₁ A_{χ₁}(a₁, a₁†, b₁, b₁†)`, with cutoffs read with `q₁'`, `q₂'`, for functions `s₀` and `s₁`
positive at nonzero covectors of `M₁ × M₂`, then `P` and `R` have the same equivariant index. The
functions `s₀` and `s₁` allow for operators whose order is not that of the factors. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol_adjoint
    (χ₀ χ₁ : ConicCutoff)
    {q₁ q₁' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ q₂' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (hq₁'0 : ∀ x, q₁' x 0 = 0) (hq₂'0 : ∀ y, q₂' y 0 = 0)
    (hq₁'pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁' x ξ) (hq₂'pos : ∀ y η, η ≠ 0 → 0 < q₂' y η)
    {a₀ a₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b₀ b₁ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Function.Bijective ((1 - τ : ℂ) • a₀ x ξ + (τ : ℂ) • a₁ x ξ))
    (hb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y η, η ≠ 0 →
      Function.Bijective ((1 - τ : ℂ) • b₀ y η + (τ : ℂ) • b₁ y η))
    {s₀ s₁ : (p : M₁ × M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) → ℝ}
    (hs₀ : ∀ p ζ, ζ ≠ 0 → 0 < s₀ p ζ) (hs₁ : ∀ p ζ, ζ ≠ 0 → 0 < s₁ p ζ) {m : ℝ} (hm : 0 ≤ m)
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) (hRe : IsSectionClassicalElliptic m R)
    (hPA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m P p ζ =
      (s₀ p ζ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ₀ q₁ q₂ a₀ (sectionSymbolAdjoint V₀ V₁ a₀) b₀
          (sectionSymbolAdjoint W₀ W₁ b₀) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap))
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      (s₁ p ζ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ₁ q₁' q₂' a₁ (sectionSymbolAdjoint V₀ V₁ a₁) b₁
          (sectionSymbolAdjoint W₀ W₁ b₁) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap))
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯,
        ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm Φ Ψ
        hμG hR hRe hΦ hRG hcE hcF := by
  refine sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β'
    hφ hθφ hm Φ Ψ hμG hP hPe hR hRe hΦ hPG hRG hcE hcF fun τ hτ p ζ hζ ↦ ?_
  rw [hPA p ζ hζ, hRA p ζ hζ]
  -- Positive multiples of the ends of a segment of bijective maps are joined by such a segment.
  exact LinearMap.bijective_smul_smul_add_smul_smul_of_forall_mem_Icc
    (fun σ hσ ↦ bijective_smul_add_smul_toProd_symm_comp_comp_toProd
      (bijective_smul_add_smul_sectionExternalProductCotangentSymbol_adjoint χ₀ χ₁ hq₁0 hq₂0 hq₁pos
        hq₂pos hq₁'0 hq₂'0 hq₁'pos hq₂'pos ha hb hσ hζ)) hτ (hs₀ p ζ hζ).le (hs₁ p ζ hζ).le
    (convex_Ioi (0 : ℝ) (hs₀ p ζ hζ) (hs₁ p ζ hζ) (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ))

/-- **Normalizing the factors of a quantized cut-off external product by their polar factors keeps
its equivariant index.** Let `a : E₀ → E₁` and `b : F₀ → F₁` be bijective at nonzero covectors,
with polar factors `U_a` and `U_b` (`TauCeti.sectionSymbolPolarFactor`). At nonzero covectors let
`a₀ = r₁ a`, `b₀ = r₂ b`, `a₁ = w₁ U_a` and `b₁ = w₂ U_b`, for functions `r₁`, `r₂`, `w₁`, `w₂`
positive there. In the setting of
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol_adjoint`,
equivariant elliptic operators `P` and `R` with principal symbols `A_{χ₀}(a₀, a₀†, b₀, b₀†)` and
`A_{χ₁}(a₁, a₁†, b₁, b₁†)` have the same equivariant index.

For principal symbols `a = σ_P` and `b = σ_Q` of orders `m₁` and `m₂`, with `r₁ = |ξ| ^ (1 - m₁)`,
`r₂ = |η| ^ (1 - m₂)`, `w₁ = |ξ|` and `w₂ = |η|`, this replaces the factors, rescaled to order one,
by symbols with `a₁† a₁ = a₁ a₁† = |ξ| ^ 2` and `b₁† b₁ = b₁ b₁† = |η| ^ 2`. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_eq_smul_sectionSymbolPolarFactor
    (χ₀ χ₁ : ConicCutoff)
    {q₁ q₁' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ q₂' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (hq₁'0 : ∀ x, q₁' x 0 = 0) (hq₂'0 : ∀ y, q₂' y 0 = 0)
    (hq₁'pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁' x ξ) (hq₂'pos : ∀ y η, η ≠ 0 → 0 < q₂' y η)
    {a a₀ a₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b b₀ b₁ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ x ξ, ξ ≠ 0 → Function.Bijective (a x ξ))
    (hb : ∀ y η, η ≠ 0 → Function.Bijective (b y η))
    {r₁ w₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {r₂ w₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hr₁ : ∀ x ξ, ξ ≠ 0 → 0 < r₁ x ξ) (hr₂ : ∀ y η, η ≠ 0 → 0 < r₂ y η)
    (hw₁ : ∀ x ξ, ξ ≠ 0 → 0 < w₁ x ξ) (hw₂ : ∀ y η, η ≠ 0 → 0 < w₂ y η)
    (ha₀ : ∀ x ξ, ξ ≠ 0 → a₀ x ξ = (r₁ x ξ : ℂ) • a x ξ)
    (hb₀ : ∀ y η, η ≠ 0 → b₀ y η = (r₂ y η : ℂ) • b y η)
    (ha₁ : ∀ x ξ, ξ ≠ 0 → a₁ x ξ = (w₁ x ξ : ℂ) • sectionSymbolPolarFactor V₀ V₁ a x ξ)
    (hb₁ : ∀ y η, η ≠ 0 → b₁ y η = (w₂ y η : ℂ) • sectionSymbolPolarFactor W₀ W₁ b y η)
    {m : ℝ} (hm : 0 ≤ m)
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) (hRe : IsSectionClassicalElliptic m R)
    (hPA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m P p ζ =
      (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ₀ q₁ q₂ a₀ (sectionSymbolAdjoint V₀ V₁ a₀) b₀
          (sectionSymbolAdjoint W₀ W₁ b₀) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap)
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ₁ q₁' q₂' a₁ (sectionSymbolAdjoint V₀ V₁ a₁) b₁
          (sectionSymbolAdjoint W₀ W₁ b₁) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯,
        ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm Φ Ψ
        hμG hR hRe hΦ hRG hcE hcF :=
  sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol_adjoint χ₀ χ₁
    hq₁0 hq₂0 hq₁pos hq₂pos hq₁'0 hq₂'0 hq₁'pos hq₂'pos (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (fun τ hτ x ξ hξ ↦ by
      rw [ha₀ x ξ hξ, ha₁ x ξ hξ]
      exact bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor hξ (ha x ξ hξ) (hr₁ x ξ hξ)
        (hw₁ x ξ hξ) hτ)
    (fun τ hτ y η hη ↦ by
      rw [hb₀ y η hη, hb₁ y η hη]
      exact bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor hη (hb y η hη) (hr₂ y η hη)
        (hw₂ y η hη) hτ)
    (s₀ := 1) (s₁ := 1) (fun _ _ _ ↦ one_pos) (fun _ _ _ ↦ one_pos) hm hP hPe hR hRe
    (fun p ζ hζ ↦ by simpa using hPA p ζ hζ) (fun p ζ hζ ↦ by simpa using hRA p ζ hζ) hΦ hPG hRG
    hcE hcF

/-! ### Comparison through the uncut external product

An operator need not have the cut-off external product `A_χ` as principal symbol to be compared
with its quantizations: positivity relative to the uncut external product `A` suffices, through the
straight homotopy from `A` to `A_χ` (`TauCeti.sectionExternalProductCotangentHomotopy`). This is the
form in which classical approximations of the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q`, whose
principal symbol is `A`, are compared with the quantized `A_χ`. -/

section Uncut

variable [NeZero (n₁ + n₂)]
  [VectorBundle ℝ V₀ E₀] [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  [VectorBundle ℝ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  [VectorBundle ℝ W₀ F₀] [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  [VectorBundle ℝ W₁ F₁] [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ G (M₁ × M₂)]

/-- **Operators positive relative to the uncut external product have the equivariant index of the
quantized cut-off external product.** On compact `M₁` and `M₂`, let `q₁`, `q₂` be smooth
positively homogeneous functions of a common degree `k > 0` on their cotangent bundles, positive
at nonzero covectors, let the Hermitian metrics of `E₀`, `E₁`, `F₀`, `F₁` be smooth, and let `a`
and `b` be smooth homogeneous symbols of a positive degree `m`, bijective at nonzero covectors.
Let a compact Lie group `G` act smoothly on `M₁ × M₂`, preserving `μ`, and by smooth isometric
actions `Φ` on `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `Ψ` on `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`
(`TauCeti.IsometricBundleAction.IsContMDiff`). Suppose that the actions intertwine the uncut
external product `A = A(a, a†, b, b†)` and the cut-off external product
`A_χ = A_χ(a, a†, b, b†)`: `Ψ g x (A(g⁻¹ x, ζ ∘ dg) w) = A(x, ζ) (Φ g x w)`, and similarly for
`A_χ`. Products of actions intertwine the external products of equivariant symbols, by
`TauCeti.IsometricBundleAction.hermitianSum_externalTensor_sectionUncutExternalProductCotangentSymbol_adjoint`
and
`TauCeti.IsometricBundleAction.hermitianSum_externalTensor_sectionExternalProductCotangentSymbol_adjoint`.

Let `P` be a classical pseudodifferential operator of order `m` from `Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁)` to
`Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`, not necessarily equivariant, whose principal symbol is positive relative
to `A`: `0 < re ⟪A(p, ζ) v, σ_m(P)(p, ζ) v⟫` for every nonzero covector `ζ` and every `v ≠ 0`. Let
`Q` be an equivariant classical operator of order `m` which is an average of `P` for a probability
measure `ν` on `G`, such as its Haar average. If `R` is an equivariant elliptic classical operator
of order `m` whose principal symbol is `A_χ`, then `Q` is elliptic and has the equivariant index of
`R`. -/
theorem exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞)
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) {m : ℝ} (hm : 0 < m)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (ha' : ∀ x ξ, ξ ≠ 0 → Function.Bijective (a x ξ))
    (hb' : ∀ y η, η ≠ 0 → Function.Bijective (b y η))
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁)
    (hAG : ∀ g x (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ)
      (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) (g⁻¹ • x)),
      Ψ g x ((HermitianSum.toProd _).symm (sectionUncutExternalProductCotangentSymbol a
        (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) (g⁻¹ • x)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (g • · : M₁ × M₂ → M₁ × M₂) (g⁻¹ • x)))
          (HermitianSum.toProd _ w))) =
        (HermitianSum.toProd x).symm (sectionUncutExternalProductCotangentSymbol a
          (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
            (HermitianSum.toProd x (Φ g x w))))
    (hAχG : ∀ g x (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ)
      (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) (g⁻¹ • x)),
      Ψ g x ((HermitianSum.toProd _).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
        (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) (g⁻¹ • x)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (g • · : M₁ × M₂ → M₁ × M₂) (g⁻¹ • x)))
          (HermitianSum.toProd _ w))) =
        (HermitianSum.toProd x).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
          (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
            (HermitianSum.toProd x (Φ g x w))))
    [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
    {P Q R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPA : ∀ x ζ, ζ ≠ 0 → ∀ v : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) x,
      v ≠ 0 →
      0 < RCLike.re ⟪(HermitianSum.toProd x).symm (sectionUncutExternalProductCotangentSymbol a
        (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
          (HermitianSum.toProd x v)), sectionClassicalPrincipalSymbol m P x ζ v⟫_ℂ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQP : ∀ s x (φ : HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) x →L[ℂ] ℂ),
      φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    (hQG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q v y = Ψ g y (Q u (g⁻¹ • y)))
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) (hRe : IsSectionClassicalElliptic m R)
    (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
    (hRA : ∀ x ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R x ζ =
      (HermitianSum.toProd x).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) x ζ ∘ₗ (HermitianSum.toProd x).toLinearMap) :
    ∃ hQe : IsSectionClassicalElliptic m Q,
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le Φ
          Ψ hμG hQ hQe hΦ.exists_contMDiffSection_apply_eq hQG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le Φ
          Ψ hμG hR hRe hΦ.exists_contMDiffSection_apply_eq hRG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ G (M₁ × M₂) :=
    ContMDiffSMul.contMDiffConstSMul IG
  have haA := sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols ha hE₀ hE₁
  have hbA := sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols hb hF₀ hF₁
  -- The homotopy from `A` to `A_χ`, read on the fibres of the orthogonal sums.
  set H := fun τ (x : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ) ↦
    (HermitianSum.toProd x).symm.toLinearMap ∘ₗ
      sectionExternalProductCotangentHomotopy χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) τ x ζ ∘ₗ (HermitianSum.toProd x).toLinearMap with hH
  have hHb (τ : ℝ) (_ : τ ∈ Set.Icc (0 : ℝ) 1) x ζ (hζ : ζ ≠ 0) : Function.Bijective (H τ x ζ) :=
    bijective_toProd_sectionExternalProductCotangentHomotopy_adjoint χ hq₁ hq₂ hq₁pos hq₂pos ha' hb'
      τ hζ
  refine exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral hμ he ψ t ρ hρ
    β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le Φ Ψ hμG
    (α := Diffeomorph.smulMonoidHom 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ G (M₁ × M₂))
    (κF := fun g x ↦ (Ψ g x).toContinuousLinearMap)
    (κE := fun g x ↦ (Φ.linearIsometryEquiv g x).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (contMDiff_inv_smul IG _ ∞) (fun _ _ ↦ rfl) (IsometricBundleAction.isContMDiff_iff.1 hΨ)
    hΦ.contMDiffOn_linearIsometryEquiv_symm σ
    (fun g s y ↦ (hσΦ g s _).trans (Φ.linearIsometryEquiv_symm_apply_section g s y).symm)
    (fun _ _ _ ↦ rfl) hσΦ hΦ.exists_contMDiffSection_apply_eq
    (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
    (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) (H := H) ?_ ?_ hHb ?_
    hR hRe hRG ν hP ?_ hQ hQP hQG ?_
  · exact fun T _ ψ₀ hψ₀ v T' _ θ₀ hθ₀ ℓ e₀ he₀ ↦
      (continuousOn_chartCotangentSymbol_toProd_sectionExternalProductCotangentHomotopy χ hk hq₁ hq₂
        hq₁pos hq₂pos hm ha haA hb hbA T ψ₀ hψ₀ v T' θ₀ hθ₀ ℓ he₀).mono fun _ h ↦ ⟨trivial, h.2⟩
  -- Homogeneity.
  · exact fun τ _ x ζ r hr ↦ by simp only [hH, LinearMap.smul_comp, LinearMap.comp_smul,
      sectionExternalProductCotangentHomotopy_smul χ hq₁ hq₂ ha haA hb hbA τ x ζ hr]
  · -- Invariance: the homotopy is a combination of the ends, which the actions intertwine.
    intro τ _ g x ζ w
    have h₀ := hAG g x ζ ((Φ.linearIsometryEquiv g x).symm w)
    have h₁ := hAχG g x ζ ((Φ.linearIsometryEquiv g x).symm w)
    rw [Φ.apply_linearIsometryEquiv_symm_apply] at h₀ h₁
    -- The general theorem states invariance through `κF g x`, `κE g x` and `(α g).symm x`. By
    -- definition these are `Ψ g x`, the inverse of `Φ.linearIsometryEquiv g x` and `g⁻¹ • x`; the
    -- last reduction holds since the bodies of `Diffeomorph.smulMonoidHom` and
    -- `Diffeomorph.constSmul` are exposed.
    change Ψ g x (H τ (g⁻¹ • x) (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (g • ·) (g⁻¹ • x))) ((Φ.linearIsometryEquiv g x).symm w)) =
        H τ x ζ w
    simp only [hH, sectionExternalProductCotangentHomotopy_def, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_add, map_smul,
      ← h₀, ← h₁]
  -- At the start, positivity relative to `A`.
  · exact fun x ζ hζ v hv ↦ by simpa [hH] using hPA x ζ hζ v hv
  · -- At the end, `σ_m(R) = A_χ` is positive relative to itself.
    intro x ζ hζ v hv
    rw [show sectionClassicalPrincipalSymbol m R x ζ = H 1 x ζ by simp [hH, hRA x ζ hζ]]
    exact re_inner_self_pos.2 fun h ↦
      hv ((hHb 1 (Set.right_mem_Icc.2 zero_le_one) x ζ hζ).1 (h.trans (map_zero _).symm))

/-- **Norm approximations positive relative to the uncut external product compute the equivariant
index through the quantized cut-off external product.** In the setting of
`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos`, let
`T : H^m(M₁ × M₂; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁, μ)` be a bounded operator such that the
partial operator `[x] ↦ T x` in `L²`, with domain the image of `H^m`, is closed, commutes with the
actions of `G` and is Fredholm on its graph space. It need not be pseudodifferential; it has an
equivariant index `[ker] - [coker]`, read on its graph space
(`ContIntertwiningMap.equivariantIndex`).

Then there is a `δ > 0`, depending only on `T` and the action of `G`, with the following property.
Suppose one classical pseudodifferential operator `P` of order `m`, not necessarily equivariant,
has extension `H^m → H⁰ = L²` within `δ` of `T` in operator norm. Let `A_χ = A_χ(a, a†, b, b†)` be
a cut-off external product of symbols such that the actions intertwine `A` and `A_χ`, as in
`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos`, let `R` be an
equivariant elliptic classical operator of order `m` with principal symbol `A_χ`, and suppose the
principal symbol of `P` is positive relative to the uncut external product `A = A(a, a†, b, b†)`:
`0 < re ⟪A(p, ζ) v, σ_m(P)(p, ζ) v⟫` for every nonzero covector `ζ` and every `v ≠ 0`. Then the
equivariant index of `T` is that of `R`.

For the even-to-odd block `D⁺` of `D_P ⊗ 1 + Γ ⊗ D_Q`, read on `H¹(M₁ × M₂)` and approximated by
classical operators `D_ε⁺`, this compares `D⁺` with the equivariant quantization of `A_χ`. -/
theorem exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞)
    {m : ℝ} (hm : 0 < m)
    {T : sectionChartSobolevSpace he ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 μ}
    (hTcl :
      ((sectionChartSobolevToLpSection μ he ψ t ρ hρ β hμ hψ hρψ hm.le).toLinearMap.domainOperator
        T.toLinearMap (sectionChartSobolevToLpSection_injective he ψ t ρ hρ β hμ hψ hρψ
          hm.le)).IsClosed)
    (hTf :
      ((sectionChartSobolevToLpSection μ he ψ t ρ hρ β hμ hψ hρψ hm.le).toLinearMap.domainOperator
        T.toLinearMap (sectionChartSobolevToLpSection_injective he ψ t ρ hρ β hμ hψ hρψ
          hm.le)).IsEquivariant (Φ.lpSectionRepresentation hμG 2) (Ψ.lpSectionRepresentation hμG 2))
    (hTF : (LinearPMap.graphSndIntertwiningMap hTf).toContinuousLinearMap.IsFredholm) :
    ∃ δ > 0, ∀ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯,
      P ∈ sectionClassicalPseudodifferentialOperators m →
      ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' θ hθ β' hμ hφ hθφ :
            sectionChartSobolevSpace he' φ t' θ hθ β' 0 →L[ℂ]
              LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
                (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ β he' φ t' θ hθ β' P m 0 - T‖ < δ →
      ∀ (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
        {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ} (hk : 0 < k)
        (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
        (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
        (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
        {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
        {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
        (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
        (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
        (ha' : ∀ x ξ, ξ ≠ 0 → Function.Bijective (a x ξ))
        (hb' : ∀ y η, η ≠ 0 → Function.Bijective (b y η))
        (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
          IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
        (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
          IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
        (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
          IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
        (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
          IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁)
        (hAG : ∀ g x (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ)
          (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) (g⁻¹ • x)),
          Ψ g x ((HermitianSum.toProd _).symm (sectionUncutExternalProductCotangentSymbol a
            (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) (g⁻¹ • x)
              (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
                (g • · : M₁ × M₂ → M₁ × M₂) (g⁻¹ • x)))
              (HermitianSum.toProd _ w))) =
            (HermitianSum.toProd x).symm (sectionUncutExternalProductCotangentSymbol a
              (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
                (HermitianSum.toProd x (Φ g x w))))
        (hAχG : ∀ g x (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ)
          (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) (g⁻¹ • x)),
          Ψ g x ((HermitianSum.toProd _).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
            (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) (g⁻¹ • x)
              (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
                (g • · : M₁ × M₂ → M₁ × M₂) (g⁻¹ • x)))
              (HermitianSum.toProd _ w))) =
            (HermitianSum.toProd x).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
              (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
                (HermitianSum.toProd x (Φ g x w))))
        {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
        (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
        (hRe : IsSectionClassicalElliptic m R)
        (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
          (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
        (hRA : ∀ x ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R x ζ =
          (HermitianSum.toProd x).symm.toLinearMap ∘ₗ
            sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
              (sectionSymbolAdjoint W₀ W₁ b) x ζ ∘ₗ (HermitianSum.toProd x).toLinearMap),
      (∀ x ζ, ζ ≠ 0 →
        ∀ v : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) x, v ≠ 0 →
        0 < RCLike.re ⟪(HermitianSum.toProd x).symm (sectionUncutExternalProductCotangentSymbol a
          (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
            (HermitianSum.toProd x v)), sectionClassicalPrincipalSymbol m P x ζ v⟫_ℂ) →
      (LinearPMap.graphSndIntertwiningMap hTf).equivariantIndex hTF
          (LinearPMap.continuous_graphSpaceRepresentation_apply hTf
            (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
            (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top))
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le
          Φ Ψ hμG hR hRe hΦ.exists_contMDiffSection_apply_eq hRG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ G (M₁ × M₂) :=
    ContMDiffSMul.contMDiffConstSMul IG
  borelize G
  -- Synthesizing these once, outside the applications below, keeps their elaboration cheap.
  have : MeasurableMul G := inferInstance
  have hsmul := contMDiff_inv_smul (G := G) (M := M₁ × M₂) IG 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞
  have hcE := Φ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) hμG
    (p := 2) ENNReal.ofNat_ne_top fun u ↦
      hΦ.continuous_apply_section hsmul.continuous u.contMDiff.continuous
  -- Move smooth sections of the source by `g⁻¹`.
  choose σ hσΦ using fun g u ↦ hΦ.exists_contMDiffSection_apply_eq g⁻¹ u
  -- `δ` comes from the comparison of Haar averages of norm approximations with `T`, so it depends
  -- on neither `P` nor the symbols nor `R`.
  refine (exists_pos_sectionChartSobolevEquivariantIndex_eq_of_norm_sub_lt (IG := IG) hμ he ψ t ρ
    hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le Φ Ψ hμG hTcl hTf hTF hcE
    (fun _ hs ↦ hΨ.continuous_apply_section hsmul.continuous hs) (σ := σ)
    (fun s ↦ ?_) hσΦ).imp
    fun δ hδ ↦ ⟨hδ.1, fun P hP hPT χ {_ _ _} hk hq₁ hq₂ hq₁pos hq₂pos {_ _} ha hb ha' hb' hE₀ hE₁
      hF₀ hF₁ hAG hAχG {_} hR hRe hRG hRA hPA ↦ ?_⟩
  · simp only [hσΦ]
    exact (hΦ.contMDiff_apply_section hsmul s.contMDiff).comp
      (((contMDiff_inv IG ∞).comp contMDiff_fst).prodMk contMDiff_snd)
  -- The Haar average `Q` of `P` is an equivariant classical operator of order `m`.
  refine
    (exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq
      (haarProb G) (IG := IG)
      (ρ := Diffeomorph.smulMonoidHom 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ G (M₁ × M₂))
      (Φ := fun g x ↦ (Ψ g x).toContinuousLinearMap)
      (Ψ := fun g x ↦
        (Φ.linearIsometryEquiv g x).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      hsmul (IsometricBundleAction.isContMDiff_iff.1 hΨ) hΦ.contMDiffOn_linearIsometryEquiv_symm σ
      (fun g s y ↦ (hσΦ g s _).trans (Φ.linearIsometryEquiv_symm_apply_section g s y).symm)
      Φ Ψ (fun _ _ _ ↦ rfl) hσΦ hP).elim fun Q hQ ↦ ?_
  -- It is elliptic, with the equivariant index of `R`, since `P` is positive relative to `A`;
  -- and it has the equivariant index of `T`, since `P` is close to `T`.
  refine (exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos
    (hμ := hμ) (he := he) (ψ := ψ) (t := t) (ρ := ρ) (hρ := hρ) (β := β) (hψ := hψ) (hρψ := hρψ)
    (he' := he') (φ := φ) (t' := t') (θ := θ) (hθ := hθ) (β' := β') (hφ := hφ) (hθφ := hθφ)
    (hμG := hμG)
    hΦ hΨ σ hσΦ χ hk hq₁ hq₂ hq₁pos hq₂pos hm ha hb ha' hb' hE₀ hE₁ hF₀ hF₁ hAG hAχG (haarProb G)
    hP hPA hQ.1 (fun s x f ↦ (hQ.2.1 s x f).2) hQ.2.2 hR hRe hRG hRA).elim fun hQe hQR ↦ ?_
  exact (hδ.2 P Q hP hPT hQ.1 hQe fun s x f ↦ (hQ.2.1 s x f).2).symm.trans hQR

end Uncut

end TauCeti
