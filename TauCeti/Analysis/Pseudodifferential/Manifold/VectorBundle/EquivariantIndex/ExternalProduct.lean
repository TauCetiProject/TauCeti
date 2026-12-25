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
quantizations of `A_χ`. For Hermitian factors, `a' = a†` and `b' = b†` with `a`, `b` smooth,
homogeneous of a positive degree `m` and bijective at nonzero covectors, let `A` be the uncut
external product (`TauCeti.sectionUncutExternalProductCotangentSymbol`), which need not be smooth.
If a classical operator `P`, not necessarily equivariant, has principal symbol positive relative to
`A`, then every equivariant average `Q` of `P`, such as its Haar average, is elliptic and has the
equivariant index of an equivariant elliptic operator `R` with principal symbol `A_χ`, provided `A`
and `A_χ` are invariant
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
For every cut-off external product `A_χ` of invariant normalized symbols and every classical
operator `P` within `δ` of `T` in the operator norm `H^m → L²` whose principal symbol is positive
relative to the uncut `A`, the equivariant index of `T` is that of every equivariant elliptic
operator `R` with principal symbol `A_χ`; this is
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
  the equivariant index of a quantization of `A_χ(a, a†, b, b†)` is invariant under straight-line
  homotopies of elliptic symbols in `a` and `b`.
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

attribute [local instance] prodEuclideanChartedSpace

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
  [IsManifold 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)]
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
principal symbols `A_{χ₀}(a₀, a₀†, b₀, b₀†)`, with cutoffs read with `q₁`, `q₂`, and
`A_{χ₁}(a₁, a₁†, b₁, b₁†)`, with cutoffs read with `q₁'`, `q₂'`, then `P` and `R` have the same
equivariant index. -/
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
      Function.Bijective ((1 - τ : ℂ) • b₀ y η + (τ : ℂ) • b₁ y η)) {m : ℝ} (hm : 0 ≤ m)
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
        hμG hR hRe hΦ hRG hcE hcF := by
  refine sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β'
    hφ hθφ hm Φ Ψ hμG hP hPe hR hRe hΦ hPG hRG hcE hcF fun τ hτ p ζ hζ ↦ ?_
  rw [hPA p ζ hζ, hRA p ζ hζ]
  exact bijective_smul_add_smul_toProd_symm_comp_comp_toProd
    (bijective_smul_add_smul_sectionExternalProductCotangentSymbol_adjoint χ₀ χ₁ hq₁0 hq₂0 hq₁pos
      hq₂pos hq₁'0 hq₂'0 hq₁'pos hq₂'pos ha hb hτ hζ)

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
    hq₁0 hq₂0 hq₁pos hq₂pos hq₁'0 hq₂'0 hq₁'pos hq₂'pos
    (fun τ hτ x ξ hξ ↦ by
      rw [ha₀ x ξ hξ, ha₁ x ξ hξ]
      exact bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor hξ (ha x ξ hξ) (hr₁ x ξ hξ)
        (hw₁ x ξ hξ) hτ)
    (fun τ hτ y η hη ↦ by
      rw [hb₀ y η hη, hb₁ y η hη]
      exact bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor hη (hb y η hη) (hr₂ y η hη)
        (hw₂ y η hη) hτ)
    hm hP hPe hR hRe hPA hRA hΦ hPG hRG hcE hcF

/-! ### Comparison through the uncut external product

An operator need not have the cut-off external product `A_χ` as principal symbol to be compared
with its quantizations: positivity relative to the uncut external product `A` suffices, through the
straight homotopy from `A` to `A_χ` (`TauCeti.sectionExternalProductCotangentHomotopy`). This is the
form in which classical approximations of the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q`, whose
principal symbol is `A`, are compared with the quantized `A_χ`. -/

section Uncut

variable [NeZero (n₁ + n₂)] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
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
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G]
  {α : G →* ((M₁ × M₂) ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), 𝓘(ℝ, CoordinateSpace (n₁ + n₂))⟯
    (M₁ × M₂))}
  {κF : ∀ (g : G) (x : M₁ × M₂),
    HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) ((α g).symm x) →L[ℂ]
      HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) x}
  {κE : ∀ (g : G) (y : M₁ × M₂),
    HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) y →L[ℂ]
      HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) ((α g).symm y)}

/-- **Operators positive relative to the uncut external product have the equivariant index of the
quantized cut-off external product.** On compact `M₁` and `M₂`, let `q₁`, `q₂` be smooth
positively homogeneous functions of a common degree `k > 0` on their cotangent bundles, positive
at nonzero covectors, let the Hermitian metrics of `E₀`, `E₁`, `F₀`, `F₁` be smooth, and let `a`
and `b` be smooth homogeneous symbols of a positive degree `m`, bijective at nonzero covectors.
Let a compact Lie group `G` act on `M₁ × M₂`, preserving `μ`, through diffeomorphisms `α g` with
`(α g)⁻¹ p = g⁻¹ • p`, and on `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` by fibrewise linear
isometries `Φ`, `Ψ`, read through fibre maps `κE`, `κF` as in
`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral`. Suppose
that the uncut external product `A = A(a, a†, b, b†)` and the cut-off external product
`A_χ = A_χ(a, a†, b, b†)` are invariant, as they are for products of equivariant symbols under
products of actions, by
`TauCeti.prodMap_sectionUncutExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`
and `TauCeti.prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`.

Let `P` be a classical pseudodifferential operator of order `m` from `Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁)` to
`Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`, not necessarily equivariant, whose principal symbol is positive relative
to `A`: `0 < re ⟪A(p, ζ) v, σ_m(P)(p, ζ) v⟫` for every nonzero covector `ζ` and every `v ≠ 0`. Let
`Q` be an equivariant classical operator of order `m` which is an average of `P` for a probability
measure `ν` on `G`, such as its Haar average. If `R` is an equivariant elliptic classical operator
of order `m` whose principal symbol is `A_χ`, then `Q` is elliptic and has the equivariant index of
`R`. -/
theorem exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂))) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞
      fun p : G × (M₁ × M₂) ↦ (α p.1).symm p.2)
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
    (hκF : ∀ (T : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))))
      [MemTrivializationAtlas T]
      (T' : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))))
      [MemTrivializationAtlas T'] (w : ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))
          𝓘(ℝ, ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁) ∞
          (fun p : G × (M₁ × M₂) ↦ T'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (T.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ T'.baseSet ∧ (α p.1).symm p.2 ∈ T.baseSet})
    (hκE : ∀ (T : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))))
      [MemTrivializationAtlas T]
      (T' : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))))
      [MemTrivializationAtlas T'] (w : ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))
          𝓘(ℝ, ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁) ∞
          (fun p : G × (M₁ × M₂) ↦ T'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (T.symmL ℂ p.2 w)))
          {p | p.2 ∈ T.baseSet ∧ (α p.1).symm p.2 ∈ T'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯,
        ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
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
      (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) x),
      κF g x ((HermitianSum.toProd _).symm (sectionUncutExternalProductCotangentSymbol a
        (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) ((α g).symm x)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (α g)
            ((α g).symm x)))
          (HermitianSum.toProd _ (κE g x w)))) =
        (HermitianSum.toProd x).symm (sectionUncutExternalProductCotangentSymbol a
          (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
            (HermitianSum.toProd x w)))
    (hAχG : ∀ g x (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ)
      (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) x),
      κF g x ((HermitianSum.toProd _).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
        (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) ((α g).symm x)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (α g)
            ((α g).symm x)))
          (HermitianSum.toProd _ (κE g x w)))) =
        (HermitianSum.toProd x).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
          (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
            (HermitianSum.toProd x w)))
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
          Ψ hμG hQ hQe hΦ hQG hcE hcF =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le Φ
          Ψ hμG hR hRe hΦ hRG hcE hcF := by
  have haA := sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols ha hE₀ hE₁
  have hbA := sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols hb hF₀ hF₁
  -- The homotopy from `A` to `A_χ`, read on the fibres of the orthogonal sums.
  set H := fun τ (x : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ) ↦
    (HermitianSum.toProd x).symm.toLinearMap ∘ₗ
      sectionExternalProductCotangentHomotopy χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) τ x ζ ∘ₗ (HermitianSum.toProd x).toLinearMap with hH
  have hHb (τ : ℝ) (_ : τ ∈ Set.Icc (0 : ℝ) 1) (x : M₁ × M₂)
      (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ) (hζ : ζ ≠ 0) :
      Function.Bijective (H τ x ζ) :=
    (HermitianSum.toProd x).symm.bijective.comp
      ((bijective_sectionExternalProductCotangentHomotopy_adjoint χ q₁ q₂ a b
        (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x))
        (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y))
        hq₁pos hq₂pos ha' hb' τ hζ).comp (HermitianSum.toProd x).bijective)
  refine exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral hμ he ψ t ρ hρ
    β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le Φ Ψ hμG hα hαG hκF hκE σ hσ hκFΨ hσΦ hΦ hcE hcF
    (H := H) ?_ ?_ hHb ?_ hR hRe hRG ν hP ?_ hQ hQP hQG ?_
  · -- Continuity: the trivializations of the orthogonal sums are those of the direct sums.
    intro T _ ψ₀ hψ₀ v T' _ θ₀ hθ₀ ℓ e₀ he₀
    let T₁ : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
          (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)) := T
    let T₁' : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
          (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁)) := T'
    have : MemTrivializationAtlas T₁ := ‹MemTrivializationAtlas T›
    have : MemTrivializationAtlas T₁' := ‹MemTrivializationAtlas T'›
    -- `HermitianSum.toProd` is the identity on fibres, so `H` reads as the homotopy itself.
    simp only [hH, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, HermitianSum.toProd_apply,
      HermitianSum.toProd_symm_apply]
    exact (continuousOn_chartCotangentSymbol_sectionExternalProductCotangentHomotopy χ hk hq₁ hq₂
      hq₁pos hq₂pos hm ha haA hb hbA T₁ ψ₀ hψ₀ v T₁' θ₀ hθ₀ ℓ he₀).mono
      (Set.prod_mono (Set.subset_univ _) subset_rfl)
  -- Homogeneity.
  · exact fun τ _ x ζ r hr ↦ by simp only [hH, LinearMap.smul_comp, LinearMap.comp_smul,
      sectionExternalProductCotangentHomotopy_smul χ hq₁ hq₂ ha haA hb hbA τ x ζ hr]
  · -- Invariance: the homotopy is a combination of the invariant ends.
    intro τ _ g x ζ w
    simp only [hH, sectionExternalProductCotangentHomotopy_def, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_add, map_smul,
      hAG, hAχG]
  -- At the start, positivity relative to `A`.
  · exact fun x ζ hζ v hv ↦ by simpa [hH] using hPA x ζ hζ v hv
  · -- At the end, `σ_m(R) = A_χ` is positive relative to itself.
    intro x ζ hζ v hv
    have h1 : H 1 x ζ = (HermitianSum.toProd x).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) x ζ ∘ₗ (HermitianSum.toProd x).toLinearMap := by
      simp [hH]
    rw [hRA x ζ hζ, ← h1]
    exact re_inner_self_pos.2 fun h ↦
      hv ((hHb 1 (Set.right_mem_Icc.2 zero_le_one) x ζ hζ).1 (h.trans (map_zero _).symm))

/-- **Norm approximations positive relative to the uncut external product compute the equivariant
index through the quantized cut-off external product.** In the setting of
`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos`, with `G` acting by
diffeomorphisms `α g` and fibre maps `κE`, `κF` jointly smooth in `g` and the point, and moving
smooth sections by `σ g` jointly smoothly, let
`T : H^m(M₁ × M₂; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁, μ)` be a bounded operator such that the
partial operator `[x] ↦ T x` in `L²`, with domain the image of `H^m`, is closed, commutes with the
actions of `G` and is Fredholm on its graph space. It need not be pseudodifferential; it has an
equivariant index `[ker] - [coker]`, read on its graph space
(`ContIntertwiningMap.equivariantIndex`).

Then there is a `δ > 0`, depending only on `T` and the action of `G`, with the following property.
Suppose one classical pseudodifferential operator `P` of order `m`, not necessarily equivariant,
has extension `H^m → H⁰ = L²` within `δ` of `T` in operator norm. Let `A_χ = A_χ(a, a†, b, b†)` be
a cut-off external product of normalized invariant symbols as in
`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos`, let `R` be an
equivariant elliptic classical operator of order `m` with principal symbol `A_χ`, and suppose the
principal symbol of `P` is positive relative to the uncut external product `A = A(a, a†, b, b†)`:
`0 < re ⟪A(p, ζ) v, σ_m(P)(p, ζ) v⟫` for every nonzero covector `ζ` and every `v ≠ 0`. Then the
equivariant index of `T` is that of `R`.

For the even-to-odd block `D⁺` of `D_P ⊗ 1 + Γ ⊗ D_Q`, read on `H¹(M₁ × M₂)` and approximated by
classical operators `D_ε⁺`, this compares `D⁺` with the equivariant quantization of `A_χ`. -/
theorem exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos
    [MeasurableSpace G] [BorelSpace G]
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂))) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞
      fun p : G × (M₁ × M₂) ↦ (α p.1).symm p.2)
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
    (hκF : ∀ (T : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))))
      [MemTrivializationAtlas T]
      (T' : Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))))
      [MemTrivializationAtlas T'] (w : ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))
          𝓘(ℝ, ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁) ∞
          (fun p : G × (M₁ × M₂) ↦ T'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (T.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ T'.baseSet ∧ (α p.1).symm p.2 ∈ T.baseSet})
    (hκE : ∀ (T : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))))
      [MemTrivializationAtlas T]
      (T' : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))))
      [MemTrivializationAtlas T'] (w : ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))
          𝓘(ℝ, ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁) ∞
          (fun p : G × (M₁ × M₂) ↦ T'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (T.symmL ℂ p.2 w)))
          {p | p.2 ∈ T.baseSet ∧ (α p.1).symm p.2 ∈ T'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    (hσs : ∀ s, ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))
      (𝓘(ℝ, CoordinateSpace (n₁ + n₂)).prod
        𝓘(ℝ, ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)) ∞
      fun z : G × (M₁ × M₂) ↦
        TotalSpace.mk' (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁) z.2 (σ z.1 s z.2))
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcont : ∀ s : ∀ x, HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) x,
      Continuous (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        x (s x)) →
      Continuous fun q : G × (M₁ × M₂) ↦
        TotalSpace.mk' (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁) q.2
          (Ψ q.1 q.2 (s (q.1⁻¹ • q.2))))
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
          (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) x),
          κF g x ((HermitianSum.toProd _).symm (sectionUncutExternalProductCotangentSymbol a
            (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) ((α g).symm x)
              (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (α g)
                ((α g).symm x)))
              (HermitianSum.toProd _ (κE g x w)))) =
            (HermitianSum.toProd x).symm (sectionUncutExternalProductCotangentSymbol a
              (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
                (HermitianSum.toProd x w)))
        (hAχG : ∀ g x (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ)
          (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) x),
          κF g x ((HermitianSum.toProd _).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
            (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) ((α g).symm x)
              (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (α g)
                ((α g).symm x)))
              (HermitianSum.toProd _ (κE g x w)))) =
            (HermitianSum.toProd x).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
              (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) x ζ
                (HermitianSum.toProd x w)))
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
          (LinearPMap.continuous_graphSpaceRepresentation_apply hTf hcE
            (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) hμG
              ENNReal.ofNat_ne_top hcont))
          (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) hμG
            ENNReal.ofNat_ne_top hcont) =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le
          Φ Ψ hμG hR hRe (fun g u ↦ ⟨σ g⁻¹ u, fun y ↦ by rw [hσΦ, inv_inv g]⟩) hRG hcE
          (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) hμG
            ENNReal.ofNat_ne_top hcont) := by
  -- Synthesizing these once, outside the applications below, keeps their elaboration cheap.
  have : MeasurableMul G := inferInstance
  have hcF := Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) hμG
    (p := 2) ENNReal.ofNat_ne_top hcont
  -- `δ` comes from the comparison of Haar averages of norm approximations with `T`, so it depends
  -- on neither `P` nor the symbols nor `R`.
  refine (exists_pos_sectionChartSobolevEquivariantIndex_eq_of_norm_sub_lt hμ he ψ t ρ hρ β hψ hρψ
    he' φ t' θ hθ β' hφ hθφ hm.le Φ Ψ hμG hTcl hTf hTF hcE hcont hσs hσΦ).imp
    fun δ hδ ↦ ⟨hδ.1, fun P hP hPT χ {_ _ _} hk hq₁ hq₂ hq₁pos hq₂pos {_ _} ha hb ha' hb' hE₀ hE₁
      hF₀ hF₁ hAG hAχG {_} hR hRe hRG hRA hPA ↦ ?_⟩
  -- The Haar average `Q` of `P` is an equivariant classical operator of order `m`.
  refine
    (exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq
      (haarProb G) hα hκF hκE σ hσ Φ Ψ hκFΨ hσΦ hP).elim fun Q hQ ↦ ?_
  -- It is elliptic, with the equivariant index of `R`, since `P` is positive relative to `A`;
  -- and it has the equivariant index of `T`, since `P` is close to `T`.
  refine (exists_sectionChartSobolevEquivariantIndex_eq_of_re_inner_uncut_pos
    (hμ := hμ) (he := he) (ψ := ψ) (t := t) (ρ := ρ) (hρ := hρ) (β := β) (hψ := hψ) (hρψ := hρψ)
    (he' := he') (φ := φ) (t' := t') (θ := θ) (hθ := hθ) (β' := β') (hφ := hφ) (hθφ := hθφ)
    hα hαG hκF hκE σ hσ hκFΨ hσΦ (fun g u ↦ ⟨σ g⁻¹ u, fun y ↦ by rw [hσΦ, inv_inv g]⟩) hcE hcF
    χ hk hq₁ hq₂ hq₁pos hq₂pos hm ha hb ha' hb' hE₀ hE₁ hF₀ hF₁ hAG hAχG (haarProb G) hP hPA
    hQ.1 (fun s x f ↦ (hQ.2.1 s x f).2) hQ.2.2 hR hRe hRG hRA).elim fun hQe hQR ↦ ?_
  exact (hδ.2 P Q hP hPT hQ.1 hQe fun s x f ↦ (hQ.2.1 s x f).2).symm.trans hQR

end Uncut

end TauCeti
