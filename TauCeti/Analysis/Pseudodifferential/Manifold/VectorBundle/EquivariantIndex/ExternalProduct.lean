/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum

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
`a' a = a a' = q₁` and `b' b = b b' = q₂` at nonzero covectors, and a conic cutoff `χ`, the cut-off
external product `A_χ` (`TauCeti.sectionExternalProductCotangentSymbol`) is a symbol from the even
to the odd bundle, read on the fibres of the orthogonal sums through their identifications with
products (`TauCeti.HermitianSum.toProd`).

Let a compact group `G` act on `M₁ × M₂`, preserving a measure with a smooth positive density, and
on the even and odd bundles by fibrewise linear isometries, and let `P : Γ(even) → Γ(odd)` be an
equivariant classical pseudodifferential operator of order `m ≥ 0` with principal symbol `A_χ`. Its
equivariant index `[ker P] - [coker P]` (`TauCeti.sectionChartSobolevEquivariantIndex`) is defined,
since `P` is elliptic
(`TauCeti.isSectionClassicalElliptic_of_sectionExternalProductCotangentSymbol`).
This file proves that it does not depend on the auxiliary cutoff `χ`, the equivariant form of
`TauCeti.index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol`: for two
conic cutoffs `χ₀` and `χ₁`, the straight line from `A_{χ₀}` to `A_{χ₁}` consists of cut-off
external products (`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`), and
the equivariant index is constant along such a segment of elliptic symbols
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_segment`).

## Main results

* `TauCeti.isSectionClassicalElliptic_of_sectionExternalProductCotangentSymbol`:
  an operator between the orthogonal sums whose principal symbol is a cut-off external product of
  normalized factors is elliptic.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol`: two
  equivariant classical operators of order `m ≥ 0` on `M₁ × M₂` whose principal symbols are the
  cut-off external products of the same normalized factors for two conic cutoffs have the same
  equivariant index.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols), §6 (homotopy invariance of the equivariant index)
  and §9, pp. 526–530 (the external product of elliptic operators).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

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

/-! ### Ellipticity -/

/-- **An operator with the cut-off external product as principal symbol is elliptic.** Let `q₁`,
`q₂` vanish at the zero covector and be positive at nonzero covectors, and let `a`, `a'`, `b`, `b'`
satisfy `a' a = a a' = q₁` and `b' b = b b' = q₂` at nonzero covectors. A classical
pseudodifferential operator `P` of order `m` from `Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁)` to `Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`,
with the orthogonal sums of the metrics, whose principal symbol is the cut-off external product
`A_χ(a, a', b, b')`, read on the fibres through `TauCeti.HermitianSum.toProd`, is elliptic. -/
theorem isSectionClassicalElliptic_of_sectionExternalProductCotangentSymbol
    (χ : ConicCutoff)
    {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id) {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hPA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m P p ζ =
      (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ ∘ₗ
          (HermitianSum.toProd p).toLinearMap) :
    IsSectionClassicalElliptic m P := by
  refine isSectionClassicalElliptic_iff.2 fun p ↦ isSectionClassicalEllipticAt_iff.2 fun ζ hζ ↦ ?_
  rw [hPA p ζ hζ, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap]
  exact (HermitianSum.toProd p).symm.bijective.comp
    ((bijective_sectionExternalProductCotangentSymbol χ q₁ q₂ hq₁0 hq₂0 hq₁pos hq₂pos ha ha' hb
      hb' hζ).comp (HermitianSum.toProd p).bijective)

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
the cutoff.** On compact `M₁` and `M₂`, let `q₁`, `q₂` vanish at the zero covector and be positive
at nonzero covectors, and let `a`, `a'`, `b`, `b'` satisfy `a' a = a a' = q₁` and
`b' b = b b' = q₂` at nonzero covectors. Let a compact group `G` act on `M₁ × M₂`, preserving `μ`,
and on `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`, with the orthogonal sums of the metrics, by
fibrewise linear isometries with strongly continuous representations on the `L²` sections. If `P`
and `R` are equivariant classical pseudodifferential operators of order `m ≥ 0` between these
bundles whose principal symbols are the cut-off external products `A_{χ₀}` and `A_{χ₁}` for two
conic cutoffs `χ₀` and `χ₁`, then `P` and `R` have the same equivariant index. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol
    (χ₀ χ₁ : ConicCutoff)
    {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id) {m : ℝ} (hm : 0 ≤ m)
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hPA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m P p ζ =
      (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ₀ q₁ q₂ a a' b b' p ζ ∘ₗ
          (HermitianSum.toProd p).toLinearMap)
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ₁ q₁ q₂ a a' b b' p ζ ∘ₗ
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
        hP (isSectionClassicalElliptic_of_sectionExternalProductCotangentSymbol
          χ₀ hq₁0 hq₂0 hq₁pos hq₂pos ha ha' hb hb' hPA) hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm Φ Ψ
        hμG hR (isSectionClassicalElliptic_of_sectionExternalProductCotangentSymbol
          χ₁ hq₁0 hq₂0 hq₁pos hq₂pos ha ha' hb hb' hRA) hΦ hRG hcE hcF := by
  refine sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β'
    hφ hθφ hm Φ Ψ hμG hP _ hR _ hΦ hPG hRG hcE hcF fun τ hτ p ζ hζ ↦ ?_
  -- The segment between the two symbols is the segment between `A_{χ₀}` and `A_{χ₁}`, read
  -- through the identifications of the fibres with products.
  rw [hPA p ζ hζ, hRA p ζ hζ]
  have h := (HermitianSum.toProd (𝕜 := ℂ) (E₁ := ExternalTensor ℂ E₁ F₀)
    (E₂ := ExternalTensor ℂ E₀ F₁) p).symm.bijective.comp
    ((bijective_smul_add_smul_sectionExternalProductCotangentSymbol q₁ q₂ χ₀ χ₁ hq₁0 hq₂0 hq₁pos
      hq₂pos ha ha' hb hb' hτ hζ).comp
        (HermitianSum.toProd (𝕜 := ℂ) (E₁ := ExternalTensor ℂ E₀ F₀)
          (E₂ := ExternalTensor ℂ E₁ F₁) p).bijective)
  convert h using 1
  funext w
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Function.comp_apply, map_add, map_smul]

end TauCeti
