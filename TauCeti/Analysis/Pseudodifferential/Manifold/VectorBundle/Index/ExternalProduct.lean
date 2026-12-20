/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct

/-!
# The index of a quantization of the cut-off external product does not depend on the cutoff

Let `M₁` and `M₂` be compact manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, with `M₁ × M₂` charted on
`ℝⁿ¹⁺ⁿ²` by products of charts (`TauCeti.prodEuclideanChartedSpace`), and let `E₀`, `E₁` be
complex vector bundles over `M₁` and `F₀`, `F₁` complex vector bundles over `M₂`. For symbols
`a : E₀ → E₁`, `a' : E₁ → E₀` on `M₁` and `b : F₀ → F₁`, `b' : F₁ → F₀` on `M₂`, normalized by
`a' a = a a' = q₁` and `b' b = b b' = q₂` at nonzero covectors, and a conic cutoff `χ`, the
cut-off external product `A_χ` (`TauCeti.sectionExternalProductCotangentSymbol`) is the principal
symbol of an elliptic classical pseudodifferential operator of order `m` from
`Γ(E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁)` to `Γ(E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁)`
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol`).
The cutoff `χ` is an auxiliary choice made to smooth the uncut external product block of
Atiyah and Singer along the separate zero axes, so the index of such an operator should not see
it. This file proves that it does not.

For two conic cutoffs `χ₀` and `χ₁`, the convex combinations `(1 - τ) χ₀ + τ χ₁` are conic
cutoffs again (`TauCeti.ConicCutoff.lineMap`), and `A_χ` is affine in `χ`
(`TauCeti.sectionExternalProductCotangentSymbol_conicCutoffLineMap`). So the straight line from
`A_{χ₀}` to `A_{χ₁}` consists of cut-off external products, which are bijective at nonzero
covectors (`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`), and the index
is constant along such a segment of elliptic symbols
(`TauCeti.index_sectionChartSobolevExtension_eq_of_segment`).

## Main results

* `TauCeti.index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol`: two
  classical operators of order `m` on `M₁ × M₂` whose principal symbols are the cut-off external
  products of the same normalized factors for two conic cutoffs have the same index on
  `H^s → H^{s - m}`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols), §6 (homotopy invariance of the index) and §9,
  pp. 526–530 (the external product of elliptic operators).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Distributions

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [T2Space M₁] [CompactSpace M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  [T2Space M₂] [CompactSpace M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
  [IsManifold 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)]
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
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : κ → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {β : Module.Basis ι ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}
  {e' : ν → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ν → Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁))}
  [∀ j, MemTrivializationAtlas (t' j)]
  {θ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hθ : ∀ j, tsupport (θ j) ⊆ (t' j).baseSet}
  {β' : Module.Basis μ ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)}

/-- **The index of a quantization of the cut-off external product does not depend on the
cutoff.** On compact `M₁` and `M₂`, let `q₁`, `q₂` vanish at the zero covector and be positive at
nonzero covectors, and let `a`, `a'`, `b`, `b'` satisfy `a' a = a a' = q₁` and `b' b = b b' = q₂`
at nonzero covectors. If `P` and `R` are classical pseudodifferential operators of order `m` from
`Γ(E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁)` to `Γ(E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁)` over `M₁ × M₂` whose principal symbols are
the cut-off external products `A_{χ₀}` and `A_{χ₁}` for two conic cutoffs `χ₀` and `χ₁`, then their
extensions `H^s → H^{s - m}` have the same index. -/
theorem index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol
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
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id) {m : ℝ}
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hPA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m P p ζ =
      sectionExternalProductCotangentSymbol χ₀ q₁ q₂ a a' b b' p ζ)
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      sectionExternalProductCotangentSymbol χ₁ q₁ q₂ a a' b b' p ζ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hθφ : ∀ j, ∀ y ∈ tsupport (φ j), θ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ β he' φ t' θ hθ β' P s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ β he' φ t' θ hθ β' R s (s - m)).index :=
  index_sectionChartSobolevExtension_eq_of_segment hP hR (fun τ hτ p ζ hζ ↦ by
    rw [hPA p ζ hζ, hRA p ζ hζ]
    exact bijective_smul_add_smul_sectionExternalProductCotangentSymbol q₁ q₂ χ₀ χ₁ hq₁0 hq₂0
      hq₁pos hq₂pos ha ha' hb hb' hτ hζ) hψ hρψ hφ hθφ s

end TauCeti
