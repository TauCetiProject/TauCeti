/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct

/-!
# The index of the cut-off external product does not depend on the cutoff

Let `M₁` and `M₂` be compact manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, charted on `ℝⁿ¹⁺ⁿ²` by
products of charts (`TauCeti.prodEuclideanChartedSpace`), and let `a(x, ξ) : E₀ → E₁`,
`a'(x, ξ) : E₁ → E₀` on the cotangent bundle of `M₁` and `b(y, η) : F₀ → F₁`, `b'(y, η) : F₁ → F₀`
on that of `M₂` be normalized: `a' a = a a' = s₁` and `b' b = b b' = s₂` at nonzero covectors, for
functions `s₁`, `s₂` positive there. For the principal symbols `σ_P`, `σ_Q` of elliptic operators
of order `1` and their adjoints, normalized as in Atiyah and Singer, `sᵢ` are the squared lengths of
covectors.

The cut-off external product `A_χ(a, a', b, b')` (`TauCeti.sectionExternalProductCotangentSymbol`)
needs a conic cutoff `χ` and functions `q₁`, `q₂` on the two cotangent bundles, vanishing at the
zero covector and positive elsewhere, to form the ratios `qᵢ / (q₁ + q₂)` that it cuts off. Neither
choice changes the index:

* **Cutoff and normalization independence.** Classical pseudodifferential operators `P` and `R` of
  order `m` from `E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁` to `E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁` over `M₁ × M₂` whose principal symbols
  are `A_χ(a, a', b, b')` and `A_χ'(a, a', b, b')`, the second formed with another cutoff `χ'` and
  other functions `q₁'`, `q₂'`, have the same index on every Sobolev scale
  (`TauCeti.index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol`).

The segment between the two principal symbols consists of elliptic symbols
(`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`), so the index is constant
along it (`TauCeti.index_sectionChartSobolevExtension_eq_of_segment`).

## Main results

* `TauCeti.index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol`: the
  index of an operator with principal symbol `A_χ` depends neither on `χ` nor on `q₁`, `q₂`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols), §6, (6.2) (homotopy invariance of the index) and
  §9, pp. 526–530 (the external product of elliptic operators).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold TensorProduct Distributions

namespace TauCeti

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  [T2Space M₁] [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [CompactSpace M₁] [CompactSpace M₂]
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

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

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
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : κ → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁))}
  [∀ i, MemTrivializationAtlas (t i)]
  {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {c : Basis ι ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}
  {e' : ν → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ν → Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁))}
  [∀ j, MemTrivializationAtlas (t' j)]
  {ϑ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hϑ : ∀ j, tsupport (ϑ j) ⊆ (t' j).baseSet}
  {c' : Basis μ ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)}

/-- **The index of the cut-off external product depends neither on the cutoff nor on the
normalization of its ratios.** On compact `M₁` and `M₂`, let `a`, `a'`, `b`, `b'` satisfy
`a' a = a a' = s₁` and `b' b = b b' = s₂` at nonzero covectors, with `s₁`, `s₂` positive there.
Let `χ`, `χ'` be conic cutoffs and `q₁`, `q₂`, `q₁'`, `q₂'` functions on the cotangent bundles that
vanish at the zero covector and are positive elsewhere. If classical pseudodifferential operators
`P` and `R` of order `m` between the direct sums of external tensor products over `M₁ × M₂` have
principal symbols `A_χ(a, a', b, b')`, cut off with `χ`, `q₁`, `q₂`, and `A_χ'(a, a', b, b')`, cut
off with `χ'`, `q₁'`, `q₂'`, then their extensions to `H^s → H^{s - m}` have the same index. -/
theorem index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol
    (χ χ' : ConicCutoff)
    {q₁ q₁' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ q₂' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (hq₁0' : ∀ x, q₁' x 0 = 0) (hq₂0' : ∀ y, q₂' y 0 = 0)
    (hq₁pos' : ∀ x ξ, ξ ≠ 0 → 0 < q₁' x ξ) (hq₂pos' : ∀ y η, η ≠ 0 → 0 < q₂' y η)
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
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (s₂ y η : ℂ) • LinearMap.id) {m : ℝ}
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hPA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m P p ζ =
      sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ)
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      sectionExternalProductCotangentSymbol χ' q₁' q₂' a a' b b' p ζ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hϑφ : ∀ j, ∀ y ∈ tsupport (φ j), ϑ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ c he' φ t' ϑ hϑ c' P s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ c he' φ t' ϑ hϑ c' R s (s - m)).index := by
  refine index_sectionChartSobolevExtension_eq_of_segment hP hR (fun τ hτ p ζ hζ ↦ ?_) hψ hρψ hφ
    hϑφ s
  rw [hPA p ζ hζ, hRA p ζ hζ]
  exact bijective_smul_add_smul_sectionExternalProductCotangentSymbol χ q₁ q₂ χ' q₁' q₂' hq₁0 hq₂0
    hq₁pos hq₂pos hq₁0' hq₂0' hq₁pos' hq₂pos' hs₁ hs₂ ha ha' hb hb' hτ hζ

end TauCeti
