/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Basic
import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.LinearMap
import TauCeti.LinearAlgebra.LinearMap.Segment

/-!
# Segments between cut-off external products of homotopic factors

Let `E₀`, `E₁` be Hermitian vector bundles over a manifold `M₁` and `F₀`, `F₁` Hermitian vector
bundles over a manifold `M₂`. For families `a : E₀ → E₁` and `b : F₀ → F₁` of linear maps on the
cotangent bundles, the cut-off external product with the fibrewise adjoints is the block

`A_χ(a, a†, b, b†) = [[c₁ a ⊗ 1, -c₂ 1 ⊗ b†], [c₂ 1 ⊗ b, c₁ a† ⊗ 1]]`,
`c₁ = χ(q₁ / (q₁ + q₂))`, `c₂ = χ(q₂ / (q₁ + q₂))`,

of `c₁ a` and `c₂ b` (`TauCeti.sectionExternalProductCotangentSymbol_adjoint`). This file shows
that straight-line homotopies of elliptic symbols in the two factors give a straight-line homotopy
of elliptic symbols between the two cut-off external products: if `(1 - τ) a₀ + τ a₁` and
`(1 - τ) b₀ + τ b₁` are bijective at nonzero covectors for `τ ∈ [0, 1]`, then so is

`(1 - τ) A_χ₀(a₀, a₀†, b₀, b₀†) + τ A_χ₁(a₁, a₁†, b₁, b₁†)`

(`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol_adjoint`). The two conic
cutoffs may differ, as may the functions `q₁`, `q₂` their ratios are formed with. This overlaps
with `TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol` without either
containing the other: that theorem allows any entries `a'`, `b'` with `a' a = a a' = s₁` and
`b' b = b b' = s₂` for positive `s₁`, `s₂`, and second factors that are positive multiples of the
first, while here `a' = a†` and `b' = b†` are required, but no normalization is assumed and the
factors may be joined by any segment of elliptic symbols.

The segment is again a block: it is the block of `(1 - τ) c₁ a₀ + τ c₁' a₁` and
`(1 - τ) c₂ b₀ + τ c₂' b₁`. These have nonnegative coefficients, and at a nonzero covector one of
the two is a nonzero combination, since one cutoff of each pair is `1`. A nonzero combination with
nonnegative coefficients is a positive multiple of a point of the segment between the two factors
(`LinearMap.bijective_smul_smul_add_smul_smul_of_forall_mem_Icc`), so it is bijective, and a block
with one bijective factor is bijective.

## Main results

* `TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol_adjoint`: the segment
  between two cut-off external products is bijective at nonzero covectors when the segments
  between the factors are.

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

/-! ### The segment between two cut-off external products -/

attribute [local instance] prodEuclideanChartedSpace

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

/-- At a nonzero covector `ζ = (ξ, η)`, one of the two conic cutoffs is `1`, and the corresponding
component of `ζ` is nonzero. -/
private theorem conicCutoff_eq_one_and_ne_zero_or [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] (χ : ConicCutoff)
    {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ)
    (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) = 1 ∧
      prodCotangentFst p ζ ≠ 0) ∨
    (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) = 1 ∧
      prodCotangentSnd p ζ ≠ 0) := by
  have h1 : χ 1 = 1 := χ.apply_eq_one_of_one_div_two_le (by norm_num)
  rcases eq_or_ne (prodCotangentFst p ζ) 0 with hξ | hξ
  · have hη : prodCotangentSnd p ζ ≠ 0 := fun h ↦
      hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 ⟨hξ, h⟩)
    exact .inr ⟨by rw [hξ, hq₁0, zero_add, div_self (hq₂pos _ _ hη).ne', h1], hη⟩
  · rcases eq_or_ne (prodCotangentSnd p ζ) 0 with hη | hη
    · exact .inl ⟨by rw [hη, hq₂0, add_zero, div_self (hq₁pos _ _ hξ).ne', h1], hξ⟩
    · exact (χ.apply_div_add_eq_one_or (add_pos (hq₁pos _ _ hξ) (hq₂pos _ _ hη)).ne').imp
        (⟨·, hξ⟩) (⟨·, hη⟩)

/-- **Straight-line homotopies of elliptic factors give a straight-line homotopy of elliptic
symbols between the cut-off external products.** Let `E₀`, `E₁`, `F₀`, `F₁` be Hermitian, and let
`q₁`, `q₂` and `q₁'`, `q₂'` vanish at the zero covector and be positive at nonzero covectors. If
all points `(1 - τ) a₀ + τ a₁` and `(1 - τ) b₀ + τ b₁`, `τ ∈ [0, 1]`, are bijective at nonzero
covectors, then so is every point

`(1 - τ) A_χ(a₀, a₀†, b₀, b₀†) + τ A_χ'(a₁, a₁†, b₁, b₁†)`

of the segment between the two cut-off external products, where the cutoffs of `A_χ` are read with
`q₁`, `q₂` and those of `A_χ'` with `q₁'`, `q₂'`. The factors need not be normalized; for entries
`a'`, `b'` other than the adjoints, normalized by `a' a = a a' = s₁` and `b' b = b b' = s₂`, and
positive multiples of the factors, see
`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`. -/
theorem bijective_smul_add_smul_sectionExternalProductCotangentSymbol_adjoint
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (χ χ' : ConicCutoff)
    {q₁ q₁' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ q₂' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (hq₁'0 : ∀ x, q₁' x 0 = 0) (hq₂'0 : ∀ y, q₂' y 0 = 0)
    (hq₁'pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁' x ξ) (hq₂'pos : ∀ y η, η ≠ 0 → 0 < q₂' y η)
    {a₀ a₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b₀ b₁ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Bijective ((1 - τ : ℂ) • a₀ x ξ + (τ : ℂ) • a₁ x ξ))
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y η, η ≠ 0 →
      Bijective ((1 - τ : ℂ) • b₀ y η + (τ : ℂ) • b₁ y η))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Bijective ((1 - τ : ℂ) • sectionExternalProductCotangentSymbol χ q₁ q₂ a₀
        (sectionSymbolAdjoint V₀ V₁ a₀) b₀ (sectionSymbolAdjoint W₀ W₁ b₀) p ζ +
      (τ : ℂ) • sectionExternalProductCotangentSymbol χ' q₁' q₂' a₁
        (sectionSymbolAdjoint V₀ V₁ a₁) b₁ (sectionSymbolAdjoint W₀ W₁ b₁) p ζ) := by
  have := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
  have := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
  have := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
  have := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
  have hk := conicCutoff_eq_one_and_ne_zero_or χ hq₁0 hq₂0 hq₁pos hq₂pos hζ
  have hl := conicCutoff_eq_one_and_ne_zero_or χ' hq₁'0 hq₂'0 hq₁'pos hq₂'pos hζ
  rw [sectionExternalProductCotangentSymbol_adjoint, sectionExternalProductCotangentSymbol_adjoint]
  set ξ := prodCotangentFst p ζ
  set η := prodCotangentSnd p ζ
  set k₁ := χ (q₁ p.1 ξ / (q₁ p.1 ξ + q₂ p.2 η))
  set k₂ := χ (q₂ p.2 η / (q₁ p.1 ξ + q₂ p.2 η))
  set l₁ := χ' (q₁' p.1 ξ / (q₁' p.1 ξ + q₂' p.2 η))
  set l₂ := χ' (q₂' p.2 η / (q₁' p.1 ξ + q₂' p.2 η))
  have hk₁ : 0 ≤ k₁ := χ.nonneg _
  have hk₂ : 0 ≤ k₂ := χ.nonneg _
  have hl₁ : 0 ≤ l₁ := χ'.nonneg _
  have hl₂ : 0 ≤ l₂ := χ'.nonneg _
  obtain ⟨hτ₀, hτ₁⟩ := hτ
  -- One of the two factors `(1 - τ) kᵢ (·)₀ + τ lᵢ (·)₁` has a positive coefficient, and is
  -- evaluated at a nonzero covector.
  have hpos : (0 < (1 - τ) * k₁ + τ * l₁ ∧ ξ ≠ 0) ∨ (0 < (1 - τ) * k₂ + τ * l₂ ∧ η ≠ 0) := by
    rcases hτ₁.eq_or_lt with rfl | hτ₁'
    · exact hl.imp (fun h ↦ ⟨by simp [h.1], h.2⟩) fun h ↦ ⟨by simp [h.1], h.2⟩
    · exact hk.imp
        (fun h ↦ ⟨by rw [h.1]; linarith [mul_nonneg hτ₀ hl₁], h.2⟩)
        fun h ↦ ⟨by rw [h.1]; linarith [mul_nonneg hτ₀ hl₂], h.2⟩
  -- The external product block of these two factors, one of which is bijective, is the segment.
  have hB : Bijective ((((1 - τ : ℂ) • (k₁ : ℂ) • a₀ p.1 ξ + (τ : ℂ) • (l₁ : ℂ) • a₁ p.1 ξ).rTensor
        (F₀ p.2)).coprod (-(LinearMap.adjoint ((1 - τ : ℂ) • (k₂ : ℂ) • b₀ p.2 η +
          (τ : ℂ) • (l₂ : ℂ) • b₁ p.2 η)).lTensor (E₁ p.1)) |>.prod
      ((((1 - τ : ℂ) • (k₂ : ℂ) • b₀ p.2 η + (τ : ℂ) • (l₂ : ℂ) • b₁ p.2 η).lTensor
        (E₀ p.1)).coprod ((LinearMap.adjoint ((1 - τ : ℂ) • (k₁ : ℂ) • a₀ p.1 ξ +
          (τ : ℂ) • (l₁ : ℂ) • a₁ p.1 ξ)).rTensor (F₁ p.2)))) := by
    rcases hpos with ⟨h, hξ⟩ | ⟨h, hη⟩
    · exact LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left
        (LinearMap.bijective_smul_smul_add_smul_smul_of_forall_mem_Icc (fun σ hσ ↦ ha σ hσ _ _ hξ)
          ⟨hτ₀, hτ₁⟩ hk₁ hl₁ h) _
    · exact LinearMap.bijective_prod_coprod_rTensor_lTensor_of_right _
        (LinearMap.bijective_smul_smul_add_smul_smul_of_forall_mem_Icc (fun σ hσ ↦ hb σ hσ _ _ hη)
          ⟨hτ₀, hτ₁⟩ hk₂ hl₂ h)
  have key := LinearMap.smul_add_smul_prod_coprod_rTensor_lTensor (𝕜 := ℂ) (1 - τ) τ
    ((k₁ : ℂ) • a₀ p.1 ξ) ((l₁ : ℂ) • a₁ p.1 ξ) ((k₂ : ℂ) • b₀ p.2 η) ((l₂ : ℂ) • b₁ p.2 η)
  -- The real coefficients of the general lemma are cast to `ℂ` through `RCLike.ofReal`.
  rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub, Complex.ofReal_one] at key
  rw [← key] at hB
  exact hB

end TauCeti
