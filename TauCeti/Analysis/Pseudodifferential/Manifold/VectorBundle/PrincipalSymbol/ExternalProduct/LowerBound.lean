/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Basic

/-!
# Lower bounds for the cut-off external product of symbols

Let `E₀`, `E₁` be Hermitian bundles over `M₁` and `F₀`, `F₁` Hermitian bundles over `M₂`, and let
`a(x, ξ) : E₀ → E₁` and `b(y, η) : F₀ → F₁` be symbols on the cotangent bundles of `M₁` and `M₂`
which are *normalized*: `a† a = a a† = q₁` and `b† b = b b† = q₂` for scalar functions `q₁`, `q₂`,
such as the squared lengths `|ξ|²` and `|η|²` of covectors. The cut-off external product

`A_χ = [[c₁ a ⊗ 1, -c₂ 1 ⊗ b†], [c₂ 1 ⊗ b, c₁ a† ⊗ 1]] : E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁ → E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`

(`TauCeti.sectionExternalProductCotangentSymbol`), with the cutoffs `c₁ = χ(q₁ / (q₁ + q₂))` and
`c₂ = χ(q₂ / (q₁ + q₂))`, is bijective at nonzero covectors when `q₁` and `q₂` are positive at
nonzero covectors. This file makes that quantitative, for the orthogonal sums of the tensor product
metrics (`TauCeti.HermitianSum`):

`A_χ† A_χ ≥ (q₁ + q₂) / 2` and `A_χ A_χ† ≥ (q₁ + q₂) / 2`

in the Loewner order on the endomorphisms of a fibre
(`TauCeti.add_div_two_smul_id_le_adjoint_comp_sectionExternalProductCotangentSymbol` and
`TauCeti.add_div_two_smul_id_le_sectionExternalProductCotangentSymbol_comp_adjoint`). These bounds
only need `q₁` and `q₂` to be nonnegative and to vanish at the zero covector. For `q₁ = |ξ|²` and
`q₂ = |η|²` the right-hand sides are `|ζ|² / 2`, for the length of the covector `ζ = (ξ, η)` in the
product metric, so `A_χ` is bounded below uniformly on the unit cosphere bundle, with a constant
that depends neither on the symbols nor on the cutoff.

The adjoint of `A_χ(a, a†, b, b†)` is `A_χ(a†, a, -b, -b†)`
(`TauCeti.adjoint_sectionExternalProductCotangentSymbol`), and for normalized factors the product of
these two blocks is the scalar `c₁² q₁ + c₂² q₂`, in either order. When `q₁ + q₂ > 0`, the larger of
the ratios `q₁ / (q₁ + q₂)`, `q₂ / (q₁ + q₂)` is at least `1 / 2`, so its cutoff is `1`, and the
scalar is at least `max q₁ q₂ ≥ (q₁ + q₂) / 2` (`TauCeti.ConicCutoff.add_le_two_mul`).

## Main results

* `TauCeti.adjoint_sectionExternalProductCotangentSymbol`: the adjoint of the cut-off external
  product, for arbitrary `a` and `b`.
* `TauCeti.adjoint_comp_sectionExternalProductCotangentSymbol_eq_smul_id`,
  `TauCeti.sectionExternalProductCotangentSymbol_comp_adjoint_eq_smul_id`: for normalized factors,
  `A_χ† A_χ` and `A_χ A_χ†` are the scalar `c₁² q₁ + c₂² q₂`.
* `TauCeti.add_div_two_smul_id_le_adjoint_comp_sectionExternalProductCotangentSymbol`,
  `TauCeti.add_div_two_smul_id_le_sectionExternalProductCotangentSymbol_comp_adjoint`: both are at
  least `(q₁ + q₂) / 2`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9, pp. 526–530 (the external product of elliptic operators).
-/

public section

noncomputable section

open Bundle
open scoped ComplexOrder Manifold TensorProduct

namespace TauCeti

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
  [∀ x, FiniteDimensional ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₁ x)]
  [∀ y, FiniteDimensional ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] {p : M₁ × M₂}

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

omit [∀ y, FiniteDimensional ℂ (F₁ y)] in
/-- The adjoint of the cut-off lift of `a` from the first factor is the cut-off lift of `a†`:
`⟪(c₁ a† ⊗ 1) w, v⟫ = ⟪w, (c₁ a ⊗ 1) v⟫`, the cutoff `c₁` being real. -/
@[simp]
theorem inner_sectionConicCutoffFstCotangentSymbol_sectionSymbolAdjoint_left
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : ExternalTensor ℂ E₁ F₀ p) (v : ExternalTensor ℂ E₀ F₀ p) :
    inner ℂ (sectionConicCutoffFstCotangentSymbol F₀ χ q₁ q₂ (sectionSymbolAdjoint V₀ V₁ a) p ζ w)
        v = inner ℂ w (sectionConicCutoffFstCotangentSymbol F₀ χ q₁ q₂ a p ζ v) := by
  rw [sectionConicCutoffFstCotangentSymbol_eq_smul, sectionConicCutoffFstCotangentSymbol_eq_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, sectionLiftFstCotangentSymbol_def, sectionLiftFstCotangentSymbol_def,
    sectionSymbolAdjoint_eq]
  -- The fibre-level identity; `exact` rather than `rw`, because the factors of the fibres of
  -- `ExternalTensor` are pullback fibres, equal to the fibres of `E₀` and `F₀` only definitionally.
  exact congrArg (_ * ·) (ExternalTensor.inner_rTensor_adjoint_left _ w v)

omit [∀ x, FiniteDimensional ℂ (E₁ x)] in
/-- The adjoint of the cut-off lift of `b` from the second factor is the cut-off lift of `b†`:
`⟪(c₂ 1 ⊗ b†) w, v⟫ = ⟪w, (c₂ 1 ⊗ b) v⟫`, the cutoff `c₂` being real. -/
@[simp]
theorem inner_sectionConicCutoffSndCotangentSymbol_sectionSymbolAdjoint_left
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : ExternalTensor ℂ E₀ F₁ p) (v : ExternalTensor ℂ E₀ F₀ p) :
    inner ℂ (sectionConicCutoffSndCotangentSymbol E₀ χ q₁ q₂ (sectionSymbolAdjoint W₀ W₁ b) p ζ w)
        v = inner ℂ w (sectionConicCutoffSndCotangentSymbol E₀ χ q₁ q₂ b p ζ v) := by
  rw [sectionConicCutoffSndCotangentSymbol_eq_smul, sectionConicCutoffSndCotangentSymbol_eq_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, sectionLiftSndCotangentSymbol_def, sectionLiftSndCotangentSymbol_def,
    sectionSymbolAdjoint_eq]
  -- The fibre-level identity, applied with `exact` as in the `Fst` case.
  exact congrArg (_ * ·) (ExternalTensor.inner_lTensor_adjoint_left _ w v)

/-- **The adjoint of the cut-off external product.** For the orthogonal sums of the tensor product
metrics, the adjoint of `A_χ(a, a†, b, b†)` is `A_χ(a†, a, -b, -b†)`: the transpose conjugate of
`[[c₁ a ⊗ 1, -c₂ 1 ⊗ b†], [c₂ 1 ⊗ b, c₁ a† ⊗ 1]]` is
`[[c₁ a† ⊗ 1, c₂ 1 ⊗ b†], [-c₂ 1 ⊗ b, c₁ a ⊗ 1]]`, the cutoffs `c₁`, `c₂` being real. -/
theorem adjoint_sectionExternalProductCotangentSymbol
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    LinearMap.adjoint ((HermitianSum.toProd (𝕜 := ℂ) p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd (𝕜 := ℂ) p).toLinearMap) =
      (HermitianSum.toProd (𝕜 := ℂ) p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ (sectionSymbolAdjoint V₀ V₁ a) a (-b)
          (-sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd (𝕜 := ℂ) p).toLinearMap := by
  symm
  refine (LinearMap.eq_adjoint_iff _ _).2 fun w v ↦ ?_
  -- The adjoints of the four entries.
  set w' := HermitianSum.toProd (𝕜 := ℂ) p w
  set v' := HermitianSum.toProd (𝕜 := ℂ) p v
  have ha := inner_sectionConicCutoffFstCotangentSymbol_sectionSymbolAdjoint_left
    (V₀ := V₀) (V₁ := V₁) (F₀ := F₀) χ q₁ q₂ a ζ w'.1 v'.1
  have ha' := inner_sectionConicCutoffFstCotangentSymbol_sectionSymbolAdjoint_left
    (V₀ := V₁) (V₁ := V₀) (F₀ := F₁) χ q₁ q₂ (sectionSymbolAdjoint V₀ V₁ a) ζ w'.2 v'.2
  have hb := inner_sectionConicCutoffSndCotangentSymbol_sectionSymbolAdjoint_left
    (W₀ := W₀) (W₁ := W₁) (E₀ := E₀) χ q₁ q₂ b ζ w'.2 v'.1
  have hb' := inner_sectionConicCutoffSndCotangentSymbol_sectionSymbolAdjoint_left
    (W₀ := W₁) (W₁ := W₀) (E₀ := E₁) χ q₁ q₂ (sectionSymbolAdjoint W₀ W₁ b) ζ w'.1 v'.2
  rw [sectionSymbolAdjoint_sectionSymbolAdjoint] at ha' hb'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, HermitianSum.inner_apply,
    LinearEquiv.apply_symm_apply, sectionExternalProductCotangentSymbol_apply,
    sectionConicCutoffSndCotangentSymbol_neg, LinearMap.neg_apply, sub_neg_eq_add,
    inner_add_left, inner_neg_left, inner_sub_right, inner_add_right]
  linear_combination ha + ha' + hb - hb'

/-- **The square `A_χ† A_χ` of the cut-off external product of normalized factors.** Suppose that
`q₁` and `q₂` vanish at the zero covector and that `a† a = a a† = q₁` and `b† b = b b† = q₂` at
nonzero covectors. For the orthogonal sums of the tensor product metrics, the cut-off external
product `A_χ = A_χ(a, a†, b, b†)` satisfies `A_χ† A_χ = c₁² q₁ + c₂² q₂` at every covector `ζ` with
components `ξ` and `η`, for the cutoffs `c₁ = χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η)))` and
`c₂ = χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η)))`. -/
theorem adjoint_comp_sectionExternalProductCotangentSymbol_eq_smul_id
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ x ξ, ξ ≠ 0 → sectionSymbolAdjoint V₀ V₁ a x ξ ∘ₗ a x ξ =
      (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ sectionSymbolAdjoint V₀ V₁ a x ξ =
      (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → sectionSymbolAdjoint W₀ W₁ b y η ∘ₗ b y η =
      (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ sectionSymbolAdjoint W₀ W₁ b y η =
      (q₂ y η : ℂ) • LinearMap.id)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    {S : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) p}
    (hS : S = (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
      sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap) :
    LinearMap.adjoint S ∘ₗ S =
      ((χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) ^ 2 *
          q₁ p.1 (prodCotangentFst p ζ) +
        χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) ^ 2 *
          q₂ p.2 (prodCotangentSnd p ζ) : ℝ) : ℂ) • LinearMap.id := by
  have h := sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol χ q₁ q₂
    hq₁0 hq₂0 ha ha' hb hb' p ζ
  rw [hS, adjoint_sectionExternalProductCotangentSymbol]
  refine LinearMap.ext fun w ↦ (HermitianSum.toProd (𝕜 := ℂ) p).injective ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul] using
    LinearMap.congr_fun h (HermitianSum.toProd p w)

/-- **The square `A_χ A_χ†` of the cut-off external product of normalized factors.** Under the
hypotheses of `TauCeti.adjoint_comp_sectionExternalProductCotangentSymbol_eq_smul_id`, the cut-off
external product `A_χ = A_χ(a, a†, b, b†)` also satisfies `A_χ A_χ† = c₁² q₁ + c₂² q₂`. -/
theorem sectionExternalProductCotangentSymbol_comp_adjoint_eq_smul_id
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ x ξ, ξ ≠ 0 → sectionSymbolAdjoint V₀ V₁ a x ξ ∘ₗ a x ξ =
      (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ sectionSymbolAdjoint V₀ V₁ a x ξ =
      (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → sectionSymbolAdjoint W₀ W₁ b y η ∘ₗ b y η =
      (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ sectionSymbolAdjoint W₀ W₁ b y η =
      (q₂ y η : ℂ) • LinearMap.id)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    {S : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) p}
    (hS : S = (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
      sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap) :
    S ∘ₗ LinearMap.adjoint S =
      ((χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) ^ 2 *
          q₁ p.1 (prodCotangentFst p ζ) +
        χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) ^ 2 *
          q₂ p.2 (prodCotangentSnd p ζ) : ℝ) : ℂ) • LinearMap.id := by
  -- The factors `a†`, `a`, `-b`, `-b†` are normalized as well.
  have h := sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol χ q₁
    q₂ hq₁0 hq₂0 ha' ha (b := -b) (b' := -sectionSymbolAdjoint W₀ W₁ b)
    (fun y η hη ↦ by simpa using hb y η hη) (fun y η hη ↦ by simpa using hb' y η hη) p ζ
  rw [neg_neg, neg_neg] at h
  rw [hS, adjoint_sectionExternalProductCotangentSymbol]
  refine LinearMap.ext fun w ↦ (HermitianSum.toProd (𝕜 := ℂ) p).injective ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul] using
    LinearMap.congr_fun h (HermitianSum.toProd p w)

/-- **The lower bound for `A_χ† A_χ`, for the cut-off external product of normalized factors.**
Suppose that `q₁` and `q₂` vanish at the zero covector and are nonnegative, and that
`a† a = a a† = q₁` and `b† b = b b† = q₂` at nonzero covectors, for instance `q₁ = |ξ|²` and
`q₂ = |η|²`. For the orthogonal sums of the tensor product metrics, the cut-off external product
`A_χ = A_χ(a, a†, b, b†)` satisfies `A_χ† A_χ ≥ (q₁ + q₂) / 2` at every covector of `M₁ × M₂`. The
constant `1 / 2` does not depend on `χ`. -/
theorem add_div_two_smul_id_le_adjoint_comp_sectionExternalProductCotangentSymbol
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁ : ∀ x ξ, 0 ≤ q₁ x ξ) (hq₂ : ∀ y η, 0 ≤ q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ x ξ, ξ ≠ 0 → sectionSymbolAdjoint V₀ V₁ a x ξ ∘ₗ a x ξ =
      (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ sectionSymbolAdjoint V₀ V₁ a x ξ =
      (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → sectionSymbolAdjoint W₀ W₁ b y η ∘ₗ b y η =
      (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ sectionSymbolAdjoint W₀ W₁ b y η =
      (q₂ y η : ℂ) • LinearMap.id)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    {S : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) p}
    (hS : S = (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
      sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap) :
    (((q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ)) / 2 : ℝ) : ℂ) •
        LinearMap.id ≤ LinearMap.adjoint S ∘ₗ S := by
  have hle := χ.add_le_two_mul (hq₁ p.1 (prodCotangentFst p ζ)) (hq₂ p.2 (prodCotangentSnd p ζ))
  rw [adjoint_comp_sectionExternalProductCotangentSymbol_eq_smul_id χ q₁ q₂ hq₁0 hq₂0 ha ha' hb hb'
    ζ hS]
  exact smul_le_smul_of_nonneg_right (Complex.real_le_real.2 (by linarith))
    (LinearMap.nonneg_iff_isPositive.2 LinearMap.isPositive_id)

/-- **The lower bound for `A_χ A_χ†`, for the cut-off external product of normalized factors.**
Under the hypotheses of
`TauCeti.add_div_two_smul_id_le_adjoint_comp_sectionExternalProductCotangentSymbol`, the cut-off
external product `A_χ = A_χ(a, a†, b, b†)` also satisfies `A_χ A_χ† ≥ (q₁ + q₂) / 2` at every
covector of `M₁ × M₂`. -/
theorem add_div_two_smul_id_le_sectionExternalProductCotangentSymbol_comp_adjoint
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁ : ∀ x ξ, 0 ≤ q₁ x ξ) (hq₂ : ∀ y η, 0 ≤ q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ x ξ, ξ ≠ 0 → sectionSymbolAdjoint V₀ V₁ a x ξ ∘ₗ a x ξ =
      (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ sectionSymbolAdjoint V₀ V₁ a x ξ =
      (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → sectionSymbolAdjoint W₀ W₁ b y η ∘ₗ b y η =
      (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ sectionSymbolAdjoint W₀ W₁ b y η =
      (q₂ y η : ℂ) • LinearMap.id)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    {S : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁) p}
    (hS : S = (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
      sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap) :
    (((q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ)) / 2 : ℝ) : ℂ) •
        LinearMap.id ≤ S ∘ₗ LinearMap.adjoint S := by
  have hle := χ.add_le_two_mul (hq₁ p.1 (prodCotangentFst p ζ)) (hq₂ p.2 (prodCotangentSnd p ζ))
  rw [sectionExternalProductCotangentSymbol_comp_adjoint_eq_smul_id χ q₁ q₂ hq₁0 hq₂0 ha ha' hb hb'
    ζ hS]
  exact smul_le_smul_of_nonneg_right (Complex.real_le_real.2 (by linarith))
    (LinearMap.nonneg_iff_isPositive.2 LinearMap.isPositive_id)

end TauCeti
