/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DirectSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Folded
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum
import TauCeti.Algebra.Exact.Basic

/-!
# The Euler characteristic of elliptic complexes of length two and three

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E₀`, `E₁`, `E₂` smooth complex vector bundles over `M` with smooth Hermitian metrics.
Consider a complex of classical pseudodifferential operators of a common order `m > 0`

`0 → Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂) → 0`, `d₁ ∘ d₀ = 0`,

with formal adjoints `d₀'`, `d₁'` for `μ` and the metrics, and with smooth cohomology

`H⁰ = ker d₀`, `H¹ = ker d₁ ⧸ range d₀`, `H² = Γ(E₂) ⧸ range d₁`.

Examples are the de Rham and Dolbeault complexes of a surface and the deformation complex
`Ω⁰ → Ω¹ → Ω²₊` of anti-self-dual connections on a four-manifold.

Its **folded operator** (Atiyah–Singer I, §7) goes from the bundle of even degree to the bundle of
odd degree,

`D = d₀ + d₁' : Γ(E₀ ⊕ E₂) → Γ(E₁)`, `D (u₀, u₂) = d₀ u₀ + d₁' u₂`,

where `E₀ ⊕ E₂` is the direct sum with the orthogonal sum of the metrics
(`TauCeti.HermitianSum`). This file proves that

* `D` is elliptic exactly when the symbol sequence
  `0 → E₀ₓ → E₁ₓ → E₂ₓ → 0` of the complex is exact at every nonzero covector
  (`TauCeti.isSectionClassicalElliptic_comp_fstLinearMap_add_comp_sndLinearMap_iff`);
* when `D` is elliptic (equivalently, the symbol sequence is exact), for every real `s` the index
  of `D : H^s(M; E₀ ⊕ E₂) → H^{s - m}(M; E₁)` is the Euler characteristic
  `dim H⁰ - dim H¹ + dim H²` of the complex
  (`index_sectionChartSobolevExtension_comp_fstLinearMap_add_comp_sndLinearMap`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`).

## The argument

The complex folds into the two-periodic complex

`Γ(E₀ ⊕ E₂) --P--> Γ(E₁) --Q--> Γ(E₀ ⊕ E₂)`, `P (u₀, u₂) = d₀ u₀`, `Q v = (0, d₁ v)`,

whose differentials compose to zero both ways. For the orthogonal sum of the metrics the formal
adjoints of `P` and `Q` are `P' v = (d₀' v, 0)` and `Q' (u₀, u₂) = d₁' u₂`
(`TauCeti.HermitianSum.integral_inner_comp_fstLinearMap`,
`TauCeti.HermitianSum.integral_inner_inrLinearMap_comp`), so `D = P + Q'` is the folded operator
of the two-periodic complex. The projections and inclusions of the direct sum are those of
`E₀ ×ᵇ E₂`, of order `0`, with principal symbols the projections and inclusions of the fibres
(`TauCeti.sectionClassicalPrincipalSymbol_fstLinearMap` and its analogues); so the symbol
sequences of the two-periodic complex are
`(0, σ(d₁)) : E₁ₓ → E₀ₓ ⊕ E₂ₓ` and `σ(d₀) ∘ pr₁ : E₀ₓ ⊕ E₂ₓ → E₁ₓ`. They are exact at `E₀ₓ ⊕ E₂ₓ`
exactly when `σ(d₀)` is injective and `σ(d₁)` surjective (`LinearMap.exact_inr_comp_comp_fst_iff`),
and at `E₁ₓ` exactly when the symbol sequence of the original complex is exact there. The
two-periodic theorem (`TauCeti.isSectionClassicalElliptic_add_iff_exact`) gives the first
statement.

The cohomology of the folded complex is `ker P ⧸ range Q ≃ ker d₀ × (Γ(E₂) ⧸ range d₁)` at the even
place and `ker Q ⧸ range P = ker d₁ ⧸ range d₀` at the odd place, so the index of `D`, which is the
Euler characteristic `dim (ker P ⧸ range Q) - dim (ker Q ⧸ range P)` of the folded complex
(`index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient`, in the namespace
`TauCeti.IsSectionClassicalElliptic`),
is `dim H⁰ + dim H² - dim H¹`. All three spaces are finite dimensional, being cohomology groups
of an elliptic complex.

## Complexes of length three

The same holds for a complex `0 → Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂) --d₂--> Γ(E₃) → 0` of length
three, such as the de Rham complex of a three-manifold, with two bundles of each parity. Its folded
operator is

`D : Γ(E₀ ⊕ E₂) → Γ(E₁ ⊕ E₃)`, `D (u₀, u₂) = (d₀ u₀ + d₁' u₂, d₂ u₂)`,

that is `P + Q'` for the two-periodic complex `Γ(E₀ ⊕ E₂) --P--> Γ(E₁ ⊕ E₃) --Q--> Γ(E₀ ⊕ E₂)`
with `P = d₀ × d₂` and `Q (v₁, v₃) = (0, d₁ v₁)`. Its formal adjoints are computed componentwise
(`TauCeti.HermitianSum.integral_inner_comp_sndLinearMap`,
`TauCeti.HermitianSum.integral_inner_inlLinearMap_comp` and the two above). The symbol sequences of
the two-periodic complex are exact at `E₀ₓ ⊕ E₂ₓ` exactly when `σ(d₀)` is injective and the symbol
sequence of the complex is exact at `E₂ₓ` (`LinearMap.exact_inr_comp_comp_fst_prodMap_iff`), and
at `E₁ₓ ⊕ E₃ₓ` exactly when it is exact at `E₁ₓ` and `σ(d₂)` is surjective
(`LinearMap.exact_prodMap_inr_comp_comp_fst_iff`). The cohomology of the folded complex is
`ker d₀ × (ker d₂ ⧸ range d₁)` at the even place and
`(ker d₁ ⧸ range d₀) × (Γ(E₃) ⧸ range d₂)` at the odd place. Hence

* `D` is elliptic exactly when the symbol sequence `0 → E₀ₓ → E₁ₓ → E₂ₓ → E₃ₓ → 0` is exact at
  every nonzero covector
  (`TauCeti.isSectionClassicalElliptic_inlLinearMap_comp_add_inrLinearMap_comp_iff`);
* when `D` is elliptic, for every real `s` the index of
  `D : H^s(M; E₀ ⊕ E₂) → H^{s - m}(M; E₁ ⊕ E₃)` is the Euler characteristic
  `dim H⁰ - dim H¹ + dim H² - dim H³` of the complex
  (`index_sectionChartSobolevExtension_inlLinearMap_comp_add_inrLinearMap_comp`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`).

## Main results

* `TauCeti.isSectionClassicalElliptic_comp_fstLinearMap_add_comp_sndLinearMap_iff`: the folded
  operator is elliptic exactly when the complex is.
* `index_sectionChartSobolevExtension_comp_fstLinearMap_add_comp_sndLinearMap`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: when it is elliptic, its index is the Euler characteristic
  of the complex.
* `TauCeti.isSectionClassicalElliptic_inlLinearMap_comp_add_inrLinearMap_comp_iff`,
  `index_sectionChartSobolevExtension_inlLinearMap_comp_add_inrLinearMap_comp`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the same statements for a complex of length three.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and the Euler characteristic as the index of the folded
  operator).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [FiberBundle V₀ E₀] [VectorBundle ℝ V₀ E₀]
  [VectorBundle ℂ V₀ E₀] [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]

/-! ### The folded operator of a complex of length two -/

variable {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁]
  [VectorBundle ℂ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {d₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
  {d₀' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
  {d₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯}
  {d₁' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
  {m : ℝ}
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℂ V₃]
  {E₃ : M → Type*} [TopologicalSpace (TotalSpace V₃ E₃)] [∀ x, NormedAddCommGroup (E₃ x)]
  [∀ x, InnerProductSpace ℂ (E₃ x)] [FiberBundle V₃ E₃] [VectorBundle ℝ V₃ E₃]
  [VectorBundle ℂ V₃ E₃] [ContMDiffVectorBundle ∞ V₃ E₃ 𝓘(ℝ, CoordinateSpace n)]
  {d₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₃, E₃⟯}
  {d₂' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₃, E₃⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)] in
/-- The cohomology `ker P ⧸ range Q` of the folded complex at `Γ(E₀ ⊕ E₂)` is
`ker d₀ × (Γ(E₂) ⧸ range d₁)`, through `u ↦ (pr₁ u, [pr₂ u])`. -/
private theorem finrank_foldedKerQuotientRange
    [FiniteDimensional ℂ (LinearMap.ker (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂
          𝓘(ℝ, CoordinateSpace n) ∞) ⧸
        (LinearMap.range (HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ
          d₁)).comap (LinearMap.ker (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂
            𝓘(ℝ, CoordinateSpace n) ∞)).subtype)] :
    Module.finrank ℂ (LinearMap.ker (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂
          𝓘(ℝ, CoordinateSpace n) ∞) ⧸
        (LinearMap.range (HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ
          d₁)).comap (LinearMap.ker (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂
            𝓘(ℝ, CoordinateSpace n) ∞)).subtype) =
      Module.finrank ℂ (LinearMap.ker d₀) +
        Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ ⧸ LinearMap.range d₁) := by
  open HermitianSum in
  let K := LinearMap.ker (d₀ ∘ₗ fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞)
  let φ : K →ₗ[ℂ]
      LinearMap.ker d₀ × (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ ⧸ LinearMap.range d₁) :=
    ((fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ K.subtype).codRestrict
      (LinearMap.ker d₀) fun u ↦ LinearMap.mem_ker.2 (LinearMap.mem_ker.1 u.prop)).prod
        ((LinearMap.range d₁).mkQ ∘ₗ
          sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ K.subtype)
  have hφ : Function.Surjective φ := by
    rintro ⟨a, c⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ⟨⟨inlLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ a +
      inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ c, ?_⟩, Prod.ext (Subtype.ext ?_) ?_⟩
    · simp only [K, LinearMap.mem_ker, LinearMap.comp_apply, map_add, fstLinearMap_inlLinearMap,
        fstLinearMap_inrLinearMap, map_zero, add_zero]
      exact LinearMap.mem_ker.1 a.prop
    · simp only [φ, LinearMap.prod_apply, Function.prod]
      rw [LinearMap.codRestrict_apply]
      simp
    · simp [φ]
  have hker : LinearMap.ker φ = (LinearMap.range (inrLinearMap E₀ E₂ V₀ V₂
      𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ d₁)).comap K.subtype := by
    ext u
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨fun hu ↦ ?_, fun ⟨v, hv⟩ ↦ Prod.ext (Subtype.ext ?_) ?_⟩
    · -- `u = inl (pr₁ u) + inr (pr₂ u)` with `pr₁ u = 0` and `pr₂ u = d₁ v`.
      have h₁ : fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ u = 0 :=
        congrArg Subtype.val (congrArg Prod.fst hu)
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hu)
      refine ⟨v, ?_⟩
      simpa [h₁, hv] using (LinearMap.congr_fun
        (inlLinearMap_comp_fstLinearMap_add_inrLinearMap_comp_sndLinearMap (E₁ := E₀) (E₂ := E₂)
          (V₁ := V₀) (V₂ := V₂) (IB := 𝓘(ℝ, CoordinateSpace n)) (k := ∞)) u)
    · simp only [φ, LinearMap.prod_apply, Function.prod]
      rw [LinearMap.codRestrict_apply]
      simp [← hv]
    · simp [φ, ← hv]
  have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
  have : FiniteDimensional ℂ (LinearMap.ker d₀ ×
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ ⧸ LinearMap.range d₁)) := e.finiteDimensional
  have : FiniteDimensional ℂ (LinearMap.ker d₀) := Module.Finite.of_surjective
    (LinearMap.fst ℂ (LinearMap.ker d₀)
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ ⧸ LinearMap.range d₁)) LinearMap.fst_surjective
  have : FiniteDimensional ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ ⧸ LinearMap.range d₁) :=
    Module.Finite.of_surjective (LinearMap.snd ℂ (LinearMap.ker d₀)
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ ⧸ LinearMap.range d₁)) LinearMap.snd_surjective
  rw [e.finrank_eq, Module.finrank_prod]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)] in
/-- The two-periodic complex `Γ(E₀ ⊕ E₂) --P--> Γ(E₁) --Q--> Γ(E₀ ⊕ E₂)`,
`P = d₀ ∘ fst`, `Q = inr ∘ d₁`, folded from a complex `Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂)`, is a
complex: `Q ∘ P = 0`. -/
private theorem inrLinearMap_comp_comp_comp_fstLinearMap (hd : d₁ ∘ₗ d₀ = 0) :
    (HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ d₁) ∘ₗ
      (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) = 0 := by
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ d₀ d₁, hd, LinearMap.zero_comp,
    LinearMap.comp_zero]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)] in
/-- The two-periodic complex folded from `Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂)` is a complex at
`Γ(E₁)` too: `P ∘ Q = 0`. -/
private theorem comp_fstLinearMap_comp_inrLinearMap_comp :
    (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) ∘ₗ
      (HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ d₁) = 0 := by
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc d₁, HermitianSum.fstLinearMap_comp_inrLinearMap,
    LinearMap.zero_comp, LinearMap.comp_zero]

omit [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The projection `Γ(E₀ ⊕ E₂) → Γ(E₀)` has order `0`. -/
private theorem HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  -- `HermitianSum.fstLinearMap` is by definition the projection `ContMDiffSection.fstLinearMap`
  -- of `E₀ ×ᵇ E₂`, so the product lemma applies after unfolding `HermitianSum ℂ E₀ E₂`.
  TauCeti.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators

omit [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The inclusion `Γ(E₂) → Γ(E₀ ⊕ E₂)` has order `0`. -/
private theorem HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  -- `HermitianSum.inrLinearMap` is by definition the inclusion `ContMDiffSection.inrLinearMap`
  -- into `E₀ ×ᵇ E₂`, so the product lemma applies after unfolding `HermitianSum ℂ E₀ E₂`.
  TauCeti.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators

omit [FiniteDimensional ℂ V₂] in
/-- The differential `P = d₀ ∘ fst` of the folded complex has the order of `d₀`. -/
private theorem comp_fstLinearMap_mem (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m) :
    d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators m := by
  simpa using comp_mem_sectionClassicalPseudodifferentialOperators hd₀
    HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators

omit [FiniteDimensional ℂ V₀] in
/-- The differential `Q = inr ∘ d₁` of the folded complex has the order of `d₁`. -/
private theorem inrLinearMap_comp_mem (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m) :
    HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ d₁ ∈
      sectionClassicalPseudodifferentialOperators m := by
  simpa using comp_mem_sectionClassicalPseudodifferentialOperators
    HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₁

/-! ### The folded complex of a complex of length three -/

-- The projections and inclusions of the sections of the sums `E₀ ⊕ E₂` and `E₁ ⊕ E₃` of the bundles
-- of even and of odd degree of a complex of length three.
local notation "fst₀₂" => HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞
local notation "snd₀₂" => HermitianSum.sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞
local notation "inl₀₂" => HermitianSum.inlLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞
local notation "inr₀₂" => HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞
local notation "fst₁₃" => HermitianSum.fstLinearMap E₁ E₃ V₁ V₃ 𝓘(ℝ, CoordinateSpace n) ∞
local notation "snd₁₃" => HermitianSum.sndLinearMap E₁ E₃ V₁ V₃ 𝓘(ℝ, CoordinateSpace n) ∞
local notation "inl₁₃" => HermitianSum.inlLinearMap E₁ E₃ V₁ V₃ 𝓘(ℝ, CoordinateSpace n) ∞
local notation "inr₁₃" => HermitianSum.inrLinearMap E₁ E₃ V₁ V₃ 𝓘(ℝ, CoordinateSpace n) ∞

section LengthThreeAlgebra

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₃ E₃ 𝓘(ℝ, CoordinateSpace n)]

/-- The folded operator `(u₀, u₂) ↦ (d₀ u₀ + d₁' u₂, d₂ u₂)` of a complex of length three is
`P + Q'`, for the differential `P = d₀ × d₂` of the two-periodic complex
`Γ(E₀ ⊕ E₂) --P--> Γ(E₁ ⊕ E₃) --Q--> Γ(E₀ ⊕ E₂)` and the formal adjoint `Q' = inl ∘ d₁' ∘ snd` of
its other differential `Q = inr ∘ d₁ ∘ fst`. -/
private theorem inlLinearMap_comp_add_inrLinearMap_comp_eq :
    inl₁₃ ∘ₗ (d₀ ∘ₗ fst₀₂ + d₁' ∘ₗ snd₀₂) + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂ =
      (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) + (inl₁₃ ∘ₗ d₁') ∘ₗ snd₀₂ := by
  rw [LinearMap.comp_add, LinearMap.comp_assoc]
  abel

/-- A section `(u₀, u₂)` of `E₀ ⊕ E₂` lies in the kernel of `P = d₀ × d₂` exactly when `d₀ u₀ = 0`
and `d₂ u₂ = 0`. -/
private theorem mem_ker_prodMap_iff
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀ × V₂, HermitianSum ℂ E₀ E₂⟯) :
    u ∈ LinearMap.ker (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) ↔
      d₀ (fst₀₂ u) = 0 ∧ d₂ (snd₀₂ u) = 0 := by
  refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun ⟨h₀, h₂⟩ ↦ by simp [h₀, h₂]⟩
  · simpa using congrArg fst₁₃ (LinearMap.mem_ker.1 hu)
  · simpa using congrArg snd₁₃ (LinearMap.mem_ker.1 hu)

/-- A section `(v₁, v₃)` of `E₁ ⊕ E₃` lies in the kernel of `Q = inr ∘ d₁ ∘ fst` exactly when
`d₁ v₁ = 0`. -/
private theorem mem_ker_inrLinearMap_comp_comp_fstLinearMap_iff
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₃, HermitianSum ℂ E₁ E₃⟯) :
    v ∈ LinearMap.ker (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃) ↔ d₁ (fst₁₃ v) = 0 :=
  ⟨fun hv ↦ by simpa using congrArg snd₀₂ (LinearMap.mem_ker.1 hv), fun h ↦ by simp [h]⟩

/-- The cohomology `ker P ⧸ range Q` of the folded complex at `Γ(E₀ ⊕ E₂)` is
`ker d₀ × (ker d₂ ⧸ range d₁)`, through `u ↦ (pr₁ u, [pr₂ u])`. -/
private theorem finrank_ker_prodMap_quotient_range
    [FiniteDimensional ℂ (LinearMap.ker (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) ⧸
        (LinearMap.range (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃)).comap
          (LinearMap.ker (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂)).subtype)] :
    Module.finrank ℂ (LinearMap.ker (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) ⧸
        (LinearMap.range (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃)).comap
          (LinearMap.ker (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂)).subtype) =
      Module.finrank ℂ (LinearMap.ker d₀) +
        Module.finrank ℂ
          (LinearMap.ker d₂ ⧸ (LinearMap.range d₁).comap (LinearMap.ker d₂).subtype) := by
  let K := LinearMap.ker (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂)
  let H := LinearMap.ker d₂ ⧸ (LinearMap.range d₁).comap (LinearMap.ker d₂).subtype
  have h₀ (u : K) : fst₀₂ u ∈ LinearMap.ker d₀ := ((mem_ker_prodMap_iff u.val).1 u.property).1
  have h₂ (u : K) : snd₀₂ u ∈ LinearMap.ker d₂ := ((mem_ker_prodMap_iff u.val).1 u.property).2
  let φ : K →ₗ[ℂ] LinearMap.ker d₀ × H :=
    ((fst₀₂ ∘ₗ K.subtype).codRestrict (LinearMap.ker d₀) h₀).prod
      (Submodule.mkQ _ ∘ₗ (snd₀₂ ∘ₗ K.subtype).codRestrict (LinearMap.ker d₂) h₂)
  have hφ₁ (u : K) : (φ u).1 = ⟨fst₀₂ u, h₀ u⟩ := rfl
  have hφ₂ (u : K) : (φ u).2 = Submodule.Quotient.mk ⟨snd₀₂ u, h₂ u⟩ := rfl
  have hφ : Function.Surjective φ := by
    rintro ⟨a, c⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ⟨⟨inl₀₂ a + inr₀₂ c, (mem_ker_prodMap_iff _).2 ⟨by simp, by simp⟩⟩,
      Prod.ext ?_ ?_⟩
    · rw [hφ₁]
      exact Subtype.ext (by simp)
    · rw [hφ₂]
      exact congrArg _ (Subtype.ext (by simp))
  have hker : LinearMap.ker φ = (LinearMap.range (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃)).comap K.subtype := by
    ext u
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
      Prod.ext_iff, hφ₁, hφ₂, Prod.fst_zero, Prod.snd_zero, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range, ← Subtype.coe_inj,
      ZeroMemClass.coe_zero]
    refine ⟨fun ⟨h₁, v, hv⟩ ↦ ⟨inl₁₃ v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨?_, fst₁₃ v, ?_⟩⟩
    · -- `u = inl (pr₁ u) + inr (pr₂ u)` with `pr₁ u = 0` and `pr₂ u = d₁ v`.
      rw [← HermitianSum.inlLinearMap_fstLinearMap_add_inrLinearMap_sndLinearMap u.val]
      simp only at h₁ hv
      simp [h₁, hv]
    · simp [← hv]
    · simp [← hv]
  have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
  have : FiniteDimensional ℂ (LinearMap.ker d₀ × H) := e.finiteDimensional
  have : FiniteDimensional ℂ (LinearMap.ker d₀) := Module.Finite.of_surjective
    (LinearMap.fst ℂ (LinearMap.ker d₀) H) LinearMap.fst_surjective
  have : FiniteDimensional ℂ H :=
    Module.Finite.of_surjective (LinearMap.snd ℂ (LinearMap.ker d₀) H) LinearMap.snd_surjective
  rw [e.finrank_eq, Module.finrank_prod]

/-- The cohomology `ker Q ⧸ range P` of the folded complex at `Γ(E₁ ⊕ E₃)` is
`(ker d₁ ⧸ range d₀) × (Γ(E₃) ⧸ range d₂)`, through `v ↦ ([pr₁ v], [pr₂ v])`. -/
private theorem finrank_ker_inrLinearMap_comp_comp_fstLinearMap_quotient_range
    [FiniteDimensional ℂ (LinearMap.ker (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃) ⧸
        (LinearMap.range (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂)).comap
          (LinearMap.ker (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃)).subtype)] :
    Module.finrank ℂ (LinearMap.ker (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃) ⧸
        (LinearMap.range (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂)).comap
          (LinearMap.ker (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃)).subtype) =
      Module.finrank ℂ
          (LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) +
        Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₃, E₃⟯ ⧸ LinearMap.range d₂) := by
  let K := LinearMap.ker (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃)
  let H := LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype
  let G := Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₃, E₃⟯ ⧸ LinearMap.range d₂
  have h₁ (v : K) : fst₁₃ v ∈ LinearMap.ker d₁ :=
    (mem_ker_inrLinearMap_comp_comp_fstLinearMap_iff v.val).1 v.property
  let φ : K →ₗ[ℂ] H × G :=
    (Submodule.mkQ _ ∘ₗ (fst₁₃ ∘ₗ K.subtype).codRestrict (LinearMap.ker d₁) h₁).prod
      ((LinearMap.range d₂).mkQ ∘ₗ snd₁₃ ∘ₗ K.subtype)
  have hφ₁ (v : K) : (φ v).1 = Submodule.Quotient.mk ⟨fst₁₃ v, h₁ v⟩ := rfl
  have hφ₂ (v : K) : (φ v).2 = Submodule.Quotient.mk (snd₁₃ v) := rfl
  have hφ : Function.Surjective φ := by
    rintro ⟨a, c⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ⟨⟨inl₁₃ a + inr₁₃ c, (mem_ker_inrLinearMap_comp_comp_fstLinearMap_iff _).2
      (by simp)⟩, Prod.ext ?_ ?_⟩
    · rw [hφ₁]
      exact congrArg _ (Subtype.ext (by simp))
    · rw [hφ₂]
      exact congrArg _ (by simp)
  have hker : LinearMap.ker φ = (LinearMap.range
      (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂)).comap K.subtype := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
      Prod.ext_iff, hφ₁, hφ₂, Prod.fst_zero, Prod.snd_zero, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨fun ⟨⟨a, ha⟩, c, hc⟩ ↦ ⟨inl₀₂ a + inr₀₂ c, ?_⟩,
      fun ⟨u, hu⟩ ↦ ⟨⟨fst₀₂ u, ?_⟩, snd₀₂ u, ?_⟩⟩
    · -- `v = inl (pr₁ v) + inr (pr₂ v)` with `pr₁ v = d₀ a` and `pr₂ v = d₂ c`.
      rw [← HermitianSum.inlLinearMap_fstLinearMap_add_inrLinearMap_sndLinearMap v.val]
      simp only at ha hc
      simp [ha, hc]
    · simp [← hu]
    · simp [← hu]
  have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
  have : FiniteDimensional ℂ (H × G) := e.finiteDimensional
  have : FiniteDimensional ℂ H := Module.Finite.of_surjective (LinearMap.fst ℂ H G)
    LinearMap.fst_surjective
  have : FiniteDimensional ℂ G := Module.Finite.of_surjective (LinearMap.snd ℂ H G)
    LinearMap.snd_surjective
  rw [e.finrank_eq, Module.finrank_prod]

/-- The two-periodic complex folded from a complex of length three is a complex at
`Γ(E₀ ⊕ E₂)`: `Q ∘ P = 0`. -/
private theorem inrLinearMap_comp_comp_fstLinearMap_comp_prodMap (hd : d₁ ∘ₗ d₀ = 0) :
    (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃) ∘ₗ (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) = 0 := by
  have hd (u) : d₁ (d₀ u) = 0 := by simpa using LinearMap.congr_fun hd u
  ext1 u
  simp [hd]

/-- The two-periodic complex folded from a complex of length three is a complex at
`Γ(E₁ ⊕ E₃)`: `P ∘ Q = 0`. -/
private theorem prodMap_comp_inrLinearMap_comp_comp_fstLinearMap (hd : d₂ ∘ₗ d₁ = 0) :
    (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) ∘ₗ (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃) = 0 := by
  have hd (v) : d₂ (d₁ v) = 0 := by simpa using LinearMap.congr_fun hd v
  ext1 v
  simp [hd]

variable [MeasurableSpace M] {μ : Measure M}

/-- If `d₁'` is a formal adjoint of `d₁`, then `(u₀, u₂) ↦ (d₁' u₂, 0)` is a formal adjoint of the
differential `Q = inr ∘ d₁ ∘ fst` of the folded complex, for the orthogonal sums of the metrics. -/
private theorem integral_inner_inrLinearMap_comp_comp_fstLinearMap
    (hd₁d₁' : ∀ u v, ∫ x, ⟪d₁ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₁' v x⟫_ℂ ∂μ) (u v) :
    ∫ x, ⟪(inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, ((inl₁₃ ∘ₗ d₁') ∘ₗ snd₀₂) v x⟫_ℂ ∂μ :=
  HermitianSum.integral_inner_inrLinearMap_comp
    (HermitianSum.integral_inner_comp_fstLinearMap hd₁d₁') u v

end LengthThreeAlgebra

omit [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The projection `Γ(E₀ ⊕ E₂) → Γ(E₂)` has order `0`. -/
private theorem HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    HermitianSum.sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  -- `HermitianSum.sndLinearMap` is by definition the projection `ContMDiffSection.sndLinearMap`
  -- of `E₀ ×ᵇ E₂`, so the product lemma applies after unfolding `HermitianSum ℂ E₀ E₂`.
  TauCeti.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators

omit [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The inclusion `Γ(E₀) → Γ(E₀ ⊕ E₂)` has order `0`. -/
private theorem HermitianSum.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    HermitianSum.inlLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  -- `HermitianSum.inlLinearMap` is by definition the inclusion `ContMDiffSection.inlLinearMap`
  -- into `E₀ ×ᵇ E₂`, so the product lemma applies after unfolding `HermitianSum ℂ E₀ E₂`.
  TauCeti.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators

/-- The differential `P = d₀ × d₂` of the folded complex has the order of `d₀` and `d₂`. -/
private theorem prodMap_mem [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₃]
    (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₂ : d₂ ∈ sectionClassicalPseudodifferentialOperators m) :
    inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂ ∈ sectionClassicalPseudodifferentialOperators m :=
  add_mem (comp_comp_mem_sectionClassicalPseudodifferentialOperators
      HermitianSum.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₀
      HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators)
    (comp_comp_mem_sectionClassicalPseudodifferentialOperators
      HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₂
      HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators)

omit [FiniteDimensional ℂ V₀] in
/-- The differential `Q = inr ∘ d₁ ∘ fst` of the folded complex has the order of `d₁`. -/
private theorem inrLinearMap_comp_comp_fstLinearMap_mem [FiniteDimensional ℂ V₁]
    (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m) :
    inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃ ∈ sectionClassicalPseudodifferentialOperators m :=
  comp_comp_mem_sectionClassicalPseudodifferentialOperators
    HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₁
    HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators

/-- The principal symbol of the differential `P = d₀ × d₂` of the folded complex is
`σ(d₀) × σ(d₂)`, read through the identifications of the fibres of `E₀ ⊕ E₂` and `E₁ ⊕ E₃` with
products. -/
private theorem sectionClassicalPrincipalSymbol_prodMap [FiniteDimensional ℂ V₁]
    [FiniteDimensional ℂ V₃] (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₂ : d₂ ∈ sectionClassicalPseudodifferentialOperators m) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol m (inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) x ξ =
      (HermitianSum.toProd x).symm.toLinearMap ∘ₗ
        (sectionClassicalPrincipalSymbol m d₀ x ξ).prodMap
          (sectionClassicalPrincipalSymbol m d₂ x ξ) ∘ₗ (HermitianSum.toProd x).toLinearMap := by
  rw [sectionClassicalPrincipalSymbol_add
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        HermitianSum.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₀
        HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators)
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₂
        HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators),
    sectionClassicalPrincipalSymbol_comp_comp
      HermitianSum.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₀
      HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators,
    sectionClassicalPrincipalSymbol_comp_comp
      HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₂
      HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators]
  -- The projections and inclusions of `HermitianSum ℂ E E'` are by definition those of `E ×ᵇ E'`,
  -- and `HermitianSum.toProd x` is by definition `LinearEquiv.refl`, so their symbols are those of
  -- the product projections and inclusions up to unfolding.
  have hfst : sectionClassicalPrincipalSymbol 0 fst₀₂ x ξ =
      LinearMap.fst ℂ (E₀ x) (E₂ x) ∘ₗ (HermitianSum.toProd x).toLinearMap :=
    sectionClassicalPrincipalSymbol_fstLinearMap hξ
  have hsnd : sectionClassicalPrincipalSymbol 0 snd₀₂ x ξ =
      LinearMap.snd ℂ (E₀ x) (E₂ x) ∘ₗ (HermitianSum.toProd x).toLinearMap :=
    sectionClassicalPrincipalSymbol_sndLinearMap hξ
  have hinl : sectionClassicalPrincipalSymbol 0 inl₁₃ x ξ =
      (HermitianSum.toProd x).symm.toLinearMap ∘ₗ LinearMap.inl ℂ (E₁ x) (E₃ x) :=
    sectionClassicalPrincipalSymbol_inlLinearMap hξ
  have hinr : sectionClassicalPrincipalSymbol 0 inr₁₃ x ξ =
      (HermitianSum.toProd x).symm.toLinearMap ∘ₗ LinearMap.inr ℂ (E₁ x) (E₃ x) :=
    sectionClassicalPrincipalSymbol_inrLinearMap hξ
  rw [hfst, hsnd, hinl, hinr]
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.prodMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.inl_apply, LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The principal symbol of the differential `Q = inr ∘ d₁ ∘ fst` of the folded complex is
`inr ∘ σ(d₁) ∘ fst`, read through the identifications of the fibres of `E₁ ⊕ E₃` and `E₀ ⊕ E₂` with
products. -/
private theorem sectionClassicalPrincipalSymbol_inrLinearMap_comp_comp_fstLinearMap
    [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₃]
    (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol m (inr₀₂ ∘ₗ d₁ ∘ₗ fst₁₃) x ξ =
      (HermitianSum.toProd x).symm.toLinearMap ∘ₗ
        (LinearMap.inr ℂ (E₀ x) (E₂ x) ∘ₗ sectionClassicalPrincipalSymbol m d₁ x ξ ∘ₗ
          LinearMap.fst ℂ (E₁ x) (E₃ x)) ∘ₗ (HermitianSum.toProd x).toLinearMap := by
  have hfst : sectionClassicalPrincipalSymbol 0 fst₁₃ x ξ =
      LinearMap.fst ℂ (E₁ x) (E₃ x) ∘ₗ (HermitianSum.toProd x).toLinearMap :=
    sectionClassicalPrincipalSymbol_fstLinearMap hξ
  have hinr : sectionClassicalPrincipalSymbol 0 inr₀₂ x ξ =
      (HermitianSum.toProd x).symm.toLinearMap ∘ₗ LinearMap.inr ℂ (E₀ x) (E₂ x) :=
    sectionClassicalPrincipalSymbol_inrLinearMap hξ
  rw [sectionClassicalPrincipalSymbol_comp_comp
      HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₁
      HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators, hfst, hinr]
  simp only [LinearMap.comp_assoc]

variable [MeasurableSpace M] {μ : Measure M}

variable [CompactSpace M] [SecondCountableTopology M] [BorelSpace M] [IsFiniteMeasure μ]
  [ContinuousFiberNorm V₀ E₀] [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm V₂ E₂]
  [FiniteDimensional ℂ V₁]

/-- **The folded operator of a complex of length two is elliptic exactly when the complex is.**
On a compact manifold, let `Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂)` be a complex, `d₁ ∘ d₀ = 0`, of
classical pseudodifferential operators of order `m` between bundles with smooth Hermitian metrics,
and `d₀'`, `d₁'` formal adjoints of `d₀`, `d₁` for a measure with a smooth positive density. The
folded operator `(u₀, u₂) ↦ d₀ u₀ + d₁' u₂` from `Γ(E₀ ⊕ E₂)` to `Γ(E₁)` is elliptic of order `m`
exactly when, at every nonzero covector `ξ ∈ T*ₓM`, the symbol sequence
`0 → E₀ₓ --σ(d₀)--> E₁ₓ --σ(d₁)--> E₂ₓ → 0` is exact. -/
theorem isSectionClassicalElliptic_comp_fstLinearMap_add_comp_sndLinearMap_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₁ E₁)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₂ E₂)
    (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₀d₀' : ∀ u v, ∫ x, ⟪d₀ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₀' v x⟫_ℂ ∂μ)
    (hd₁d₁' : ∀ u v, ∫ x, ⟪d₁ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₁' v x⟫_ℂ ∂μ)
    (hd : d₁ ∘ₗ d₀ = 0) :
    IsSectionClassicalElliptic m
        (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ +
          d₁' ∘ₗ HermitianSum.sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Injective (sectionClassicalPrincipalSymbol m d₀ x ξ) ∧
          Function.Exact (sectionClassicalPrincipalSymbol m d₀ x ξ)
            (sectionClassicalPrincipalSymbol m d₁ x ξ) ∧
          Function.Surjective (sectionClassicalPrincipalSymbol m d₁ x ξ) := by
  rw [isSectionClassicalElliptic_add_iff_exact hμ
    (HermitianSum.isContMDiffRiemannianBundle hE₀ hE₂) hE₁ (comp_fstLinearMap_mem hd₀)
    (inrLinearMap_comp_mem hd₁) (HermitianSum.integral_inner_comp_fstLinearMap hd₀d₀')
    (HermitianSum.integral_inner_inrLinearMap_comp hd₁d₁')
    (inrLinearMap_comp_comp_comp_fstLinearMap hd) comp_fstLinearMap_comp_inrLinearMap_comp]
  refine forall_congr' fun x ↦ forall_congr' fun ξ ↦ forall_congr' fun hξ ↦ ?_
  -- The symbols of the folded complex are `σ(d₀) ∘ pr₁` and `(0, σ(d₁))`. The maps
  -- `HermitianSum.fstLinearMap` and `HermitianSum.inrLinearMap` are by definition those of
  -- `E₀ ×ᵇ E₂`, and `HermitianSum.toProd x` is by definition `LinearEquiv.refl`, so the symbols
  -- of the product projection and inclusion are these up to unfolding.
  have hσfst : sectionClassicalPrincipalSymbol 0
      (HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) x ξ =
        LinearMap.fst ℂ (E₀ x) (E₂ x) ∘ₗ (HermitianSum.toProd x).toLinearMap :=
    sectionClassicalPrincipalSymbol_fstLinearMap hξ
  have hσinr : sectionClassicalPrincipalSymbol 0
      (HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) x ξ =
        (HermitianSum.toProd x).symm.toLinearMap ∘ₗ LinearMap.inr ℂ (E₀ x) (E₂ x) :=
    sectionClassicalPrincipalSymbol_inrLinearMap hξ
  have hσP := sectionClassicalPrincipalSymbol_comp hd₀
    (HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators (E₂ := E₂)
      (V₂ := V₂)) x ξ
  have hσQ := sectionClassicalPrincipalSymbol_comp
    (HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators (E₀ := E₀)
      (V₀ := V₀)) hd₁ x ξ
  rw [add_zero, hσfst, ← LinearMap.comp_assoc] at hσP
  rw [zero_add, hσinr, LinearMap.comp_assoc] at hσQ
  -- Exactness at `E₀ₓ ⊕ E₂ₓ` is injectivity of `σ(d₀)` and surjectivity of `σ(d₁)`; exactness at
  -- `E₁ₓ` is unchanged by the surjective `pr₁` and the injective `inr`.
  rw [hσP, hσQ, LinearEquiv.conj_symm_exact_iff_exact, LinearMap.exact_inr_comp_comp_fst_iff,
    LinearEquiv.precomp_exact_iff_exact, LinearEquiv.postcomp_exact_iff_exact,
    LinearMap.fst_surjective.comp_exact_iff_exact, LinearMap.inr_injective.comp_exact_iff_exact]
  tauto

section LengthTwoIndex

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization (V₀ × V₂) (π (V₀ × V₂) (HermitianSum ℂ E₀ E₂))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ (V₀ × V₂)}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization V₁ (π V₁ E₁)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ V₁}

namespace IsSectionClassicalElliptic

/-- **The index of the folded operator of a complex of length two is its Euler characteristic.**
On a compact manifold, let `Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂)` be a complex, `d₁ ∘ d₀ = 0`, of
classical pseudodifferential operators of order `m > 0` between bundles with smooth Hermitian
metrics, and `d₀'`, `d₁'` formal adjoints of `d₀`, `d₁` for a measure `μ` with a smooth positive
density. If the folded operator `D (u₀, u₂) = d₀ u₀ + d₁' u₂` from `Γ(E₀ ⊕ E₂)` to `Γ(E₁)` is
elliptic, then for every real `s` the index of its extension `H^s(M; E₀ ⊕ E₂) → H^{s - m}(M; E₁)`
is the Euler characteristic

`dim ker d₀ - dim (ker d₁ ⧸ range d₀) + dim (Γ(E₂) ⧸ range d₁)`

of the complex of smooth sections. -/
theorem index_sectionChartSobolevExtension_comp_fstLinearMap_add_comp_sndLinearMap
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₁ E₁)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₂ E₂)
    (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₀d₀' : ∀ u v, ∫ x, ⟪d₀ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₀' v x⟫_ℂ ∂μ)
    (hd₁d₁' : ∀ u v, ∫ x, ⟪d₁ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₁' v x⟫_ℂ ∂μ)
    (hd : d₁ ∘ₗ d₀ = 0)
    (hD : IsSectionClassicalElliptic m
      (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ +
        d₁' ∘ₗ HermitianSum.sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞)) (hm : 0 < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        (d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ +
          d₁' ∘ₗ HermitianSum.sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞)
        s (s - m)).index =
      Module.finrank ℂ (LinearMap.ker d₀) -
        Module.finrank ℂ
          (LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) +
        Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ ⧸ LinearMap.range d₁) := by
  have hP := comp_fstLinearMap_mem (E₂ := E₂) (V₂ := V₂) hd₀
  have hQ := inrLinearMap_comp_mem (E₀ := E₀) (V₀ := V₀) hd₁
  have hPP' := HermitianSum.integral_inner_comp_fstLinearMap (E₂ := E₂) (V₂ := V₂) hd₀d₀'
  have hQQ' := HermitianSum.integral_inner_inrLinearMap_comp (E₁ := E₀) (V₁ := V₀) hd₁d₁'
  have hQP := inrLinearMap_comp_comp_comp_fstLinearMap hd
  have hPQ := comp_fstLinearMap_comp_inrLinearMap_comp (d₀ := d₀) (d₁ := d₁)
  have hE := HermitianSum.isContMDiffRiemannianBundle hE₀ hE₂
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- The even cohomology of the folded complex is finite dimensional.
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hE₁
    hP hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE₁ hE
    hQ hQQ'
  obtain ⟨hΔE, -⟩ :=
    (isSectionClassicalElliptic_add_iff_comp_add_comp hμ hE hE₁ hP hQ hPP' hQQ' hQP hPQ).1 hD
  have := hΔE.finiteDimensional_ker_quotient_range hμ hE hQ hQ' hP hP' hQQ' hPP' hPQ hm
  rw [hD.index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient hμ hE hE₁
    hP hQ hPP' hQQ' hQP hPQ hm hψ hρψ hφ hχφ s, finrank_foldedKerQuotientRange]
  -- The odd cohomology of the folded complex is that of the original complex at `Γ(E₁)`.
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 fun a b h ↦ by
      simpa using congrArg (HermitianSum.sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) h),
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun a ↦
      ⟨HermitianSum.inlLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ a, by simp⟩)]
  push_cast
  ring

end IsSectionClassicalElliptic

end LengthTwoIndex

/-! ### The Euler characteristic of an elliptic complex of length three -/

section LengthThree

variable [FiniteDimensional ℂ V₃] [ContinuousFiberNorm V₃ E₃]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₃ E₃ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V₁]
  [FiniteDimensional ℂ V₃] in
/-- If `d₀'` and `d₂'` are formal adjoints of `d₀` and `d₂`, then
`(v₁, v₃) ↦ (d₀' v₁, d₂' v₃)` is a formal adjoint of the differential `P = d₀ × d₂` of the folded
complex, for the orthogonal sums of the metrics. -/
private theorem integral_inner_prodMap
    (hd₀d₀' : ∀ u v, ∫ x, ⟪d₀ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₀' v x⟫_ℂ ∂μ)
    (hd₂d₂' : ∀ u v, ∫ x, ⟪d₂ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₂' v x⟫_ℂ ∂μ) (u v) :
    ∫ x, ⟪(inl₁₃ ∘ₗ d₀ ∘ₗ fst₀₂ + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, ((inl₀₂ ∘ₗ d₀') ∘ₗ fst₁₃ + (inr₀₂ ∘ₗ d₂') ∘ₗ snd₁₃) v x⟫_ℂ ∂μ :=
  ContMDiffSection.forall_integral_inner_add_eq
    (HermitianSum.integral_inner_inlLinearMap_comp
      (HermitianSum.integral_inner_comp_fstLinearMap hd₀d₀'))
    (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq
      (HermitianSum.integral_inner_inrLinearMap_comp
        (HermitianSum.integral_inner_comp_sndLinearMap hd₂d₂'))) u v

/-- **The folded operator of a complex of length three is elliptic exactly when the complex is.**
On a compact manifold, let `Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂) --d₂--> Γ(E₃)` be a complex,
`d₁ ∘ d₀ = 0` and `d₂ ∘ d₁ = 0`, of classical pseudodifferential operators of order `m` between
bundles with smooth Hermitian metrics, and `d₀'`, `d₁'`, `d₂'` formal adjoints of `d₀`, `d₁`, `d₂`
for a measure with a smooth positive density. The folded operator
`(u₀, u₂) ↦ (d₀ u₀ + d₁' u₂, d₂ u₂)` from `Γ(E₀ ⊕ E₂)` to `Γ(E₁ ⊕ E₃)` is elliptic of order `m`
exactly when, at every nonzero covector `ξ ∈ T*ₓM`, the symbol sequence
`0 → E₀ₓ --σ(d₀)--> E₁ₓ --σ(d₁)--> E₂ₓ --σ(d₂)--> E₃ₓ → 0` is exact. -/
theorem isSectionClassicalElliptic_inlLinearMap_comp_add_inrLinearMap_comp_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₁ E₁)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₂ E₂)
    (hE₃ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₃ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₃ E₃)
    (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₂ : d₂ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₀d₀' : ∀ u v, ∫ x, ⟪d₀ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₀' v x⟫_ℂ ∂μ)
    (hd₁d₁' : ∀ u v, ∫ x, ⟪d₁ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₁' v x⟫_ℂ ∂μ)
    (hd₂d₂' : ∀ u v, ∫ x, ⟪d₂ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₂' v x⟫_ℂ ∂μ)
    (hd : d₁ ∘ₗ d₀ = 0) (hd' : d₂ ∘ₗ d₁ = 0) :
    IsSectionClassicalElliptic m
        (inl₁₃ ∘ₗ (d₀ ∘ₗ fst₀₂ + d₁' ∘ₗ snd₀₂) + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Injective (sectionClassicalPrincipalSymbol m d₀ x ξ) ∧
          Function.Exact (sectionClassicalPrincipalSymbol m d₀ x ξ)
            (sectionClassicalPrincipalSymbol m d₁ x ξ) ∧
          Function.Exact (sectionClassicalPrincipalSymbol m d₁ x ξ)
            (sectionClassicalPrincipalSymbol m d₂ x ξ) ∧
          Function.Surjective (sectionClassicalPrincipalSymbol m d₂ x ξ) := by
  have hPP' := integral_inner_prodMap (μ := μ) hd₀d₀' hd₂d₂'
  have hQQ' := integral_inner_inrLinearMap_comp_comp_fstLinearMap (μ := μ) (E₀ := E₀) (V₀ := V₀)
    (E₃ := E₃) (V₃ := V₃) hd₁d₁'
  rw [inlLinearMap_comp_add_inrLinearMap_comp_eq, isSectionClassicalElliptic_add_iff_exact hμ
    (HermitianSum.isContMDiffRiemannianBundle hE₀ hE₂)
    (HermitianSum.isContMDiffRiemannianBundle hE₁ hE₃) (prodMap_mem hd₀ hd₂)
    (inrLinearMap_comp_comp_fstLinearMap_mem hd₁) hPP' hQQ'
    (inrLinearMap_comp_comp_fstLinearMap_comp_prodMap hd)
    (prodMap_comp_inrLinearMap_comp_comp_fstLinearMap hd')]
  refine forall_congr' fun x ↦ forall_congr' fun ξ ↦ forall_congr' fun hξ ↦ ?_
  -- Conjugating by the identifications `HermitianSum.toProd x` of the fibres with products does
  -- not change exactness; what remains is the exactness of the folded symbol sequence.
  rw [sectionClassicalPrincipalSymbol_prodMap hd₀ hd₂ hξ,
    sectionClassicalPrincipalSymbol_inrLinearMap_comp_comp_fstLinearMap hd₁ hξ,
    LinearEquiv.symm_comp_comp_exact_iff_exact, LinearEquiv.symm_comp_comp_exact_iff_exact,
    LinearMap.exact_inr_comp_comp_fst_prodMap_iff, LinearMap.exact_prodMap_inr_comp_comp_fst_iff]
  tauto

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization (V₀ × V₂) (π (V₀ × V₂) (HermitianSum ℂ E₀ E₂))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ (V₀ × V₂)}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization (V₁ × V₃) (π (V₁ × V₃) (HermitianSum ℂ E₁ E₃))}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ (V₁ × V₃)}

namespace IsSectionClassicalElliptic

/-- **The index of the folded operator of a complex of length three is its Euler characteristic.**
On a compact manifold, let `Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂) --d₂--> Γ(E₃)` be a complex,
`d₁ ∘ d₀ = 0` and `d₂ ∘ d₁ = 0`, of classical pseudodifferential operators of order `m > 0`
between bundles with smooth Hermitian metrics, and `d₀'`, `d₁'`, `d₂'` formal adjoints of `d₀`,
`d₁`, `d₂` for a measure `μ` with a smooth positive density. If the folded operator
`D (u₀, u₂) = (d₀ u₀ + d₁' u₂, d₂ u₂)` from `Γ(E₀ ⊕ E₂)` to `Γ(E₁ ⊕ E₃)` is elliptic, then for
every real `s` the index of its extension `H^s(M; E₀ ⊕ E₂) → H^{s - m}(M; E₁ ⊕ E₃)` is the Euler
characteristic

`dim ker d₀ - dim (ker d₁ ⧸ range d₀) + dim (ker d₂ ⧸ range d₁) - dim (Γ(E₃) ⧸ range d₂)`

of the complex of smooth sections. -/
theorem index_sectionChartSobolevExtension_inlLinearMap_comp_add_inrLinearMap_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₁ E₁)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₂ E₂)
    (hE₃ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₃ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₃ E₃)
    (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₂ : d₂ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₀d₀' : ∀ u v, ∫ x, ⟪d₀ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₀' v x⟫_ℂ ∂μ)
    (hd₁d₁' : ∀ u v, ∫ x, ⟪d₁ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₁' v x⟫_ℂ ∂μ)
    (hd₂d₂' : ∀ u v, ∫ x, ⟪d₂ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₂' v x⟫_ℂ ∂μ)
    (hd : d₁ ∘ₗ d₀ = 0) (hd' : d₂ ∘ₗ d₁ = 0)
    (hD : IsSectionClassicalElliptic m
      (inl₁₃ ∘ₗ (d₀ ∘ₗ fst₀₂ + d₁' ∘ₗ snd₀₂) + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂)) (hm : 0 < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        (inl₁₃ ∘ₗ (d₀ ∘ₗ fst₀₂ + d₁' ∘ₗ snd₀₂) + inr₁₃ ∘ₗ d₂ ∘ₗ snd₀₂) s (s - m)).index =
      Module.finrank ℂ (LinearMap.ker d₀) -
        Module.finrank ℂ
          (LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) +
        Module.finrank ℂ
          (LinearMap.ker d₂ ⧸ (LinearMap.range d₁).comap (LinearMap.ker d₂).subtype) -
        Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₃, E₃⟯ ⧸ LinearMap.range d₂) := by
  have hP := prodMap_mem hd₀ hd₂
  have hQ := inrLinearMap_comp_comp_fstLinearMap_mem (E₀ := E₀) (V₀ := V₀) (E₃ := E₃) (V₃ := V₃)
    hd₁
  have hPP' := integral_inner_prodMap (μ := μ) hd₀d₀' hd₂d₂'
  have hQQ' := integral_inner_inrLinearMap_comp_comp_fstLinearMap (μ := μ) (E₀ := E₀) (V₀ := V₀)
    (E₃ := E₃) (V₃ := V₃) hd₁d₁'
  have hQP := inrLinearMap_comp_comp_fstLinearMap_comp_prodMap (d₂ := d₂) hd
  have hPQ := prodMap_comp_inrLinearMap_comp_comp_fstLinearMap (d₀ := d₀) hd'
  have hE := HermitianSum.isContMDiffRiemannianBundle hE₀ hE₂
  have hF := HermitianSum.isContMDiffRiemannianBundle hE₁ hE₃
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Both cohomology groups of the folded complex are finite dimensional.
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hF hE
    hQ hQQ'
  rw [inlLinearMap_comp_add_inrLinearMap_comp_eq] at hD ⊢
  obtain ⟨hΔE, hΔF⟩ :=
    (isSectionClassicalElliptic_add_iff_comp_add_comp hμ hE hF hP hQ hPP' hQQ' hQP hPQ).1 hD
  have := hΔE.finiteDimensional_ker_quotient_range hμ hE hQ hQ' hP hP' hQQ' hPP' hPQ hm
  have := hΔF.finiteDimensional_ker_quotient_range hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm
  -- The index is the Euler characteristic of the folded complex, whose even and odd cohomology
  -- are `H⁰ × H²` and `H¹ × H³`.
  rw [hD.index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient hμ hE hF
    hP hQ hPP' hQQ' hQP hPQ hm hψ hρψ hφ hχφ s, finrank_ker_prodMap_quotient_range,
    finrank_ker_inrLinearMap_comp_comp_fstLinearMap_quotient_range]
  push_cast
  ring

end IsSectionClassicalElliptic

end LengthThree

end TauCeti
