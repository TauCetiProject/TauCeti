/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Folded
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum

/-!
# The Euler characteristic of an elliptic complex of length two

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
* for every real `s`, the index of `D : H^s(M; E₀ ⊕ E₂) → H^{s - m}(M; E₁)` is the Euler
  characteristic `dim H⁰ - dim H¹ + dim H²` of the complex
  (`index_sectionChartSobolevExtension_comp_fstLinearMap_add_comp_sndLinearMap`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`).

## The argument

The complex folds into the two-periodic complex

`Γ(E₀ ⊕ E₂) --P--> Γ(E₁) --Q--> Γ(E₀ ⊕ E₂)`, `P (u₀, u₂) = d₀ u₀`, `Q v = (0, d₁ v)`,

whose differentials compose to zero both ways. For the orthogonal sum of the metrics the formal
adjoints of `P` and `Q` are `P' v = (d₀' v, 0)` and `Q' (u₀, u₂) = d₁' u₂`, so `D = P + Q'` is the
folded operator of the two-periodic complex. The projections and inclusions of the direct sum are
bundle maps, of order `0`, with principal symbols the projections and inclusions of the fibres; so
the symbol sequences of the two-periodic complex are
`(0, σ(d₁)) : E₁ₓ → E₀ₓ ⊕ E₂ₓ` and `σ(d₀) ∘ pr₁ : E₀ₓ ⊕ E₂ₓ → E₁ₓ`. They are exact at `E₀ₓ ⊕ E₂ₓ`
exactly when `σ(d₀)` is injective and `σ(d₁)` surjective, and at `E₁ₓ` exactly when the symbol
sequence of the original complex is exact there. The two-periodic theorem
(`TauCeti.isSectionClassicalElliptic_add_iff_exact`) gives the first statement.

The cohomology of the folded complex is `ker P ⧸ range Q ≃ ker d₀ × (Γ(E₂) ⧸ range d₁)` at the even
place and `ker Q ⧸ range P = ker d₁ ⧸ range d₀` at the odd place, so the index of `D`, which is the
Euler characteristic `dim (ker P ⧸ range Q) - dim (ker Q ⧸ range P)` of the folded complex
(`index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient`, in the namespace
`TauCeti.IsSectionClassicalElliptic`),
is `dim H⁰ + dim H² - dim H¹`. All three spaces are finite dimensional, being cohomology groups
of an elliptic complex.

## Main results

* `TauCeti.HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators` and its
  analogues: the projections and inclusions of the sections of `E₀ ⊕ E₂` have order `0`;
  `TauCeti.HermitianSum.sectionClassicalPrincipalSymbol_fstLinearMap` and
  `TauCeti.HermitianSum.sectionClassicalPrincipalSymbol_inrLinearMap` give their principal
  symbols.
* `TauCeti.isSectionClassicalElliptic_comp_fstLinearMap_add_comp_sndLinearMap_iff`: the folded
  operator is elliptic exactly when the complex is.
* `index_sectionChartSobolevExtension_comp_fstLinearMap_add_comp_sndLinearMap`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: its index is the Euler characteristic of the complex.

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

/-! ### Projections and inclusions of a direct sum of Hermitian bundles -/

section HermitianSum

omit [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The projection `Γ(E₀ ⊕ E₂) → Γ(E₀)` is a classical pseudodifferential operator of order
`0`. -/
theorem HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (HermitianSum.fstLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The projection `Γ(E₀ ⊕ E₂) → Γ(E₂)` is a classical pseudodifferential operator of order
`0`. -/
theorem HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    HermitianSum.sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (HermitianSum.sndLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The inclusion `Γ(E₀) → Γ(E₀ ⊕ E₂)` is a classical pseudodifferential operator of order
`0`. -/
theorem HermitianSum.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    HermitianSum.inlLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (HermitianSum.inlLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The inclusion `Γ(E₂) → Γ(E₀ ⊕ E₂)` is a classical pseudodifferential operator of order
`0`. -/
theorem HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (HermitianSum.inrLinearMap_smul_function · ·)

variable {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}

/-- The projection `Γ(E₀ ⊕ E₂) → Γ(E₀)` has principal symbol of order `0` the projection of the
fibres at every nonzero covector. -/
theorem HermitianSum.sectionClassicalPrincipalSymbol_fstLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (HermitianSum.fstLinearMap E₀ E₂ V₀ V₂
        𝓘(ℝ, CoordinateSpace n) ∞) x ξ =
      LinearMap.fst ℂ (E₀ x) (E₂ x) ∘ₗ (HermitianSum.toProd x).toLinearMap :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul
    (HermitianSum.fstLinearMap_smul_function · ·) hξ fun _ ↦ by simp

/-- The inclusion `Γ(E₂) → Γ(E₀ ⊕ E₂)` has principal symbol of order `0` the inclusion of the
fibres at every nonzero covector. -/
theorem HermitianSum.sectionClassicalPrincipalSymbol_inrLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (HermitianSum.inrLinearMap E₀ E₂ V₀ V₂
        𝓘(ℝ, CoordinateSpace n) ∞) x ξ =
      (HermitianSum.toProd x).symm.toLinearMap ∘ₗ LinearMap.inr ℂ (E₀ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul
    (HermitianSum.inrLinearMap_smul_function · ·) hξ fun _ ↦ by simp

end HermitianSum

/-! ### Exactness of the folded symbol sequences -/

section Exact

variable {x : M} {A : Type*} [AddCommGroup A] [Module ℂ A] {f : E₀ x →ₗ[ℂ] A}
  {g : A →ₗ[ℂ] E₂ x}

omit [TopologicalSpace M] [T2Space M] [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The sequence `A --(0, g)--> E₀ₓ ⊕ E₂ₓ --f ∘ pr₁--> A` is exact exactly when `f` is injective and
`g` is surjective. -/
theorem HermitianSum.exact_comp_inr_comp_fst_iff :
    Function.Exact (((HermitianSum.toProd x).symm.toLinearMap ∘ₗ
        LinearMap.inr ℂ (E₀ x) (E₂ x)) ∘ₗ g)
        (f ∘ₗ LinearMap.fst ℂ (E₀ x) (E₂ x) ∘ₗ
          (HermitianSum.toProd (E₁ := E₀) (E₂ := E₂) x).toLinearMap) ↔
      Function.Injective f ∧ Function.Surjective g := by
  refine ⟨fun h ↦ ⟨(injective_iff_map_eq_zero f).2 fun a ha ↦ ?_, fun c ↦ ?_⟩,
    fun ⟨hf, hg⟩ y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := (h ((HermitianSum.toProd x).symm (a, 0))).1 (by simp [ha])
    simpa using (congrArg (fun w ↦ (HermitianSum.toProd x w).1) hz).symm
  · obtain ⟨z, hz⟩ := (h ((HermitianSum.toProd x).symm (0, c))).1 (by simp)
    exact ⟨z, by simpa using congrArg (fun w ↦ (HermitianSum.toProd x w).2) hz⟩
  · obtain ⟨z, hz⟩ := hg (HermitianSum.toProd x y).2
    have hy₁ : (HermitianSum.toProd x y).1 = 0 := hf (by simpa using hy)
    refine ⟨z, (HermitianSum.toProd x).injective ?_⟩
    ext <;> simp [hz, hy₁]
  · rintro ⟨z, rfl⟩
    simp

omit [TopologicalSpace M] [T2Space M] [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₂] in
/-- The sequence `E₀ₓ ⊕ E₂ₓ --f ∘ pr₁--> A --(0, g)--> E₀ₓ ⊕ E₂ₓ` is exact exactly when
`E₀ₓ --f--> A --g--> E₂ₓ` is. -/
theorem HermitianSum.exact_comp_fst_comp_inr_iff :
    Function.Exact (f ∘ₗ LinearMap.fst ℂ (E₀ x) (E₂ x) ∘ₗ
        (HermitianSum.toProd (E₁ := E₀) (E₂ := E₂) x).toLinearMap)
        (((HermitianSum.toProd x).symm.toLinearMap ∘ₗ LinearMap.inr ℂ (E₀ x) (E₂ x)) ∘ₗ g) ↔
      Function.Exact f g := by
  -- The first map has the range of `f`, since `pr₁` is surjective.
  have hsurj : Function.Surjective (LinearMap.fst ℂ (E₀ x) (E₂ x) ∘ₗ
      (HermitianSum.toProd (E₁ := E₀) (E₂ := E₂) x).toLinearMap) :=
    fun a ↦ ⟨(HermitianSum.toProd x).symm (a, 0), by simp⟩
  refine forall_congr' fun y ↦ ?_
  rw [LinearMap.coe_comp f, Set.range_comp, hsurj.range_eq, Set.image_univ]
  simp

end Exact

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
      rw [← inlLinearMap_fstLinearMap_add_inrLinearMap_sndLinearMap (u : Cₛ^∞⟮𝓘(ℝ,
        CoordinateSpace n); V₀ × V₂, HermitianSum E₀ E₂⟯), h₁, map_zero, zero_add,
        LinearMap.comp_apply]
      exact congrArg _ hv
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

variable [MeasurableSpace M] {μ : Measure M}

/-- The two-periodic complex `Γ(E₀ ⊕ E₂) --P--> Γ(E₁) --Q--> Γ(E₀ ⊕ E₂)` folded from
`Γ(E₀) --d₀--> Γ(E₁) --d₁--> Γ(E₂)`, with the formal adjoints of `P` and `Q`. -/
private theorem foldedComplex
    (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₀d₀' : ∀ u v, ∫ x, ⟪d₀ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₀' v x⟫_ℂ ∂μ)
    (hd₁d₁' : ∀ u v, ∫ x, ⟪d₁ u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d₁' v x⟫_ℂ ∂μ)
    (hd : d₁ ∘ₗ d₀ = 0) :
    let P := d₀ ∘ₗ HermitianSum.fstLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞
    let Q := HermitianSum.inrLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ d₁
    let P' := HermitianSum.inlLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∘ₗ d₀'
    let Q' := d₁' ∘ₗ HermitianSum.sndLinearMap E₀ E₂ V₀ V₂ 𝓘(ℝ, CoordinateSpace n) ∞
    P ∈ sectionClassicalPseudodifferentialOperators m ∧
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
      (∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) ∧
      (∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) ∧
      Q ∘ₗ P = 0 ∧ P ∘ₗ Q = 0 := by
  intro P Q P' Q'
  refine ⟨?_, ?_, fun u v ↦ ?_, fun u v ↦ ?_, ?_, ?_⟩
  · simpa using comp_mem_sectionClassicalPseudodifferentialOperators hd₀
      HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators
  · simpa using comp_mem_sectionClassicalPseudodifferentialOperators
      HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators hd₁
  · refine (hd₀d₀' _ v).trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    simp [P', HermitianSum.inner_apply]
  · refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans (hd₁d₁' u _)
    simp [Q, HermitianSum.inner_apply]
  · simp only [P, Q, LinearMap.comp_assoc]
    rw [← LinearMap.comp_assoc _ d₀ d₁, hd, LinearMap.zero_comp, LinearMap.comp_zero]
  · simp only [P, Q, LinearMap.comp_assoc]
    rw [← LinearMap.comp_assoc d₁, HermitianSum.fstLinearMap_comp_inrLinearMap,
      LinearMap.zero_comp, LinearMap.comp_zero]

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
  obtain ⟨hP, hQ, hPP', hQQ', hQP, hPQ⟩ := foldedComplex hd₀ hd₁ hd₀d₀' hd₁d₁' hd
  rw [isSectionClassicalElliptic_add_iff_exact hμ
    (HermitianSum.isContMDiffRiemannianBundle hE₀ hE₂) hE₁ hP hQ hPP' hQQ' hQP hPQ]
  refine forall_congr' fun x ↦ forall_congr' fun ξ ↦ forall_congr' fun hξ ↦ ?_
  -- The symbols of the folded complex are `σ(d₀) ∘ pr₁` and `(0, σ(d₁))`.
  have hσP := sectionClassicalPrincipalSymbol_comp hd₀
    (HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators (E₂ := E₂)
      (V₂ := V₂)) x ξ
  have hσQ := sectionClassicalPrincipalSymbol_comp
    (HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators (E₀ := E₀)
      (V₀ := V₀)) hd₁ x ξ
  rw [add_zero, HermitianSum.sectionClassicalPrincipalSymbol_fstLinearMap hξ] at hσP
  rw [zero_add, HermitianSum.sectionClassicalPrincipalSymbol_inrLinearMap hξ] at hσQ
  rw [hσP, hσQ]
  rw [HermitianSum.exact_comp_inr_comp_fst_iff, HermitianSum.exact_comp_fst_comp_inr_iff]
  tauto

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization (V₀ × V₂) (π (V₀ × V₂) (HermitianSum E₀ E₂))}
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
  obtain ⟨hP, hQ, hPP', hQQ', hQP, hPQ⟩ := foldedComplex hd₀ hd₁ hd₀d₀' hd₁d₁' hd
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

end TauCeti
