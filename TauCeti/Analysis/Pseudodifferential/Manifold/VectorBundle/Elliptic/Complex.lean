/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Laplacian
import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

/-!
# Laplacians of elliptic complexes of pseudodifferential operators

Let `M` be a manifold modelled on `ℝⁿ` with a measure `μ` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`), and let `E`, `F` and `G` be smooth complex vector bundles of
finite rank over `M`, whose fibres carry smooth real inner products invariant under multiplication
by `i`. Consider classical pseudodifferential operators

`Γ(E) --d₀--> Γ(F) --d₁--> Γ(G)`

of a common order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`) forming a complex,
`d₁ ∘ d₀ = 0`, or more generally with `d₁ ∘ d₀` of order `2 m - 1`, and properly supported formal
adjoints `δ₀ : Γ(F) → Γ(E)` and `δ₁ : Γ(G) → Γ(F)` for `μ` (`LinearMap.IsFormalAdjoint`). Their
**Laplacian** at `F` is

`Δ = d₀ δ₀ + δ₁ d₁ : Γ(F) → Γ(F)`,

for the de Rham complex the Hodge Laplacian `d d* + d* d`. It is a classical pseudodifferential
operator of order `2 m`
(`TauCeti.comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`), whose principal symbol is
`σ(d₀) σ(d₀)* + σ(d₁)* σ(d₁)`, the adjoints taken for the inner products of the fibres
(`TauCeti.sectionClassicalPrincipalSymbol_comp_add_comp`). The principal symbols form a complex
`E_x → F_x → G_x` at every covector `ξ`
(`TauCeti.sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem_sub_one`), and the
finite-dimensional Laplacian of such a complex is invertible exactly when the complex is exact
(`ContinuousLinearMap.exact_iff_isInvertible_hodgeLaplacian`). Hence `Δ` is elliptic at `x`
exactly when `E_x → F_x → G_x` is exact at every nonzero covector `ξ ∈ T*ₓM`
(`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`, and
`TauCeti.isSectionClassicalElliptic_comp_add_comp_iff` over all of `M`): the complex is
**elliptic** at `F` exactly when its Laplacian there is elliptic. That an exact symbol complex gives
an elliptic Laplacian needs no hypothesis on `d₁ ∘ d₀`, since the Laplacian of an exact sequence is
injective (`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`,
`TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact`).

On a compact manifold the smooth solutions of `Δ u = 0`, the **harmonic sections**, are the
sections with `δ₀ u = 0` and `d₁ u = 0`, by integration by parts
(`TauCeti.ker_comp_add_comp`); they need not be zero, as the constant functions on a closed manifold
show for the de Rham complex in degree `0`. For an elliptic complex they form a finite-dimensional
space (`TauCeti.finiteDimensional_ker_comp_add_comp`), since an elliptic operator has a parametrix
inverting it modulo operators of negative order.

## Main results

* `TauCeti.comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`: the Laplacian has
  order `2 m`.
* `TauCeti.sectionClassicalPrincipalSymbol_comp_add_comp`: its principal symbol.
* `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`,
  `TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`: the Laplacian is elliptic exactly when
  the symbol complex is exact at every nonzero covector.
* `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`,
  `TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact`: an exact symbol complex gives an
  elliptic Laplacian, for any `d₁ ∘ d₀`.
* `TauCeti.ker_comp_add_comp`: on a compact manifold, the harmonic sections are the common kernel
  of `δ₀` and `d₁`.
* `TauCeti.finiteDimensional_ker_comp_add_comp`: for an elliptic complex on a compact manifold,
  the harmonic sections form a finite-dimensional space.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and their Laplacians).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (elliptic complexes and harmonic sections).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ U G]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {m : ℝ}
  {d₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {δ₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {d₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {δ₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### The Laplacian and its principal symbol -/

section Symbol

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
  (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m)
  (hδ₀ : IsSectionProperlySupported δ₀) (hδ₁ : IsSectionProperlySupported δ₁)
  (hdδ₀ : (d₀.restrictScalars ℝ).IsFormalAdjoint (δ₀.restrictScalars ℝ) μ)
  (hdδ₁ : (d₁.restrictScalars ℝ).IsFormalAdjoint (δ₁.restrictScalars ℝ) μ)

include hμ hE hF hG hd₀ hd₁ hδ₀ hδ₁ hdδ₀ hdδ₁

/-- **The Laplacian of a complex has twice the order.** If `d₀ : Γ(E) → Γ(F)` and
`d₁ : Γ(F) → Γ(G)` are classical pseudodifferential operators of order `m` with properly supported
formal adjoints `δ₀` and `δ₁`, then the Laplacian `d₀ δ₀ + δ₁ d₁` at `F` has order `2 m`. -/
theorem comp_add_comp_mem_sectionClassicalPseudodifferentialOperators :
    d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁ ∈ sectionClassicalPseudodifferentialOperators (2 * m) := by
  rw [two_mul]
  exact add_mem (comp_mem_sectionClassicalPseudodifferentialOperators hd₀
      (mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hd₀ hδ₀ hdδ₀))
    (comp_mem_sectionClassicalPseudodifferentialOperators
      (mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hF hG hd₁ hδ₁ hdδ₁)
      hd₁)

/-- **The principal symbol of the Laplacian.** Under the hypotheses of
`TauCeti.comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`, the principal symbol of
order `2 m` of `d₀ δ₀ + δ₁ d₁` is `σ(d₀) σ(δ₀) + σ(δ₁) σ(d₁)`, where `σ(δ₀)` and `σ(δ₁)` are the
adjoints of `σ(d₀)` and `σ(d₁)`
(`TauCeti.adjoint_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`). -/
theorem sectionClassicalPrincipalSymbol_comp_add_comp (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (2 * m) (d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁) x ξ =
      sectionClassicalPrincipalSymbol m d₀ x ξ ∘ₗ sectionClassicalPrincipalSymbol m δ₀ x ξ +
        sectionClassicalPrincipalSymbol m δ₁ x ξ ∘ₗ sectionClassicalPrincipalSymbol m d₁ x ξ := by
  have hδ₀m := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hd₀ hδ₀
    hdδ₀
  have hδ₁m := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hF hG hd₁ hδ₁
    hdδ₁
  rw [two_mul, sectionClassicalPrincipalSymbol_add
      (comp_mem_sectionClassicalPseudodifferentialOperators hd₀ hδ₀m)
      (comp_mem_sectionClassicalPseudodifferentialOperators hδ₁m hd₁),
    sectionClassicalPrincipalSymbol_comp hd₀ hδ₀m, sectionClassicalPrincipalSymbol_comp hδ₁m hd₁]

/-- The principal symbol of the Laplacian `d₀ δ₀ + δ₁ d₁`, as a real operator on the fibre, is the
finite-dimensional Laplacian (`ContinuousLinearMap.hodgeLaplacian`) of the principal symbols of
`d₀` and `d₁`. -/
private theorem coe_hodgeLaplacian_eq_sectionClassicalPrincipalSymbol_comp_add_comp (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) [FiniteDimensional ℝ (E x)]
    [FiniteDimensional ℝ (F x)] [FiniteDimensional ℝ (G x)] :
    ⇑((LinearMap.toContinuousLinearMap
        ((sectionClassicalPrincipalSymbol m d₀ x ξ).restrictScalars ℝ)).hodgeLaplacian
      (LinearMap.toContinuousLinearMap
        ((sectionClassicalPrincipalSymbol m d₁ x ξ).restrictScalars ℝ))) =
      sectionClassicalPrincipalSymbol (2 * m) (d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁) x ξ := by
  ext v
  rw [sectionClassicalPrincipalSymbol_comp_add_comp hμ hE hF hG hd₀ hd₁ hδ₀ hδ₁ hdδ₀ hdδ₁,
    ContinuousLinearMap.hodgeLaplacian_apply,
    adjoint_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ hE hF hd₀ hδ₀ hdδ₀,
    adjoint_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ hF hG hd₁ hδ₁ hdδ₁]
  simp

/-- **Exact symbol complexes give elliptic Laplacians.** Let `d₀ : Γ(E) → Γ(F)` and
`d₁ : Γ(F) → Γ(G)` be classical pseudodifferential operators of order `m` with properly supported
formal adjoints `δ₀` and `δ₁`. If the symbol complex `σ(d₀)(x, ξ) : E_x → F_x`,
`σ(d₁)(x, ξ) : F_x → G_x` is exact at every nonzero covector `ξ`, then the Laplacian
`d₀ δ₀ + δ₁ d₁` is elliptic of order `2 m` at `x`. -/
theorem isSectionClassicalEllipticAt_comp_add_comp_of_exact (x : M)
    (hexact : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m d₀ x ξ)
        (sectionClassicalPrincipalSymbol m d₁ x ξ)) :
    IsSectionClassicalEllipticAt (2 * m) (d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁) x := by
  refine isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  have := VectorBundle.finiteDimensional ℂ U G x
  have : FiniteDimensional ℝ (E x) := Module.Finite.trans ℂ (E x)
  have : FiniteDimensional ℝ (F x) := Module.Finite.trans ℂ (F x)
  have : FiniteDimensional ℝ (G x) := Module.Finite.trans ℂ (G x)
  -- The Laplacian of an exact sequence of finite-dimensional spaces is injective, hence
  -- bijective.
  have hinj := ContinuousLinearMap.injective_hodgeLaplacian
    (LinearMap.toContinuousLinearMap ((sectionClassicalPrincipalSymbol m d₀ x ξ).restrictScalars ℝ))
    (LinearMap.toContinuousLinearMap ((sectionClassicalPrincipalSymbol m d₁ x ξ).restrictScalars ℝ))
    (hexact ξ hξ)
  rw [coe_hodgeLaplacian_eq_sectionClassicalPrincipalSymbol_comp_add_comp hμ hE hF hG hd₀ hd₁ hδ₀
    hδ₁ hdδ₀ hdδ₁] at hinj
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **Exact symbol complexes give elliptic Laplacians.** Under the hypotheses of
`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, if the symbol complex
`E_x → F_x → G_x` is exact at every nonzero covector `ξ ∈ T*ₓM`, at every point `x`, then the
Laplacian `d₀ δ₀ + δ₁ d₁` is elliptic of order `2 m`. -/
theorem isSectionClassicalElliptic_comp_add_comp_of_exact
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m d₀ x ξ)
        (sectionClassicalPrincipalSymbol m d₁ x ξ)) :
    IsSectionClassicalElliptic (2 * m) (d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁) :=
  isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_comp_add_comp_of_exact hμ
    hE hF hG hd₀ hd₁ hδ₀ hδ₁ hdδ₀ hdδ₁ x (hexact x)

/-- **Elliptic complexes have elliptic Laplacians, and conversely.** Let `d₀ : Γ(E) → Γ(F)` and
`d₁ : Γ(F) → Γ(G)` be classical pseudodifferential operators of order `m` such that `d₁ ∘ d₀` has
order `2 m - 1`, for instance a complex, with properly supported formal adjoints `δ₀` and `δ₁`.
Then the Laplacian `d₀ δ₀ + δ₁ d₁` is elliptic of order `2 m` at `x` exactly when the symbol
complex `σ(d₀)(x, ξ) : E_x → F_x`, `σ(d₁)(x, ξ) : F_x → G_x` is exact at every nonzero
covector `ξ`. -/
theorem isSectionClassicalEllipticAt_comp_add_comp_iff
    (hd : d₁ ∘ₗ d₀ ∈ sectionClassicalPseudodifferentialOperators (2 * m - 1)) (x : M) :
    IsSectionClassicalEllipticAt (2 * m) (d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁) x ↔
      ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
        Function.Exact (sectionClassicalPrincipalSymbol m d₀ x ξ)
          (sectionClassicalPrincipalSymbol m d₁ x ξ) := by
  rw [isSectionClassicalEllipticAt_iff]
  refine forall₂_congr fun ξ _ ↦ ?_
  -- The fibres are finite-dimensional real inner product spaces.
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  have := VectorBundle.finiteDimensional ℂ U G x
  have : FiniteDimensional ℝ (E x) := Module.Finite.trans ℂ (E x)
  have : FiniteDimensional ℝ (F x) := Module.Finite.trans ℂ (F x)
  have : FiniteDimensional ℝ (G x) := Module.Finite.trans ℂ (G x)
  -- The principal symbols of `d₀` and `d₁` as real operators between the fibres; those of `δ₀`
  -- and `δ₁` are their adjoints.
  set A : E x →L[ℝ] F x :=
    LinearMap.toContinuousLinearMap ((sectionClassicalPrincipalSymbol m d₀ x ξ).restrictScalars ℝ)
  set B : F x →L[ℝ] G x :=
    LinearMap.toContinuousLinearMap ((sectionClassicalPrincipalSymbol m d₁ x ξ).restrictScalars ℝ)
  have hBA : B ∘L A = 0 := by
    have h := sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem_sub_one hd₁ hd₀
      (by rwa [← two_mul]) x ξ
    ext v
    simpa [A, B] using LinearMap.congr_fun h v
  have hexact := A.exact_iff_isInvertible_hodgeLaplacian B hBA
  rw [ContinuousLinearMap.isInvertible_iff_bijective,
    coe_hodgeLaplacian_eq_sectionClassicalPrincipalSymbol_comp_add_comp hμ hE hF hG hd₀ hd₁ hδ₀
      hδ₁ hdδ₀ hdδ₁] at hexact
  simpa [A, B] using hexact.symm

/-- **Elliptic complexes have elliptic Laplacians, and conversely.** Under the hypotheses of
`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`, the Laplacian `d₀ δ₀ + δ₁ d₁` is elliptic
of order `2 m` exactly when the symbol complex `E_x → F_x → G_x` is exact at every nonzero covector
`ξ ∈ T*ₓM`, at every point `x`. -/
theorem isSectionClassicalElliptic_comp_add_comp_iff
    (hd : d₁ ∘ₗ d₀ ∈ sectionClassicalPseudodifferentialOperators (2 * m - 1)) :
    IsSectionClassicalElliptic (2 * m) (d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Exact (sectionClassicalPrincipalSymbol m d₀ x ξ)
          (sectionClassicalPrincipalSymbol m d₁ x ξ) := by
  simp only [isSectionClassicalElliptic_iff,
    isSectionClassicalEllipticAt_comp_add_comp_iff hμ hE hF hG hd₀ hd₁ hδ₀ hδ₁ hdδ₀ hdδ₁ hd]

end Symbol

/-! ### Harmonic sections on a compact manifold -/

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] in
/-- **Harmonic sections.** On a compact manifold, if `δ₀` is a formal adjoint of `d₀ : Γ(E) → Γ(F)`
and `δ₁` one of `d₁ : Γ(F) → Γ(G)` for a measure `μ` with a smooth positive density, then the
smooth sections `u` of `F` with `(d₀ δ₀ + δ₁ d₁) u = 0` are exactly those with `δ₀ u = 0` and
`d₁ u = 0`. -/
theorem ker_comp_add_comp [CompactSpace M] [BorelSpace M]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hdδ₀ : (d₀.restrictScalars ℝ).IsFormalAdjoint (δ₀.restrictScalars ℝ) μ)
    (hdδ₁ : (d₁.restrictScalars ℝ).IsFormalAdjoint (δ₁.restrictScalars ℝ) μ) :
    LinearMap.ker (d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁) = LinearMap.ker δ₀ ⊓ LinearMap.ker d₁ := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := U) (V := G)
  ext u
  simpa using hdδ₀.comp_add_comp_apply_eq_zero_iff hdδ₁ u

/-- **Harmonic sections of an elliptic complex form a finite-dimensional space.** On a compact
manifold, under the hypotheses of `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, if
the symbol complex
`E_x → F_x → G_x` is exact at every nonzero covector, then the smooth solutions of
`(d₀ δ₀ + δ₁ d₁) u = 0`, which are the sections with `δ₀ u = 0` and `d₁ u = 0`
(`TauCeti.ker_comp_add_comp`), form a finite-dimensional complex vector space. -/
theorem finiteDimensional_ker_comp_add_comp [CompactSpace M]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hd₀ : d₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hd₁ : d₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (hδ₀ : IsSectionProperlySupported δ₀) (hδ₁ : IsSectionProperlySupported δ₁)
    (hdδ₀ : (d₀.restrictScalars ℝ).IsFormalAdjoint (δ₀.restrictScalars ℝ) μ)
    (hdδ₁ : (d₁.restrictScalars ℝ).IsFormalAdjoint (δ₁.restrictScalars ℝ) μ)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m d₀ x ξ)
        (sectionClassicalPrincipalSymbol m d₁ x ξ)) :
    FiniteDimensional ℂ (LinearMap.ker (d₀ ∘ₗ δ₀ + δ₁ ∘ₗ d₁)) := by
  -- The Laplacian is elliptic, so it has a parametrix `Q` with `Q Δ - 1` of order `-1`.
  have hΔ := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hμ hE hF hG hd₀ hd₁ hδ₀
    hδ₁ hdδ₀ hdδ₁
  have hΔe := isSectionClassicalElliptic_comp_add_comp_of_exact hμ hE hF hG hd₀ hd₁ hδ₀ hδ₁ hdδ₀
    hdδ₁ hexact
  obtain ⟨Q, -, hQ⟩ :=
    hΔe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hΔ
  exact finiteDimensional_ker_of_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (hQ 1).2 (by norm_num)

end TauCeti
