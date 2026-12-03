/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Principal symbols under complexification of first-order bundle operators

Suppose a complex first-order differential operator on complexified bundles agrees with a real
first-order differential operator on the embedded real sections. Its classical principal symbol
at a real covector is `i` times the scalar extension of the geometric principal symbol
of the real operator. Accordingly, removing the factor `i` makes the symbol act on the real and
imaginary parts separately. Bijectivity at nonzero covectors is preserved and reflected, so the
real and complex operators are elliptic at the same points.

## Main declarations

* `TauCeti.sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining` compares the
  classical symbol on the complexified fibres with the geometric symbol on the real fibres,
  including at the zero covector.
* `TauCeti.isSectionClassicalEllipticAt_iff_of_complexification_intertwining` compares
  ellipticity at a point.
* `TauCeti.exact_sectionClassicalPrincipalSymbol_iff_of_complexification_intertwining` compares
  exactness of symbol sequences at a covector, as needed for elliptic complexes.
* `TauCeti.complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators`: the
  complexification of a real differential operator of order at most `k` is a classical
  pseudodifferential operator of order `k`.
-/

public noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "Γℂ⟮" F ", " V "⟯" => Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

/-- For intertwined first-order operators, the classical symbol on the complexified bundle is
`i` times the scalar extension of the geometric symbol of the real operator. -/
theorem sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 1}
    {Q : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯}
    (hQ : Q ∈ differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1)
    (h : ∀ s, Q (oneTmulLinearMap I₀ F ∞ V s) =
      oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s))
    (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol 1 Q x ξ =
      Complex.I • (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ).baseChange
        ℂ := by
  by_cases hξ : ξ = 0
  · subst ξ
    simp
  have hreal (v : V x) : sectionClassicalPrincipalSymbol 1 Q x ξ (1 ⊗ₜ[ℝ] v) =
      (Complex.I • (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ).baseChange
        ℂ) (1 ⊗ₜ[ℝ] v) := by
    have hnorm := sectionClassicalPrincipalSymbol_apply_of_mem_differentialOperators
      hQ x hξ ((1 : ℂ) ⊗ₜ[ℝ] v)
    simp only [Nat.cast_one, pow_one] at hnorm
    have hR : ∀ s, (Q.restrictScalars ℝ) (oneTmulLinearMap I₀ F ∞ V s) =
        oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s) := by
      simpa only [LinearMap.coe_restrictScalars] using h
    rw [hnorm, sectionPrincipalSymbol_one_tmul_of_intertwining
      (P := ⟨Q.restrictScalars ℝ, restrictScalars_mem_differentialOperators_of_complex hQ⟩) hR
      BoundarylessManifold.isInteriorPoint, LinearMap.smul_apply, LinearMap.baseChange_tmul]
  refine TensorProduct.AlgebraTensorModule.ext fun z v ↦ ?_
  rw [show z ⊗ₜ[ℝ] v = z • ((1 : ℂ) ⊗ₜ[ℝ] v) by simp [TensorProduct.smul_tmul'],
    map_smul, map_smul, hreal]

/-- After removing the angular-frequency factor, the real part is the real geometric symbol
applied to the real part of the vector. -/
theorem realPart_neg_I_smul_sectionClassicalPrincipalSymbol_of_intertwining
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 1}
    {Q : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯}
    (hQ : Q ∈ differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1)
    (h : ∀ s, Q (oneTmulLinearMap I₀ F ∞ V s) =
      oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s))
    (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ) (v : ℂ ⊗[ℝ] V x) :
    realPart (W x) ((-Complex.I) • sectionClassicalPrincipalSymbol 1 Q x ξ v) =
      sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ (realPart (V x) v) := by
  rw [sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining hQ h x ξ,
    LinearMap.smul_apply, smul_smul]
  simp

/-- After removing the angular-frequency factor, the imaginary part is the real geometric
symbol applied to the imaginary part of the vector. -/
theorem imaginaryPart_neg_I_smul_sectionClassicalPrincipalSymbol_of_intertwining
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 1}
    {Q : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯}
    (hQ : Q ∈ differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1)
    (h : ∀ s, Q (oneTmulLinearMap I₀ F ∞ V s) =
      oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s))
    (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ) (v : ℂ ⊗[ℝ] V x) :
    imaginaryPart (W x) ((-Complex.I) • sectionClassicalPrincipalSymbol 1 Q x ξ v) =
      sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ
        (imaginaryPart (V x) v) := by
  rw [sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining hQ h x ξ,
    LinearMap.smul_apply, smul_smul]
  simp

/-- Ellipticity at a point of the complex operator is equivalent to ellipticity of its real
operator when the two are intertwined by the real inclusion. -/
theorem isSectionClassicalEllipticAt_iff_of_complexification_intertwining
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 1}
    {Q : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯}
    (hQ : Q ∈ differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1)
    (h : ∀ s, Q (oneTmulLinearMap I₀ F ∞ V s) =
      oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s))
    (x : M) :
    IsSectionClassicalEllipticAt 1 Q x ↔ IsSectionEllipticAt D x := by
  have hbij (ξ : TangentSpace I₀ x →L[ℝ] ℝ) :
      Function.Bijective (sectionClassicalPrincipalSymbol 1 Q x ξ) ↔
      Function.Bijective (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ) := by
    rw [sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining hQ h x ξ]
    let σ := sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ
    let e := LinearEquiv.smulOfNeZero ℂ (ℂ ⊗[ℝ] W x) Complex.I Complex.I_ne_zero
    have he : Complex.I • σ.baseChange ℂ = e.toLinearMap ∘ₗ σ.baseChange ℂ := by
      refine LinearMap.ext fun v ↦ ?_
      simp [e]
    rw [he, LinearMap.coe_comp]
    refine (e.bijective.of_comp_iff' _).trans ?_
    rw [LinearMap.baseChange_eq_lTensor, Module.FaithfullyFlat.lTensor_bijective_iff_bijective]
  rw [isSectionClassicalEllipticAt_iff, isSectionEllipticAt_iff]
  exact ⟨fun h _ ξ hξ ↦ (hbij ξ).1 (h ξ hξ),
    fun h ξ hξ ↦ (hbij ξ).2 (h BoundarylessManifold.isInteriorPoint ξ hξ)⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- **Complexified differential operators are classical pseudodifferential operators.** The
complexification of a real differential operator of order at most `k` between real bundles is a
classical pseudodifferential operator of order `k` between the complexified bundles. -/
theorem complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators {k : ℕ}
    {D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k) :
    ContMDiffSection.complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators k :=
  mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (ContMDiffSection.complexifyLinearMap_mem_differentialOperators hD)

/-- **Exactness of symbol sequences under complexification.** For two pairs of intertwined
first-order operators `D : Γ(V) → Γ(W)`, `D' : Γ(W) → Γ(U)` and `Q`, `Q'` on the complexified
bundles, the classical symbol sequence `σ(Q)(x, ξ)`, `σ(Q')(x, ξ)` is exact exactly when the
geometric symbol sequence `σ(D)(ξ)`, `σ(D')(ξ)` of the real operators is, at every covector `ξ`.
The factor `i` of the Fourier convention does not affect exactness, and complexification
preserves and reflects it since `ℂ` is faithfully flat over `ℝ`. -/
theorem exact_sectionClassicalPrincipalSymbol_iff_of_complexification_intertwining
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
    [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
    [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, IsComplexificationTopology (U x)]
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 1}
    {D' : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; K, U⟯ 1}
    {Q : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯} {Q' : Γℂ⟮G, W⟯ →ₗ[ℂ] Γℂ⟮K, U⟯}
    (hQ : Q ∈ differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1)
    (hQ' : Q' ∈ differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ Γℂ⟮G, W⟯ Γℂ⟮K, U⟯ 1)
    (h : ∀ s, Q (oneTmulLinearMap I₀ F ∞ V s) =
      oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s))
    (h' : ∀ s, Q' (oneTmulLinearMap I₀ G ∞ W s) =
      oneTmulLinearMap I₀ K ∞ U ((D' : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; K, U⟯) s))
    (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ) :
    Function.Exact (sectionClassicalPrincipalSymbol 1 Q x ξ)
        (sectionClassicalPrincipalSymbol 1 Q' x ξ) ↔
      Function.Exact (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ)
        (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D' ξ) := by
  rw [sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining hQ h x ξ,
    sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining hQ' h' x ξ]
  set σ := sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ
  set σ' := sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D' ξ
  -- Multiplication by `i` is an isomorphism, applied before `σ` and after `σ'`.
  let e := LinearEquiv.smulOfNeZero ℂ (ℂ ⊗[ℝ] V x) Complex.I Complex.I_ne_zero
  let e' := LinearEquiv.smulOfNeZero ℂ (ℂ ⊗[ℝ] U x) Complex.I Complex.I_ne_zero
  have he : Complex.I • σ.baseChange ℂ = σ.baseChange ℂ ∘ₗ e.toLinearMap :=
    LinearMap.ext fun v ↦ by simp [e]
  have he' : Complex.I • σ'.baseChange ℂ = e'.toLinearMap ∘ₗ σ'.baseChange ℂ :=
    LinearMap.ext fun v ↦ by simp [e']
  rw [he, he', LinearEquiv.precomp_exact_iff_exact, LinearEquiv.postcomp_exact_iff_exact,
    LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact ℝ ℂ σ σ'

end TauCeti
