/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Principal symbols under complexification of first-order bundle operators

Suppose a complex first-order differential operator on complexified bundles agrees with a real
first-order differential operator on the embedded real sections. Its classical principal symbol
at a nonzero real covector is `i` times the scalar extension of the geometric principal symbol
of the real operator. Accordingly, removing the factor `i` makes the symbol act on the real and
imaginary parts separately. Bijectivity at nonzero covectors is preserved and reflected, so the
real and complex operators are elliptic at the same points.

## Main declarations

* `TauCeti.sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining` compares the
  classical symbol on the complexified fibres with the geometric symbol on the real fibres.
* `TauCeti.isSectionClassicalEllipticAt_iff_of_complexification_intertwining` compares
  ellipticity at a point.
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

omit [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)] in
/-- The real inclusion of fibres intertwines the geometric principal symbols if the real
inclusion of sections intertwines the first-order operators. -/
theorem sectionPrincipalSymbol_one_tmul_of_intertwining
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 1}
    {P : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1}
    (h : ∀ s, (P : Γℂ⟮F, V⟯ →ₗ[ℝ] Γℂ⟮G, W⟯) (oneTmulLinearMap I₀ F ∞ V s) =
      oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s))
    (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint P ξ (1 ⊗ₜ[ℝ] v) =
      1 ⊗ₜ[ℝ] sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ v := by
  let f : C^∞⟮I₀, M; ℝ⟯ := covectorLift I₀ BoundarylessManifold.isInteriorPoint ξ
  have hf : mvfderiv I₀ f x = ξ := mvfderiv_covectorLift _ _
  obtain ⟨s, hs⟩ := ContMDiffSection.evalLinearMap_surjective (I := I₀) (F := F) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply] at hs
  rw [← hf, ← hs, ← oneTmulLinearMap_apply (IB := I₀) (F := F) s x,
    sectionPrincipalSymbol_mvfderiv_of_order_one, sectionPrincipalSymbol_mvfderiv_of_order_one,
    ← oneTmulLinearMap_smul_function, h, h, oneTmulLinearMap_apply, oneTmulLinearMap_apply,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul]

/-- For intertwined first-order operators, the classical symbol on the complexified bundle is
`i` times the scalar extension of the geometric symbol of the real operator. -/
theorem sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 1}
    {Q : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯}
    (hQ : Q ∈ differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1)
    (h : ∀ s, Q (oneTmulLinearMap I₀ F ∞ V s) =
      oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s))
    (x : M) {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 1 Q x ξ =
      Complex.I • (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ).baseChange
        ℂ := by
  have hreal (v : V x) : sectionClassicalPrincipalSymbol 1 Q x ξ (1 ⊗ₜ[ℝ] v) =
      (Complex.I • (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ).baseChange
        ℂ) (1 ⊗ₜ[ℝ] v) := by
    have hnorm := sectionClassicalPrincipalSymbol_apply_of_mem_differentialOperators
      hQ x hξ ((1 : ℂ) ⊗ₜ[ℝ] v)
    simp only [Nat.cast_one, pow_one] at hnorm
    rw [hnorm, sectionPrincipalSymbol_one_tmul_of_intertwining h, LinearMap.smul_apply,
      LinearMap.baseChange_tmul]
  refine TensorProduct.AlgebraTensorModule.ext fun z v ↦ ?_
  rw [show z ⊗ₜ[ℝ] v = z • ((1 : ℂ) ⊗ₜ[ℝ] v) by simp [TensorProduct.smul_tmul'],
    map_smul, map_smul, hreal]

/-- Removing the angular-frequency factor makes the classical symbol act by the real geometric
symbol independently on the real and imaginary parts of each fibre. -/
theorem sectionClassicalPrincipalSymbol_normalized_parts_of_intertwining
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 1}
    {Q : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯}
    (hQ : Q ∈ differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1)
    (h : ∀ s, Q (oneTmulLinearMap I₀ F ∞ V s) =
      oneTmulLinearMap I₀ G ∞ W ((D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) s))
    (x : M) {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (v : ℂ ⊗[ℝ] V x) :
    realPart (W x) ((-Complex.I) • sectionClassicalPrincipalSymbol 1 Q x ξ v) =
      sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ (realPart (V x) v) ∧
    imaginaryPart (W x) ((-Complex.I) • sectionClassicalPrincipalSymbol 1 Q x ξ v) =
      sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ
        (imaginaryPart (V x) v) := by
  rw [sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining hQ h x hξ,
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
  have hbij (ξ : TangentSpace I₀ x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
      Function.Bijective (sectionClassicalPrincipalSymbol 1 Q x ξ) ↔
      Function.Bijective (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ) := by
    rw [sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining hQ h x hξ]
    let σ := sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint D ξ
    change Function.Bijective ((fun w ↦ Complex.I • w) ∘ σ.baseChange ℂ) ↔ Function.Bijective σ
    refine ((MulAction.bijective (Units.mk0 Complex.I Complex.I_ne_zero)).of_comp_iff' _).trans ?_
    rw [LinearMap.baseChange_eq_lTensor, Function.Bijective, Function.Bijective,
      Module.FaithfullyFlat.lTensor_injective_iff_injective,
      Module.FaithfullyFlat.lTensor_surjective_iff_surjective]
  rw [isSectionClassicalEllipticAt_iff, isSectionEllipticAt_iff]
  exact ⟨fun h _ ξ hξ ↦ (hbij ξ hξ).1 (h ξ hξ),
    fun h ξ hξ ↦ (hbij ξ hξ).2 (h BoundarylessManifold.isInteriorPoint ξ hξ)⟩

end TauCeti
