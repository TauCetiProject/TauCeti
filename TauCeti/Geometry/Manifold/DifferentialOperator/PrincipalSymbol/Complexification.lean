/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Geometric principal symbols under first-order complexification

If two smooth section operators intertwine the real inclusion into complexified sections,
their first-order geometric symbols intertwine the real inclusion on every interior fibre.
-/

public noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]

local notation "Γℂ⟮" F ", " V "⟯" => Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

/-- The real inclusion of fibres intertwines the geometric principal symbols if the real
inclusion of sections intertwines the first-order operators. -/
theorem sectionPrincipalSymbol_one_tmul_of_intertwining
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 1}
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ 1}
    (h : ∀ s, (P : Γℂ⟮F, V⟯ →ₗ[ℝ] Γℂ⟮G, W⟯) (oneTmulLinearMap I F ∞ V s) =
      oneTmulLinearMap I G ∞ W ((D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯) s))
    {x : M} (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx P ξ (1 ⊗ₜ[ℝ] v) =
      1 ⊗ₜ[ℝ] sectionPrincipalSymbol I hx D ξ v := by
  let f : C^∞⟮I, M; ℝ⟯ := covectorLift I hx ξ
  have hf : mvfderiv I f x = ξ := mvfderiv_covectorLift _ _
  obtain ⟨s, hs⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply] at hs
  rw [← hf, ← hs, ← oneTmulLinearMap_apply (IB := I) (F := F) s x]
  rw [sectionPrincipalSymbol_mvfderiv_of_order_one, sectionPrincipalSymbol_mvfderiv_of_order_one]
  rw [← oneTmulLinearMap_smul_function, h, h]
  simp only [oneTmulLinearMap_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul]

end TauCeti
