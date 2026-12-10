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
# Geometric principal symbols under complexification

Let `D : Γ(V) → Γ(W)` be a real differential operator of order at most `m` between smooth real
vector bundles, and `P : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` a differential operator of order at most `m`
between the complexified bundles which agrees with `D` on the real sections: `P (1 ⊗ s) = 1 ⊗ D s`
(for instance the complexification `ContMDiffSection.complexifyLinearMap D`). Since the real
inclusion `s ↦ 1 ⊗ s` commutes with multiplication by real functions, it intertwines the iterated
commutators of `P` and of `D` with any real function, hence their geometric principal symbols:

`σ_geom(P)(ξ) (1 ⊗ v) = 1 ⊗ σ_geom(D)(ξ) v`

(`TauCeti.sectionPrincipalSymbol_one_tmul_of_intertwining`).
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

/-- The real inclusion of fibres intertwines the geometric principal symbols of order `m` if the
real inclusion of sections intertwines the operators. -/
theorem sectionPrincipalSymbol_one_tmul_of_intertwining {m : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m}
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Γℂ⟮F, V⟯ Γℂ⟮G, W⟯ m}
    (h : ∀ s, (P : Γℂ⟮F, V⟯ →ₗ[ℝ] Γℂ⟮G, W⟯) (oneTmulLinearMap I F ∞ V s) =
      oneTmulLinearMap I G ∞ W ((D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯) s))
    {x : M} (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx P ξ (1 ⊗ₜ[ℝ] v) =
      1 ⊗ₜ[ℝ] sectionPrincipalSymbol I hx D ξ v := by
  let f : C^∞⟮I, M; ℝ⟯ := covectorLift I hx ξ
  have hf : mvfderiv I f x = ξ := mvfderiv_covectorLift _ _
  obtain ⟨s, hs⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply] at hs
  -- The real inclusion commutes with multiplication by `f`, so it intertwines the `m`-fold
  -- commutators with `f` of `P` and of `D`.
  have hcomm : ((smulCommutator ℝ f ^ m) (P : Γℂ⟮F, V⟯ →ₗ[ℝ] Γℂ⟮G, W⟯)) ∘ₗ
      oneTmulLinearMap I F ∞ V = oneTmulLinearMap I G ∞ W ∘ₗ
        (smulCommutator ℝ f ^ m) (D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯) := by
    have hl := smulCommutator_pow_comp_comp (σ := LinearMap.id) (a := f)
      (fun s ↦ oneTmulLinearMap_smul_function f s) (fun _ ↦ rfl)
      (P : Γℂ⟮F, V⟯ →ₗ[ℝ] Γℂ⟮G, W⟯) m
    have hr := smulCommutator_pow_comp_comp (ρ := LinearMap.id) (a := f) (fun _ ↦ rfl)
      (fun s ↦ oneTmulLinearMap_smul_function f s) (D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯) m
    simp only [LinearMap.id_comp, LinearMap.comp_id] at hl hr
    rw [← hl, ← hr]
    exact congrArg _ (LinearMap.ext h)
  rw [← hf, ← hs, ← oneTmulLinearMap_apply (IB := I) (F := F) s x,
    sectionPrincipalSymbol_mvfderiv, sectionPrincipalSymbol_mvfderiv, ← LinearMap.comp_apply,
    hcomm, LinearMap.comp_apply, oneTmulLinearMap_apply, TensorProduct.tmul_smul]

end TauCeti
