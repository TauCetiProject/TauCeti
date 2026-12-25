/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual

/-!
# Left cancellation by an operator with injective principal symbol

Suppose that `P` acts between smooth real vector bundles and its principal symbol is injective
at every nonzero cotangent vector. On a positive-dimensional manifold without boundary,
`P ∘ Q = 0` then forces any finite-order differential operator `Q` to vanish. The operator `P`
itself can have nonzero solutions, for example parallel sections for a connection.

We first cancel the principal symbol at one covector. Varying the covector and using
`TauCeti.forall_sectionPrincipalSymbol_eq_zero_iff` lowers the order of `Q`. In order zero
the symbol at a single nonzero covector at each point detects the full value of `Q`.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  {m k : ℕ} {P : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F'', U⟯}
  {Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}

/-- At a covector where the symbol of the outer operator is injective, the inner
operator of a differential complex has vanishing principal symbol. -/
theorem sectionPrincipalSymbol_eq_zero_of_comp_eq_zero {x : M} (hx : I.IsInteriorPoint x)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) (h : P ∘ₗ Q = 0)
    {ξ : TangentSpace I x →L[ℝ] ℝ}
    (hξ : Function.Injective (sectionPrincipalSymbol I hx ⟨P, hP⟩ ξ)) :
    sectionPrincipalSymbol I hx ⟨Q, hQ⟩ ξ = 0 := by
  have hc := sectionPrincipalSymbol_comp_sectionPrincipalSymbol_eq_zero hx
    (P := ⟨P, hP⟩) (Q := ⟨Q, hQ⟩) h ξ
  refine LinearMap.ext fun v ↦ hξ ?_
  rw [LinearMap.zero_apply, map_zero]
  exact DFunLike.congr_fun hc v

/-- **Left cancellation for finite-order differential operators.** On a manifold of positive
dimension, an operator whose principal symbol is injective away from the zero section admits
no nonzero differential operator with image in its kernel. -/
theorem comp_eq_zero_iff_of_injective_sectionPrincipalSymbol [Nontrivial E]
    [BoundarylessManifold I M] (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k)
    (hσ : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Injective (sectionPrincipalSymbol I BoundarylessManifold.isInteriorPoint
        ⟨P, hP⟩ ξ)) :
    P ∘ₗ Q = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, LinearMap.comp_zero]⟩
  induction k with
  | zero =>
    refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
    have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace I x →L[ℝ] ℝ)
    have hz := sectionPrincipalSymbol_eq_zero_of_comp_eq_zero hx hP hQ h (hσ x ξ hξ)
    have he := sectionPrincipalSymbol_mvfderiv hx ⟨Q, hQ⟩ (covectorLift I hx ξ) s
    rw [mvfderiv_covectorLift, hz] at he
    simpa using he.symm
  | succ k ih =>
    apply ih
    refine (forall_sectionPrincipalSymbol_eq_zero_iff ⟨Q, hQ⟩).mp fun x ξ ↦ ?_
    by_cases hξ : ξ = 0
    · exact hξ.symm ▸ sectionPrincipalSymbol_zero_covector _ (Nat.succ_ne_zero k) ⟨Q, hQ⟩
    exact sectionPrincipalSymbol_eq_zero_of_comp_eq_zero _ hP hQ h (hσ x ξ hξ)

end TauCeti
