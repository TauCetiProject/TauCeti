/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import TauCeti.Topology.FiberBundle.Separation

/-!
# Left cancellation by an operator with injective principal symbol

Over a positive-dimensional finite-dimensional Hausdorff manifold, it suffices to
check the principal symbol of the outer operator at nonzero covectors over interior
points. Its injectivity forces the principal symbol of the inner operator to vanish
there. By polarization, every top iterated commutator then vanishes on the interior.
It vanishes on the boundary as well by continuity. This lowers the order of the inner
operator. At order zero a single nonzero covector detects the full value at each
interior point.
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

/-- **Left cancellation for finite-order differential operators.** On a positive-dimensional
finite-dimensional manifold, it suffices that the outer symbol be injective at nonzero
covectors over interior points. Continuity of the iterated commutator sections propagates
the vanishing to the boundary. -/
theorem comp_eq_zero_iff_of_injective_sectionPrincipalSymbol [Nontrivial E]
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k)
    (hσ : ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Injective (sectionPrincipalSymbol I hx ⟨P, hP⟩ ξ)) :
    P ∘ₗ Q = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, LinearMap.comp_zero]⟩
  have vanish (t : Cₛ^∞⟮I; F', W⟯) (ht : ∀ x, I.IsInteriorPoint x → t x = 0) : t = 0 := by
    have he := Continuous.ext_on (I.dense_interior_of_finiteDimensional (M := M))
      t.contMDiff.continuous (0 : Cₛ^∞⟮I; F', W⟯).contMDiff.continuous (fun x hx ↦ by
        change (⟨x, t x⟩ : TotalSpace F' W) = ⟨x, (0 : W x)⟩
        rw [ht x hx])
    exact ContMDiffSection.ext fun x ↦ TotalSpace.mk_injective x (congrFun he x)
  induction k with
  | zero =>
    refine LinearMap.ext fun s ↦ vanish _ fun x hx ↦ ?_
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace I x →L[ℝ] ℝ)
    have hz := sectionPrincipalSymbol_eq_zero_of_comp_eq_zero hx hP hQ h (hσ x hx ξ hξ)
    have he := sectionPrincipalSymbol_mvfderiv hx ⟨Q, hQ⟩ (covectorLift I hx ξ) s
    rw [mvfderiv_covectorLift, hz] at he
    simpa using he.symm
  | succ k ih =>
    apply ih
    let R : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ (k + 1) :=
      ⟨Q, hQ⟩
    refine (commutatorSymbol_eq_zero_iff R).mp ?_
    refine MultilinearMap.ext fun f ↦ LinearMap.ext fun s ↦ vanish _ fun x hx ↦ ?_
    have hz (ξ : TangentSpace I x →L[ℝ] ℝ) : sectionPrincipalSymbol I hx R ξ = 0 := by
      by_cases hξ : ξ = 0
      · exact hξ.symm ▸ sectionPrincipalSymbol_zero_covector hx (Nat.succ_ne_zero k) R
      exact sectionPrincipalSymbol_eq_zero_of_comp_eq_zero hx hP hQ h (hσ x hx ξ hξ)
    have hc : sectionCommutatorSymbol I hx R = 0 := by
      simpa using compMultilinearMap_sectionCommutatorSymbol_eq_of_apply_const
        hx R LinearMap.id 0 (by simp) (by simp [hz])
    rw [← sectionCommutatorSymbol_mvfderiv hx, hc]
    simp

end TauCeti
