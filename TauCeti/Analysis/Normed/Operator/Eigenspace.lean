/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Involution

/-!
# Restricting families of bounded operators to eigenspaces

An operator `T` intertwining continuous linear endomorphisms `σE` and `σF` of normed spaces
restricts to an operator `ContinuousLinearMap.restrictEigenspace` between their `μ`-eigenspaces.
The restriction does not increase the operator norm, so restricting a continuous family of
intertwining operators gives a continuous family (`ContinuousOn.restrictEigenspace`).
Eigenspaces of continuous endomorphisms are closed, so the restriction of a compact operator is
compact (`IsCompactOperator.restrictEigenspace`).
-/

public section

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X] {σE : E →L[𝕜] E}
  {σF : F →L[𝕜] F} {T : X → E →L[𝕜] F} {s : Set X}

/-- Restricting a family of operators intertwining `σE` and `σF` to `μ`-eigenspaces preserves
continuity: restriction does not increase the operator norm of differences. -/
theorem ContinuousOn.restrictEigenspace (hT : ContinuousOn T s)
    (hTσ : ∀ x, (T x).comp σE = σF.comp (T x)) (μ : 𝕜) :
    ContinuousOn (fun x ↦ (T x).restrictEigenspace (hTσ x) μ) s := by
  have hle (x y : X) : ‖(T x).restrictEigenspace (hTσ x) μ - (T y).restrictEigenspace (hTσ y) μ‖ ≤
      ‖T x - T y‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simpa using (T x - T y).le_opNorm v
  intro x hx
  have hTx := hT x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at hTx ⊢
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hle y x) hTx

/-- The restriction of a compact operator intertwining `σE` and `σF` to `μ`-eigenspaces is
compact, since the eigenspace of `σF` is closed. -/
theorem IsCompactOperator.restrictEigenspace {K : E →L[𝕜] F} (hK : IsCompactOperator K)
    (hKσ : K.comp σE = σF.comp K) (μ : 𝕜) : IsCompactOperator (K.restrictEigenspace hKσ μ) := by
  -- The restriction is `K` on the eigenspace of `σE`, with values in the closed eigenspace of `σF`.
  have hcod := (hK.comp_clm (Module.End.eigenspace (σE : Module.End 𝕜 E) μ).subtypeL).codRestrict
    (fun x ↦ by
      simpa only [Function.comp_apply, Submodule.subtypeL_apply,
        K.coe_restrictEigenspace_apply] using (K.restrictEigenspace hKσ μ x).property)
    (ContinuousLinearMap.isClosed_eigenspace σF μ)
  convert hcod using 1
  exact funext fun x ↦ Subtype.ext (K.coe_restrictEigenspace_apply hKσ μ x)

/-- If `B - A` is compact and `A` and `B` intertwine `σE` and `σF`, the difference of their
restrictions to `μ`-eigenspaces is compact. -/
theorem IsCompactOperator.restrictEigenspace_sub {A B : E →L[𝕜] F}
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B) (μ : 𝕜) :
    IsCompactOperator ⇑(B.restrictEigenspace hBσ μ - A.restrictEigenspace hAσ μ) := by
  have hσ : (B - A).comp σE = σF.comp (B - A) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hAσ, hBσ]
  convert hK.restrictEigenspace hσ μ using 1
  exact funext fun x ↦ Subtype.ext (by simp)
