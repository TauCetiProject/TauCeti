/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic

/-!
# Differential operators and smooth bundle maps on Sobolev spaces

Let `D : Γ(V) → Γ(W)` be a differential operator of order at most `m` between smooth real vector
bundles of finite rank over a σ-compact manifold, and let `τ` and `τ'` be smooth bundle endomorphisms
of `V` and `W`. If `D (τ v) = τ' (D v)` for all smooth sections `v`, then the same identity holds
for the extension `H^s(V) → H^t(W)` of `D` and the actions of `τ` and `τ'` on Sobolev sections, as
smooth sections are dense in `H^s(V)`.

## Main results

* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_sobolevMapCLM_of_forall`:
  intertwining relations between a differential operator and smooth bundle endomorphisms extend
  from smooth sections to Sobolev spaces.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {D : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {m : ℕ} {s t : ℝ}

/-- **Intertwining relations extend to Sobolev spaces.** If a differential operator
`D : Γ(V) → Γ(W)` satisfies `D (τ v) = τ' (D v)` on smooth sections, for smooth bundle
endomorphisms `τ` of `V` and `τ'` of `W`, then its extension `H^s(V) → H^t(W)` intertwines the
actions of `τ` and `τ'` on Sobolev sections. -/
theorem sobolevDifferentialOperatorCLM_sobolevMapCLM_of_forall
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    {τ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}
    {τ' : Cₛ^∞⟮𝓘(ℝ, E); G →L[ℝ] G, fun x ↦ W x →L[ℝ] W x⟯}
    (hτ : ∀ v, D (τ.clmApply v) = τ'.clmApply (D v)) (h : t + m ≤ s) (u : A.sobolevSpace s) :
    A.sobolevDifferentialOperatorCLM B hD h (A.sobolevMapCLM A τ.contMDiff s u) =
      B.sobolevMapCLM B τ'.contMDiff t (A.sobolevDifferentialOperatorCLM B hD h u) := by
  refine DFunLike.congr_fun (DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
    ((A.sobolevDifferentialOperatorCLM B hD h).comp (A.sobolevMapCLM A τ.contMDiff s)).continuous
    ((B.sobolevMapCLM B τ'.contMDiff t).comp (A.sobolevDifferentialOperatorCLM B hD h)).continuous
    (funext fun v ↦ ?_)) u
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, sobolevMapCLM_ofContMDiffSection,
    sobolevDifferentialOperatorCLM_ofContMDiffSection]
  exact congrArg (B.ofContMDiffSection t) (hτ v)

end TauCeti.SquareChartPartition
