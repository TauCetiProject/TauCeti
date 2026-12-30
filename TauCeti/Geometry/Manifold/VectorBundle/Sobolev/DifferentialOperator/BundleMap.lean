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

Let `D : Γ(V) → Γ(V')` and `D' : Γ(W) → Γ(W')` be differential operators between smooth real vector
bundles of finite rank over a σ-compact manifold, and let `τ : V → W` and `τ' : V' → W'` be smooth
bundle maps. If `D' (τ v) = τ' (D v)` for all smooth sections `v` of `V`, then the same identity
holds between the extensions of `D` and `D'` to Sobolev spaces and the actions of `τ` and `τ'` on
Sobolev sections, as smooth sections are dense in `H^s(V)`. For bundle isomorphisms, given as
equivalences of the modules of smooth sections, see
`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv`.

## Main results

* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_sobolevMapCLM_of_forall`:
  intertwining relations between two differential operators and smooth bundle maps extend from
  smooth sections to Sobolev spaces.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')]
  [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)] [∀ x, TopologicalSpace (W' x)]
  [∀ x, IsTopologicalAddGroup (W' x)] [∀ x, ContinuousSMul ℝ (W' x)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, E)]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (A' : SquareChartPartition ι' 𝓘(ℝ, E) (F' →L[ℝ] ℝ)
    (fun x ↦ V' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B' : SquareChartPartition κ' 𝓘(ℝ, E) (G' →L[ℝ] ℝ)
    (fun x ↦ W' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {D : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G', W'⟯} {m m' : ℕ} {s t : ℝ}

/-- **Intertwining relations extend to Sobolev spaces.** Let `D : Γ(V) → Γ(V')` and
`D' : Γ(W) → Γ(W')` be differential operators, and let `τ : V → W` and `τ' : V' → W'` be smooth
bundle maps with `D' (τ v) = τ' (D v)` for every smooth section `v` of `V`. Then the same relation
holds between the extensions `H^s(V) → H^t(V')` of `D` and `H^s(W) → H^t(W')` of `D'` and the
actions of `τ` and `τ'` on Sobolev sections. -/
theorem sobolevDifferentialOperatorCLM_sobolevMapCLM_of_forall
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); G, W⟯
      Cₛ^∞⟮𝓘(ℝ, E); G', W'⟯ m')
    {τ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] G, fun x ↦ V x →L[ℝ] W x⟯}
    {τ' : Cₛ^∞⟮𝓘(ℝ, E); F' →L[ℝ] G', fun x ↦ V' x →L[ℝ] W' x⟯}
    (hτ : ∀ v, D' (τ.clmApply v) = τ'.clmApply (D v)) (h : t + m ≤ s) (h' : t + m' ≤ s)
    (u : A.sobolevSpace s) :
    B.sobolevDifferentialOperatorCLM B' hD' h' (A.sobolevMapCLM B τ.contMDiff s u) =
      A'.sobolevMapCLM B' τ'.contMDiff t (A.sobolevDifferentialOperatorCLM A' hD h u) :=
  congrFun ((A.denseRange_ofContMDiffSection s).equalizer
    ((B.sobolevDifferentialOperatorCLM B' hD' h').continuous.comp
      (A.sobolevMapCLM B τ.contMDiff s).continuous)
    ((A'.sobolevMapCLM B' τ'.contMDiff t).continuous.comp
      (A.sobolevDifferentialOperatorCLM A' hD h).continuous)
    (funext fun v ↦ by
      simp only [Function.comp_apply, sobolevMapCLM_contMDiff_ofContMDiffSection,
        sobolevDifferentialOperatorCLM_ofContMDiffSection, hτ])) u

end TauCeti.SquareChartPartition
