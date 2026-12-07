/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.Distribution

/-!
# The Sobolev extension of a pseudodifferential operator acts on distributional sections

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles of finite rank over `M`, and let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m`. There are two ways to let `P` act beyond smooth sections:

* on the Sobolev spaces `H^s(M; E)` of chart readings (`TauCeti.sectionChartSobolevSpace`), by
  continuity from smooth inputs: `P` extends to `H^s(M; E) → H^q(M; F)` for `q ≤ s - m`
  (`TauCeti.sectionChartSobolevExtension`), the operator on which its Fredholm and index theory is
  built;
* on all distributional sections, by duality: `T ↦ T ∘ Pᵗ` for the density transpose `Pᵗ` of `P`
  (`ContinuousLinearMap.extendBundleDistributionCLM`,
  `TauCeti.BundleTest.isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM`).

This file proves that the two agree. The elements of `H^s(M; E)` are distributional sections
(`TauCeti.sectionChartSobolevToBundleDistribution`, injective by
`TauCeti.sectionChartSobolevToBundleDistribution_injective`), and the distributional section of the
Sobolev extension of `P` applied to `x ∈ H^s(M; E)` is `P` applied to the distributional section of
`x` (`TauCeti.sectionChartSobolevToBundleDistribution_sectionChartSobolevExtension`). Both sides
pair with a dual-density test continuously in `x`, and on smooth sections both are the
distributional section of `P u`
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection`), which are
dense in `H^s(M; E)`.

So a statement about distributional sections, such as distributional elliptic regularity, applies
to the Sobolev extension, and conversely an equation `P x = y` between elements of the Sobolev
spaces is the distributional equation between their distributional sections, not a statement about
smooth inputs only.

## Main results

* `TauCeti.sectionChartSobolevToBundleDistribution_sectionChartSobolevExtension`: the Sobolev
  extension of `P` and its action on distributional sections agree on `H^s(M; E)`.
* `TauCeti.sectionChartSobolevExtension_apply_eq_iff`: `P x = y` in `H^q(M; F)` exactly when `P`
  sends the distributional section of `x` to that of `y`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators on manifolds acting on distributional sections and on Sobolev
  spaces).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections on compact manifolds).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W} {s q : ℝ}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

/-- **The Sobolev extension of a pseudodifferential operator is its distributional action.** On a
compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m` and `q ≤ s - m`. For every `x ∈ H^s(M; E)`, the distributional section of
the Sobolev extension `P x ∈ H^q(M; F)` (`TauCeti.sectionChartSobolevExtension`) is the action
`T ↦ T ∘ Pᵗ` of `P` on the distributional section of `x`. -/
theorem sectionChartSobolevToBundleDistribution_sectionChartSobolevExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hq : q ≤ s - m)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevToBundleDistribution he' φ t' χ hχ b' hφ hχφ q
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q x) =
      (BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ s x) := by
  ext θ
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply]
  -- Both sides pair with `θ` continuously in `x`, and agree on the dense smooth sections.
  refine congrFun ((sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure.equalizer
    ((continuous_sectionChartSobolevToBundleDistribution_apply hφ hχφ q θ).comp
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q).continuous)
    (continuous_sectionChartSobolevToBundleDistribution_apply hψ hρψ s _)
    (funext fun u ↦ ?_)) x
  simp only [Function.comp_apply]
  rw [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ hq,
    sectionChartSobolevToBundleDistribution_toSectionChartSobolevSpace,
    sectionChartSobolevToBundleDistribution_toSectionChartSobolevSpace,
    ← ContinuousLinearMap.extendBundleDistributionCLM_apply,
    BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection hP]

/-- **Sobolev solutions are distributional solutions.** On a compact manifold of positive
dimension, for a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`,
`q ≤ s - m`, `x ∈ H^s(M; E)` and `y ∈ H^q(M; F)`, the Sobolev extension sends `x` to `y` exactly
when `P` sends the distributional section of `x` to that of `y`. -/
theorem sectionChartSobolevExtension_apply_eq_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hq : q ≤ s - m)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s)
    (y : sectionChartSobolevSpace he' φ t' χ hχ b' q) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q x = y ↔
      (BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
          (sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ s x) =
        sectionChartSobolevToBundleDistribution he' φ t' χ hχ b' hφ hχφ q y := by
  rw [← sectionChartSobolevToBundleDistribution_sectionChartSobolevExtension (t := t) (hρ := hρ)
    (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ hP hq,
    (sectionChartSobolevToBundleDistribution_injective (t := t') (hρ := hχ) (b := b') hφ hχφ
      q).eq_iff]

end TauCeti
