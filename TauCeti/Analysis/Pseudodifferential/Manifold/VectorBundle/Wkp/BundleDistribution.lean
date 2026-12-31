/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Wkp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Continuous
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# The action on `W^{k,p}` sections is the action on distributional sections

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a compact
manifold `M` modelled on `ℝⁿ`, `n ≠ 0`, and let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m`. For `1 < p < ∞` and natural numbers with `l + m ≤ k`, the operator `P` acts

* as a bounded operator `W^{k,p}(E) → W^{l,p}(F)`, the extension of `P` by continuity from the
  smooth sections (`TauCeti.sectionWkpExtension`);
* on all distributional sections of `E`, through its density transpose
  (`ContinuousLinearMap.extendBundleDistributionCLM`).

An element of a Sobolev space is determined by its distributional section
(`TauCeti.SobolevSection.toBundleDistribution`). This file proves that the two actions agree. Both
are continuous when tested on a fixed dual-density test, and they agree on the smooth sections,
which are dense in `W^{k,p}(E)`. So `P u = f` holds between elements of the Sobolev spaces exactly
when it holds in the sense of distributions.

## Main results

* `TauCeti.toBundleDistribution_sectionWkpExtension`: the distributional section of the image of
  `u ∈ W^{k,p}(E)` is the image under `P` of the distributional section of `u`.
* `TauCeti.sectionWkpExtension_apply_eq_iff`: the extension sends `u` to `f` exactly when `P u = f`
  as distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` estimates of pseudodifferential operators).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace TauCeti

open BundleTest SobolevSection

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k l : ℕ}

/-- **The action on `W^{k,p}` sections is the action on distributional sections.** For a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, `1 < p < ∞` and `l + m ≤ k`, the
distributional section of the image of `u ∈ W^{k,p}(E)` under the extension
`W^{k,p}(E) → W^{l,p}(F)` of `P` is the image under `P` of the distributional section of `u`. -/
theorem toBundleDistribution_sectionWkpExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hkl : l + m ≤ k) (u : SobolevSection A volume p k) :
    toBundleDistribution B volume p l (sectionWkpExtension A B P k l u) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (toBundleDistribution A volume p k u) := by
  ext ψ
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply]
  -- Tested on `ψ`, both sides are continuous in `u`, and they agree on the smooth sections.
  refine congrFun ((denseRange_ofContMDiffSection_comp_ofLE A volume p k hp_top).equalizer
    ((continuous_toBundleDistribution_apply ψ).comp (sectionWkpExtension A B P k l).continuous)
    (continuous_toBundleDistribution_apply
      ((sectionPseudodifferentialCLM P hP).densityTranspose ψ)) (funext fun s ↦ ?_)) u
  simp only [Function.comp_apply, LinearMap.comp_apply]
  rw [sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl,
    toBundleDistribution_eq_ofSection (chartValueL_ofContMDiffSection_ae B volume p l _),
    toBundleDistribution_eq_ofSection (chartValueL_ofContMDiffSection_ae A volume p k _),
    ← ContinuousLinearMap.extendBundleDistributionCLM_apply]
  simpa only [ContMDiffSection.ofLE_eq_mk, ContMDiffSection.coeFn_mk] using (DFunLike.congr_fun
    (extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection hP s) ψ).symm

/-- **Equations between `W^{k,p}` sections are equations between distributional sections.** For a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, `1 < p < ∞` and `l + m ≤ k`,
the extension `W^{k,p}(E) → W^{l,p}(F)` of `P` sends `u` to `f` exactly when the distributional
section of `f` is the image under `P` of that of `u`. -/
theorem sectionWkpExtension_apply_eq_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hkl : l + m ≤ k) {u : SobolevSection A volume p k} {f : SobolevSection B volume p l} :
    sectionWkpExtension A B P k l u = f ↔
      toBundleDistribution B volume p l f =
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
          (toBundleDistribution A volume p k u) := by
  rw [← toBundleDistribution_sectionWkpExtension A B hP hp hp_top hkl, eq_comm,
    toBundleDistribution_injective.eq_iff]

end TauCeti
