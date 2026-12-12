/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose.LocalRegularity

/-!
# Local `H^{s,p}` regularity of pseudodifferential operators on distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. It acts on the distributional sections of `E`
(`TauCeti.BundleDistribution`) through its density transpose,
`T ↦ T ∘ Pᵗ` (`ContinuousLinearMap.extendBundleDistributionCLM`), extending its action on smooth
sections (`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection`).
This file proves that this action loses `m` orders of local `H^{s,p}` regularity, and no more when
`P` is elliptic, for every real `s` and `1 < p < ∞`:

* `IsLocallyMemSobolevAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM` (in the
  namespace `TauCeti.BundleTest`): if a distributional section `u` of `E` is `H^{s,p}` near `x`,
  then `P u` is `H^{s - m,p}` near `x`;
* `TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_of_extendBundleDistributionCLM`
  (**local elliptic regularity**): if `P` is elliptic and `P u` is `H^{s - m,p}` near `x`, then `u`
  is `H^{s,p}` near `x`;
* `TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_extendBundleDistributionCLM_iff`: the
  two together.

The corresponding statements for the transpose action `T ↦ T ∘ P` on functionals on the bundle
tests of `F` are `TauCeti.BundleTest.IsLocallyMemSobolevAt.sectionPseudodifferentialDualCLM` and
`TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_sectionPseudodifferentialDualCLM_iff`.
They transfer to the action on distributional sections because, for any invariant notion of local
regularity such as being `H^{s,p}` near a point, `P u` behaves like the transpose of a functional
with the regularity of `u` by a classical pseudodifferential operator `Q : Γ(F) → Γ(E)` of order
`m`, elliptic when `P` is (`TauCeti.BundleTest.exists_isLocallyAt_extendBundleDistributionCLM_iff`,
with `Q` a formal adjoint of `P`; packaged as
`TauCeti.BundleTest.IsLocallyAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM` and
`TauCeti.IsSectionClassicalElliptic.isLocallyAt_of_extendBundleDistributionCLM`). The Besov and
Hölder–Zygmund counterparts are in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (3.1)–(3.8) (the `H^{s,p}` estimates and elliptic regularity).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal CompactConvergenceCLM

namespace TauCeti.BundleTest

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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Pseudodifferential operators lose their order on distributional sections.** Let
`1 < p < ∞`. If a distributional section `u` of `E` is `H^{s,p}` near `x`, then its image `P u`
under a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `H^{s - m,p}` near
`x`. -/
theorem IsLocallyMemSobolevAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemSobolevAt s p u x) :
    IsLocallyMemSobolevAt (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x :=
  isLocallyMemSobolevAt_def.2 <| (isLocallyMemSobolevAt_def.1 h
    ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt (s - m) hp hp_top)
    fun _ hQ _ hT ↦ isLocallyMemSobolevAt_def.1 <|
      (isLocallyMemSobolevAt_def.2 hT).sectionPseudodifferentialDualCLM hQ hp hp_top

end TauCeti.BundleTest

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest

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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Local elliptic regularity of distributional sections.** On a σ-compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`,
and let `1 < p < ∞`. If the image `P u` of a distributional section `u` of `E` is `H^{s - m,p}`
near a point `x`, then `u` is `H^{s,p}` near `x`. -/
theorem isLocallyMemSobolevAt_of_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemSobolevAt (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x) :
    IsLocallyMemSobolevAt s p u x :=
  isLocallyMemSobolevAt_def.2 <| hPe.isLocallyAt_of_extendBundleDistributionCLM hP
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt (s - m) hp hp_top)
    (fun _ hQ hQe _ hT ↦ isLocallyMemSobolevAt_def.1 <|
      hQe.isLocallyMemSobolevAt_of_sectionPseudodifferentialDualCLM hQ hp hp_top
        (isLocallyMemSobolevAt_def.2 hT))
    (isLocallyMemSobolevAt_def.1 h)

/-- **Elliptic operators lose exactly their order on distributional sections.** On a σ-compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`, and let `1 < p < ∞`. A distributional section `u` of `E` is `H^{s,p}` near
`x` exactly when `P u` is `H^{s - m,p}` near `x`. -/
theorem isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M} :
    IsLocallyMemSobolevAt (s - m) p
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
      IsLocallyMemSobolevAt s p u x :=
  ⟨hPe.isLocallyMemSobolevAt_of_extendBundleDistributionCLM hP hp hp_top,
    fun h ↦ h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hP hp hp_top⟩

end TauCeti.IsSectionClassicalElliptic
