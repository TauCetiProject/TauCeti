/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.BundleMap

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
They transfer to the action on distributional sections as follows. Choose smooth fibre metrics on
`E` and `F` invariant under multiplication by `i` and a Riemannian metric on `M`, with Riemannian
density `ρ`, and let `Q : Γ(F) → Γ(E)` be the formal adjoint of `P`, a classical pseudodifferential
operator of order `m`, elliptic when `P` is
(`TauCeti.isSectionClassicalElliptic_iff_of_isFormalAdjoint`).
The density transpose of `P` is `Q` read through the bundle isomorphisms `v ↦ ⟪v, ·⟫ ρ` of `E` and
`F` with their dual-density bundles
(`TauCeti.BundleTest.densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`), so
`P u` is the transpose `S ↦ S ∘ Q` applied to `u` read as a functional on the tests of `E`, read
back as a distributional section of `F`
(`TauCeti.BundleTest.exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`). Smooth
bundle isomorphisms do not change local `H^{s,p}`
regularity (`TauCeti.BundleTest.isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (3.1)–(3.8) (the `H^{s,p}` estimates and elliptic regularity).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace CompactConvergenceCLM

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

/-- On the local `H^{s,p}` scale, the action of `P` on distributional sections of `E` behaves like
the transpose by an operator `Q : Γ(F) → Γ(E)` of the same order, elliptic when `P` is, on
functionals on the tests of `E` corresponding to the distributional sections. -/
private theorem exists_isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hQ : Q ∈ sectionClassicalPseudodifferentialOperators m,
      (IsSectionClassicalElliptic m P → IsSectionClassicalElliptic m Q) ∧
      ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
          (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
        (∀ u s x, IsLocallyMemSobolevAt s p (e u) x ↔ IsLocallyMemSobolevAt s p u x) ∧
        ∀ u s x, IsLocallyMemSobolevAt s p
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
          IsLocallyMemSobolevAt s p (sectionPseudodifferentialDualCLM Q hQ (e u)) x := by
  obtain ⟨Q, hQ, hσ, ϕ, hϕ, ψ, hψ, hPu⟩ :=
    exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq hP
  refine ⟨Q, hQ, fun h ↦ by
    simpa only [isSectionClassicalElliptic_iff, isSectionClassicalEllipticAt_iff, hσ] using h, _,
    fun u s x ↦ isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff hϕ
      (contMDiff_bundle_symm ϕ hϕ) (fun x v ↦ (ϕ x).apply_symm_apply v) hp hp_top,
    fun u s x ↦ ?_⟩
  rw [hPu]
  exact isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff (contMDiff_bundle_symm ψ hψ)
    hψ (fun x v ↦ (ψ x).symm_apply_apply v) hp hp_top

/-- **Pseudodifferential operators lose their order on distributional sections.** Let
`1 < p < ∞`. If a distributional section `u` of `E` is `H^{s,p}` near `x`, then its image `P u`
under a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `H^{s - m,p}` near
`x`. -/
theorem IsLocallyMemSobolevAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemSobolevAt s p u x) :
    IsLocallyMemSobolevAt (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x := by
  obtain ⟨Q, hQ, -, e, he, hPe⟩ := exists_isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    hP hp hp_top
  exact (hPe u (s - m) x).2 (((he u s x).2 h).sectionPseudodifferentialDualCLM hQ hp hp_top)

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
    IsLocallyMemSobolevAt s p u x := by
  obtain ⟨Q, hQ, hQe, e, he, hPu⟩ := exists_isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    hP hp hp_top
  exact (he u s x).1 ((hQe hPe).isLocallyMemSobolevAt_of_sectionPseudodifferentialDualCLM hQ hp
    hp_top ((hPu u (s - m) x).1 h))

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
