/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleMap

/-!
# Local regularity of pseudodifferential operators on distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. It acts on the distributional sections of `E`
(`TauCeti.BundleDistribution`) through its density transpose, `u ↦ u ∘ Pᵗ`
(`ContinuousLinearMap.extendBundleDistributionCLM`), extending its action on smooth sections
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection`).

This file reduces every invariant notion of local regularity of `P u`
(`Distribution.IsInvariantLocalRegularity`, read on bundles through
`TauCeti.BundleTest.IsLocallyAt`), such as being `H^{s,p}` or `B^s_{p,q}` near a point, to the same
notion for a transpose `T ↦ T ∘ Q` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) by a
classical pseudodifferential operator `Q : Γ(F) → Γ(E)` of the same order, elliptic when `P` is,
applied to a functional on the tests of `E` with the regularity of `u`
(`TauCeti.BundleTest.exists_isLocallyAt_extendBundleDistributionCLM_iff`). Mapping and elliptic
regularity theorems for the transpose action, such as
`TauCeti.BundleTest.IsLocallyMemSobolevAt.sectionPseudodifferentialDualCLM`, thereby transfer to
the action on distributional sections
(`TauCeti.BundleTest.IsLocallyAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM` and
`TauCeti.IsSectionClassicalElliptic.isLocallyAt_of_extendBundleDistributionCLM`).

## The argument

The action of `P` on distributional sections is the transpose by a classical pseudodifferential
operator `Q : Γ(F) → Γ(E)` of order `m`, whose principal symbol is bijective exactly where that of
`P` is, read through smooth isomorphisms of `E` and `F` with their dual-density bundles
(`TauCeti.BundleTest.exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`; there `Q`
is a formal adjoint of `P`). Smooth bundle isomorphisms change no invariant notion of local
regularity (`TauCeti.BundleTest.isLocallyAt_localOperatorDualCLM_mapLinearMap_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
-/

public section

noncomputable section

open Bundle Distribution
open scoped ContDiff Manifold CompactConvergenceCLM Distributions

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

/-- **Local regularity of `P u` through a transpose.** For a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` there are a classical pseudodifferential operator
`Q : Γ(F) → Γ(E)` of order `m`, elliptic when `P` is, and a continuous linear map `e` from the
distributional sections of `E` to the functionals on the tests of `E` such that, for every
invariant notion of local regularity `R` and every point `x`, `e u` satisfies `R` near `x` exactly
when `u` does, and `P u` satisfies `R` near `x` exactly when the transpose `e u ∘ Q` does.

Mapping and regularity theorems for the transpose action
`TauCeti.BundleTest.sectionPseudodifferentialDualCLM` therefore hold for the action of `P` on
distributional sections. -/
theorem exists_isLocallyAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hQ : Q ∈ sectionClassicalPseudodifferentialOperators m,
      (IsSectionClassicalElliptic m P → IsSectionClassicalElliptic m Q) ∧
      ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
          (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
        ∀ R : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) →
            CoordinateSpace n → Prop,
          IsInvariantLocalRegularity R →
          (∀ u x, IsLocallyAt R (e u) x ↔ IsLocallyAt R u x) ∧
          ∀ u x, IsLocallyAt R
              ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
            IsLocallyAt R (sectionPseudodifferentialDualCLM Q hQ (e u)) x := by
  obtain ⟨Q, hQ, hσ, ϕ, hϕ, ψ, hψ, -, -, hPu⟩ :=
    exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq hP
  refine ⟨Q, hQ, fun h ↦ by
    simpa only [isSectionClassicalElliptic_iff, isSectionClassicalEllipticAt_iff, hσ] using h, _,
    fun R hR ↦ ⟨fun u x ↦ isLocallyAt_localOperatorDualCLM_mapLinearMap_iff hϕ
      (contMDiff_bundle_symm ϕ hϕ) (fun x v ↦ (ϕ x).apply_symm_apply v) hR, fun u x ↦ ?_⟩⟩
  rw [hPu]
  exact isLocallyAt_localOperatorDualCLM_mapLinearMap_iff (contMDiff_bundle_symm ψ hψ) hψ
    (fun x v ↦ (ψ x).symm_apply_apply v) hR

/-- **Mapping theorems transfer to distributional sections.** Let `R` and `R'` be invariant notions
of local regularity such that, near `x`, the transpose `T ↦ T ∘ Q` by every classical
pseudodifferential operator `Q : Γ(F) → Γ(E)` of order `m` sends `R` to `R'`. If a distributional
section `u` of `E` satisfies `R` near `x`, then `P u` satisfies `R'` near `x`. -/
theorem IsLocallyAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {R R' : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hR : IsInvariantLocalRegularity R) (hR' : IsInvariantLocalRegularity R') {x : M}
    (hRR' : ∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
      (T : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
      IsLocallyAt R T x → IsLocallyAt R' (sectionPseudodifferentialDualCLM Q hQ T) x)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (h : IsLocallyAt R u x) :
    IsLocallyAt R' ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x := by
  obtain ⟨Q, hQ, -, e, he⟩ := exists_isLocallyAt_extendBundleDistributionCLM_iff hP
  exact ((he R' hR').2 u x).2 (hRR' Q hQ _ (((he R hR).1 u x).2 h))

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

/-- **Elliptic regularity theorems transfer to distributional sections.** Let `P` be elliptic, and
let `R` and `R'` be invariant notions of local regularity such that, near `x`, a functional `T`
satisfies `R` whenever its transpose `T ∘ Q` by an elliptic classical pseudodifferential operator
`Q : Γ(F) → Γ(E)` of order `m` satisfies `R'`. If `P u` satisfies `R'` near `x` for a
distributional section `u` of `E`, then `u` satisfies `R` near `x`. -/
theorem isLocallyAt_of_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {R R' : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hR : IsInvariantLocalRegularity R) (hR' : IsInvariantLocalRegularity R') {x : M}
    (hRR' : ∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m), IsSectionClassicalElliptic m Q →
      ∀ (T : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
        IsLocallyAt R' (sectionPseudodifferentialDualCLM Q hQ T) x → IsLocallyAt R T x)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    (h : IsLocallyAt R' ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x) :
    IsLocallyAt R u x := by
  obtain ⟨Q, hQ, hQe, e, he⟩ := exists_isLocallyAt_extendBundleDistributionCLM_iff hP
  exact ((he R hR).1 u x).1 (hRR' Q hQ (hQe hPe) _ (((he R' hR').2 u x).1 h))

end TauCeti.IsSectionClassicalElliptic
