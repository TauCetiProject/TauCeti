/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.MicrolocalEllipticRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap

/-!
# Wave front sets of distributional sections under pseudodifferential operators

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. It acts on the distributional sections of `E`
(`TauCeti.BundleDistribution`) through its density transpose, `u ↦ u ∘ Pᵗ`
(`ContinuousLinearMap.extendBundleDistributionCLM`). This file proves the microlocal properties
of this action (Hörmander III, §18.1), for every distributional section `u` of `E` and real `s`:

* **microlocality**: `WF(P u) ⊆ WF(u)`, in the namespace `TauCeti.BundleTest`
  (`waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset`),
  and, on the `H^s` scale, `WF_{s - m}(P u) ⊆ WF_s(u)`
  (`sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset`);
  in particular `P` does not enlarge singular supports;
* **microlocal elliptic regularity**: `WF(u) ⊆ WF(P u) ∪ Char(P) ∪ -Char(P)`
  (`waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union`),
  and `WF_{s + m}(u) ⊆ WF_s(P u) ∪ Char(P) ∪ -Char(P)`, where `Char(P)` is the characteristic set
  `TauCeti.sectionClassicalCharacteristicSet` and `-Char(P)` consists of the covectors `ξ` with
  `-ξ ∈ Char(P)`;
* for elliptic `P`, whose characteristic set is empty: `WF(P u) = WF(u)` and
  `WF_{s - m}(P u) = WF_s(u)`
  (`TauCeti.IsSectionClassicalElliptic.waveFrontSet_extendBundleDistributionCLM`,
  `TauCeti.IsSectionClassicalElliptic.sobolevWaveFrontSet_extendBundleDistributionCLM`), and the
  same for singular supports.

The corresponding statements for the transpose action `T ↦ T ∘ P` on functionals on the bundle
tests of `F` are `TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_subset`,
`TauCeti.BundleTest.sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset` and
`TauCeti.BundleTest.waveFrontSet_subset_waveFrontSet_sectionPseudodifferentialDualCLM_union`. They
transfer to distributional sections because `P u` is the transpose by an operator `Q : Γ(F) → Γ(E)`
of order `m` applied to `u` read through smooth isomorphisms of `E` and `F` with their dual-density
bundles (`TauCeti.BundleTest.exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`).
Here `Q` is a formal adjoint of `P`, so its principal symbol is bijective exactly where that of `P`
is, and `Char(Q) = Char(P)`. Smooth bundle isomorphisms change neither wave front sets nor `H^s`
wave front sets (`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap`,
`TauCeti.BundleTest.sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles, their action on
  distributional sections, and the wave front set of `P u`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (wave front sets of distributional sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM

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

/-- For wave front sets and `H^s` wave front sets, the action of `P` on distributional sections of
`E` behaves like the transpose by an operator `Q : Γ(F) → Γ(E)` of the same order and with the same
characteristic set, on functionals on the tests of `E` corresponding to the distributional
sections. -/
private theorem exists_waveFrontSet_extendBundleDistributionCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hQ : Q ∈ sectionClassicalPseudodifferentialOperators m,
      sectionClassicalCharacteristicSet m Q = sectionClassicalCharacteristicSet m P ∧
      ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
          (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) u) ∧
        (∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u) ∧
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n)
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
        ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  obtain ⟨Q, hQ, hσ, ϕ, hϕ, ψ, hψ, hPu⟩ :=
    exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq hP
  have hϕ' := contMDiff_bundle_symm ϕ hϕ
  have hψ' := contMDiff_bundle_symm ψ hψ
  refine ⟨Q, hQ, by ext; simp [hσ], _,
    fun u ↦ waveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ'
      (fun x v ↦ (ϕ x).apply_symm_apply v) u,
    fun s u ↦ sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ'
      (fun x v ↦ (ϕ x).apply_symm_apply v) s u,
    fun u ↦ ?_, fun s u ↦ ?_⟩
  · rw [hPu]
    exact waveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) _
  · rw [hPu]
    exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) s _

/-! ### Microlocality -/

/-- **Pseudodifferential operators do not enlarge wave front sets** (Hörmander III, §18.1). The
wave front set of the image `P u` of a distributional section `u` of `E` under a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` lies in the wave front set of `u`. -/
theorem waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) u := by
  obtain ⟨Q, hQ, -, e, he, -, hPe, -⟩ := exists_waveFrontSet_extendBundleDistributionCLM_eq hP
  rw [hPe, ← he]
  exact waveFrontSet_sectionPseudodifferentialDualCLM_subset hQ (e u)

/-- **The order shift of the `H^s` wave front set on distributional sections** (Hörmander III,
§18.1). For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and a
distributional section `u` of `E`, `WF_{s - m}(P u) ⊆ WF_s(u)`. -/
theorem sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u := by
  obtain ⟨Q, hQ, -, e, -, he, -, hPe⟩ := exists_waveFrontSet_extendBundleDistributionCLM_eq hP
  rw [hPe, ← he]
  exact sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset hQ s (e u)

/-- **Pseudolocality on distributional sections.** The singular support of the image `P u` of a
distributional section `u` of `E` under a classical pseudodifferential operator `P : Γ(E) → Γ(F)`
lies in the singular support of `u`. -/
theorem singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    singularSupport 𝓘(ℝ, CoordinateSpace n)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ⊆
      singularSupport 𝓘(ℝ, CoordinateSpace n) u := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet]
  exact image_mono (waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    hP u)

/-- **The order shift of the `H^s` singular support on distributional sections.** For a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, the image `P u` of a distributional
section `u` of `E` is `H^{s - m}` near every point near which `u` is `H^s`:
`singsupp_{s - m}(P u) ⊆ singsupp_s(u)`. -/
theorem sobolevSingularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ⊆
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s u := by
  rw [← proj_image_sobolevWaveFrontSet, ← proj_image_sobolevWaveFrontSet]
  exact image_mono
    (sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hP s u)

/-! ### Microlocal elliptic regularity -/

/-- **Microlocal elliptic regularity on distributional sections** (Hörmander III, §18.1). For a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` and a distributional section `u` of `E`,
`WF(u) ⊆ WF(P u) ∪ Char(P) ∪ -Char(P)`, where `-Char(P)` consists of the covectors `ξ` with
`-ξ ∈ Char(P)`. -/
theorem waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) u ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∪
        sectionClassicalCharacteristicSet m P ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  obtain ⟨Q, hQ, hC, e, he, -, hPe, -⟩ := exists_waveFrontSet_extendBundleDistributionCLM_eq hP
  rw [hPe, ← he, ← hC]
  exact waveFrontSet_subset_waveFrontSet_sectionPseudodifferentialDualCLM_union hQ (e u)

/-- **Microlocal Sobolev elliptic regularity on distributional sections** (Hörmander III, §18.1).
For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, a distributional
section `u` of `E` and every real `s`, `WF_{s + m}(u) ⊆ WF_s(P u) ∪ Char(P) ∪ -Char(P)`, where
`-Char(P)` consists of the covectors `ξ` with `-ξ ∈ Char(P)`. No a priori regularity of `u` is
assumed. -/
theorem sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_union
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m) u ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∪
        sectionClassicalCharacteristicSet m P ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  obtain ⟨Q, hQ, hC, e, -, he, -, hPe⟩ := exists_waveFrontSet_extendBundleDistributionCLM_eq hP
  rw [hPe, ← he, ← hC]
  exact sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_union hQ s
    (e u)

end TauCeti.BundleTest

/-! ### Elliptic operators -/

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

/-- **Elliptic operators preserve wave front sets of distributional sections.** On a σ-compact
manifold of positive dimension, the image `P u` of a distributional section `u` of `E` under an
elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` has the wave front set of `u`. -/
theorem waveFrontSet_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) u := by
  refine (waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hP
    u).antisymm ?_
  simpa [sectionClassicalCharacteristicSet_eq_empty_iff.2 hPe] using
    waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union
      hP u

/-- **Elliptic operators preserve singular supports of distributional sections.** On a σ-compact
manifold of positive dimension, the image `P u` of a distributional section `u` of `E` under an
elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` has the singular support of
`u`. -/
theorem singularSupport_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    singularSupport 𝓘(ℝ, CoordinateSpace n)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
      singularSupport 𝓘(ℝ, CoordinateSpace n) u := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet,
    hPe.waveFrontSet_extendBundleDistributionCLM hP u]

/-- **Elliptic operators shift Sobolev wave front sets of distributional sections exactly.** On a
σ-compact manifold of positive dimension, for an elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` and a distributional section `u` of `E`,
`WF_{s - m}(P u) = WF_s(u)`. -/
theorem sobolevWaveFrontSet_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u := by
  refine (sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hP s
    u).antisymm ?_
  simpa [sectionClassicalCharacteristicSet_eq_empty_iff.2 hPe] using
    sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_union hP (s - m) u

/-- **Elliptic operators shift Sobolev singular supports of distributional sections exactly.** On
a σ-compact manifold of positive dimension, for an elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, the image `P u` of a distributional section `u` of `E` is
`H^{s - m}` near a point exactly when `u` is `H^s` there: `singsupp_{s - m}(P u) = singsupp_s(u)`.
-/
theorem sobolevSingularSupport_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s u := by
  rw [← proj_image_sobolevWaveFrontSet, ← proj_image_sobolevWaveFrontSet,
    hPe.sobolevWaveFrontSet_extendBundleDistributionCLM hP s u]

end TauCeti.IsSectionClassicalElliptic
