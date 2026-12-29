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
* **smoothing**: if `P` has order `-∞`, then `P u` is smooth, whatever `u`
  (`singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_empty`);
* **microlocal elliptic regularity**: `WF(u) ⊆ WF(P u) ∪ Char(P) ∪ -Char(P)`
  (`waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union`),
  and `WF_{s + m}(u) ⊆ WF_s(P u) ∪ Char(P) ∪ -Char(P)`, where `Char(P)` is the characteristic set
  `TauCeti.sectionClassicalCharacteristicSet` and `-Char(P)` consists of the covectors `ξ` with
  `-ξ ∈ Char(P)`;
* for elliptic `P`, whose characteristic set is empty: `WF(P u) = WF(u)` and
  `WF_{s - m}(P u) = WF_s(u)`
  (`TauCeti.IsSectionClassicalElliptic.waveFrontSet_extendBundleDistributionCLM`,
  `TauCeti.IsSectionClassicalElliptic.sobolevWaveFrontSet_extendBundleDistributionCLM`), and the
  same for singular supports;
* **detection by elliptic test operators**: `ξ ∉ WF(u)` exactly when some classical
  pseudodifferential operator `P : Γ(E) → Γ(E)` of order `0`, characteristic neither at `ξ` nor at
  `-ξ`, gives `P u` an empty wave front set
  (`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM`), and, for every
  real `m`, `ξ ∉ WF_s(u)` exactly when some such `P` of order `m` gives `P u` an empty `H^{s - m}`
  wave front set
  (`TauCeti.BundleTest.notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM`). This
  identifies the Fourier-decay definition of the wave front set of a distributional section with
  the definition by elliptic test operators.

Distributional sections are real functionals, so `WF(u)` is symmetric under `ξ ↦ -ξ` and the
reflected set `-Char(P)` is needed. It is not needed for the complex-linear functionals with real
parts `u` and `P u`
(`waveFrontSet_extendComplexCLM_subset_union_sectionClassicalCharacteristicSet`, in the namespace
`TauCeti.BundleTest`), whose wave front sets are detected by test operators which are
noncharacteristic at `ξ` alone
(`notMem_waveFrontSet_extendComplexCLM_iff_exists_extendBundleDistributionCLM`).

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

The detection by test operators runs the other way. The transpose-side characterization
`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM` provides a
test operator `Q` for the functional corresponding to `u`, and `Q` is a formal adjoint of the
operator `P` sought: once fibre metrics are fixed, every transpose by `Q` is the action of its
formal adjoint on distributional sections, read through the same isomorphisms
(`exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq` in
`TauCeti.BundleTest`).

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

omit [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- Smooth isomorphisms `ϕ` and `ψ` of `E` and `F` with their dual-density bundles change no wave
front set: reading distributional sections of `E` through `ϕ` preserves wave front sets and `H^s`
wave front sets, and whenever the action of `P : Γ(E) → Γ(F)` is a transpose by `Q` read through
`ϕ` and `ψ`, it has the same wave front sets as that transpose. -/
private theorem waveFrontSet_localOperatorDualCLM_dualDensity
    {ϕ : ∀ x, E x ≃L[ℝ] (E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    (hϕ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] ℝ)) ∞ fun p : TotalSpace V E ↦
        TotalSpace.mk' (V →L[ℝ] ℝ)
          (E := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
          (ϕ p.proj p.snd))
    {ψ : ∀ x, F x ≃L[ℝ] (F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    (hψ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W →L[ℝ] ℝ)) ∞ fun p : TotalSpace W F ↦
        TotalSpace.mk' (W →L[ℝ] ℝ)
          (E := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
          (ψ p.proj p.snd)) :
    let e := localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ϕ x).toLinearMap) hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
    (∀ u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E,
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) = waveFrontSet 𝓘(ℝ, CoordinateSpace n) u) ∧
    (∀ s (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E),
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u) ∧
    ∀ {m : ℝ}
      (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
      (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
      (∀ u, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
        localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ψ x).symm.toLinearMap)
            (contMDiff_bundle_symm ψ hψ))
          (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
          (sectionPseudodifferentialDualCLM Q hQ (e u))) →
      (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
      ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
          (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  have hϕ' := contMDiff_bundle_symm ϕ hϕ
  have hψ' := contMDiff_bundle_symm ψ hψ
  refine ⟨fun u ↦ waveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ'
      (fun x v ↦ (ϕ x).apply_symm_apply v) u,
    fun s u ↦ sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ'
      (fun x v ↦ (ϕ x).apply_symm_apply v) s u,
    fun P hP Q hQ hPu ↦ ⟨fun u ↦ ?_, fun s u ↦ ?_⟩⟩
  · rw [hPu]
    exact waveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) _
  · rw [hPu]
    exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) s _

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
  obtain ⟨Q, hQ, hσ, ϕ, hϕ, ψ, hψ, -, -, hPu⟩ :=
    exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq hP
  obtain ⟨he, he', hPQ⟩ := waveFrontSet_localOperatorDualCLM_dualDensity hϕ hψ
  exact ⟨Q, hQ, by ext; simp [hσ], _, he, he', hPQ P hP Q hQ hPu⟩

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

/-- **Operators of order `-∞` are smoothing.** If a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` has order `-∞`, then the image `P u` of every distributional section `u` of `E`
has empty singular support, so it is the distributional section of a smooth section of `F`
(`TauCeti.BundleDistribution.singularSupport_eq_empty_iff_exists_contMDiffSection`). -/
theorem singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_empty
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPs : P ∈ sectionSmoothingPseudodifferentialOperators)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    singularSupport 𝓘(ℝ, CoordinateSpace n)
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅ := by
  refine singularSupport_eq_empty_iff_forall_sobolevSingularSupport_eq_empty.2 fun s ↦
    eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  -- Near `x` the section `u` is `H^t` for some `t`, and `P` has order `t - s`.
  obtain ⟨t, ht⟩ := exists_forall_isLocallySobolevAt u (isCompact_singleton (x := x))
  have hPt :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (t - s) hPs
  have h := sobolevSingularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    hPt t u
  rw [sub_sub_cancel, ← sectionPseudodifferentialCLM_eq_of_mem hP hPt] at h
  exact mem_sobolevSingularSupport_iff.1 (h hx) (ht x rfl)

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

/-! ### Elliptic test operators -/

/-- For wave front sets and `H^s` wave front sets, every transpose by an operator
`Q : Γ(F) → Γ(E)`, applied to the functionals on the tests of `E` corresponding to the
distributional sections, behaves like the action on distributional sections of an operator
`P : Γ(E) → Γ(F)` of the same order and with the same characteristic set. The correspondence `e`
is fixed before `Q`. -/
private theorem exists_forall_exists_waveFrontSet_extendBundleDistributionCLM_eq :
    ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
        (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
      (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) =
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) u) ∧
      (∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u) ∧
      ∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
        ∃ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        ∃ hP : P ∈ sectionClassicalPseudodifferentialOperators m,
        sectionClassicalCharacteristicSet m P = sectionClassicalCharacteristicSet m Q ∧
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n)
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
        ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  obtain ⟨ϕ, hϕ, ψ, hψ, -, -, hQP⟩ :=
    exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq (n := n)
      (M := M) (V := V) (E := E) (W := W) (F := F) (m := m)
  obtain ⟨he, he', hPQ⟩ := waveFrontSet_localOperatorDualCLM_dualDensity hϕ hψ
  refine ⟨_, he, he', fun Q hQ ↦ ?_⟩
  obtain ⟨P, hP, hσ, hPu⟩ := hQP Q hQ
  exact ⟨P, hP, by ext; simp [hσ], hPQ P hP Q hQ hPu⟩

/-- **The wave front set of a distributional section by elliptic test operators** (Hörmander III,
§18.1). A covector `ξ` at `x` lies outside the wave front set of a distributional section `u` of `E`
exactly when some classical pseudodifferential operator `P : Γ(E) → Γ(E)` of order `0`,
characteristic neither at `ξ` nor at `-ξ`, makes `P u` smooth, that is, gives `P u` an empty wave
front set. This identifies the Fourier-decay definition of the wave front set of a distributional
section with the definition by elliptic test operators. -/
theorem notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} :
    TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) u ↔
      ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators 0),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 P ∧
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 P ∧
        waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅ := by
  refine ⟨fun hu ↦ ?_, fun ⟨P, hP, hPξ, hPξ', hWF⟩ hu ↦ ?_⟩
  · -- A test operator `Q` of the functional `e u` corresponding to `u`, and the operator `P` whose
    -- action on distributional sections is the transpose by `Q`.
    obtain ⟨e, he, -, hQP⟩ :=
      exists_forall_exists_waveFrontSet_extendBundleDistributionCLM_eq (n := n) (M := M) (V := V)
        (E := E) (W := V) (F := E) (m := 0)
    obtain ⟨Q, hQ, hQξ, hQξ', hQWF⟩ :=
      notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM.1 ((he u).symm ▸ hu)
    obtain ⟨P, hP, hC, hPu, -⟩ := hQP Q hQ
    exact ⟨P, hP, hC ▸ hQξ, hC ▸ hQξ', (hPu u).trans hQWF⟩
  · -- Microlocal elliptic regularity for `P`.
    rcases waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union hP u hu with
      (h | h) | h
    · rw [hWF] at h
      exact Set.notMem_empty _ h
    · exact hPξ h
    · exact hPξ' h

/-- **The `H^s` wave front set of a distributional section by elliptic test operators** (Hörmander
III, §18.1). For every real `m`, a covector `ξ` at `x` lies outside the `H^s` wave front set of a
distributional section `u` of `E` exactly when some classical pseudodifferential operator
`P : Γ(E) → Γ(E)` of order `m`, characteristic neither at `ξ` nor at `-ξ`, makes `P u` microlocally
`H^{s - m}` at every covector. This identifies the Fourier-decay definition of the `H^s` wave front
set of a distributional section with the definition by elliptic test operators of any fixed order;
for `m = s`, `P u` is microlocally `L²` at every covector. -/
theorem notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {s : ℝ} (m : ℝ) :
    TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u ↔
      ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators m),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P ∧
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m P ∧
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅ := by
  refine ⟨fun hu ↦ ?_, fun ⟨P, hP, hPξ, hPξ', hWF⟩ hu ↦ ?_⟩
  · -- A test operator `Q` of order `m` of the functional `e u` corresponding to `u`, and the
    -- operator `P` whose action on distributional sections is the transpose by `Q`.
    obtain ⟨e, -, he, hQP⟩ :=
      exists_forall_exists_waveFrontSet_extendBundleDistributionCLM_eq (n := n) (M := M) (V := V)
        (E := E) (W := V) (F := E) (m := m)
    obtain ⟨Q, hQ, hQξ, hQξ', hQWF⟩ :=
      (notMem_sobolevWaveFrontSet_iff_exists_sectionPseudodifferentialDualCLM m).1
        ((he s u).symm ▸ hu)
    obtain ⟨P, hP, hC, -, hPu⟩ := hQP Q hQ
    exact ⟨P, hP, hC ▸ hQξ, hC ▸ hQξ', (hPu (s - m) u).trans hQWF⟩
  · -- Microlocal Sobolev elliptic regularity for `P`, of order `m`.
    have h := sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_union hP
      (s - m) u
    rw [sub_add_cancel, hWF] at h
    rcases h hu with (h | h) | h
    · exact Set.notMem_empty _ h
    · exact hPξ h
    · exact hPξ' h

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
