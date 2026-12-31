/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.MicrolocalEllipticRegularity.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexLinear
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap

/-!
# `WF((P u)_ℂ) ⊆ WF(u_ℂ) ⊆ WF((P u)_ℂ) ∪ Char(P)` for complex distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M`, and let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`,
acting on distributional sections by `u ↦ P u = u ∘ Pᵗ`
(`ContinuousLinearMap.extendBundleDistributionCLM`). Distributional sections are real functionals,
so their wave front sets are symmetric under `ξ ↦ -ξ`, and
`TauCeti.BundleTest.waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union` can only
bound `WF(u)` by `WF(P u) ∪ Char(P) ∪ -Char(P)`. The microlocal information of `u` as a section with
complex values is in the wave front set of the complex-linear functional `u_ℂ` with real part `u`
(`TauCeti.BundleDistribution.extendComplexCLM`), of which `WF(u)` is the symmetrization
(`TauCeti.BundleDistribution.waveFrontSet_eq_waveFrontSet_extendComplexCLM_union`). For these wave
front sets this file proves the classical inclusions (Hörmander III, §18.1), without the reflected
characteristic set:

* `WF((P u)_ℂ) ⊆ WF(u_ℂ)` and `WF_{s - m}((P u)_ℂ) ⊆ WF_s(u_ℂ)`;
* `WF(u_ℂ) ⊆ WF((P u)_ℂ) ∪ Char(P)` and `WF_{s + m}(u_ℂ) ⊆ WF_s((P u)_ℂ) ∪ Char(P)`;
* for elliptic `P`: `WF((P u)_ℂ) = WF(u_ℂ)` and `WF_{s - m}((P u)_ℂ) = WF_s(u_ℂ)`;
* **detection by elliptic test operators**: `ξ ∉ WF(u_ℂ)` exactly when some classical
  pseudodifferential operator `P : Γ(E) → Γ(E)` of order `0` with `ξ ∉ Char(P)` makes `P u` smooth
  (`notMem_waveFrontSet_extendComplexCLM_iff_exists_extendBundleDistributionCLM`), so `WF(u_ℂ)` is
  the intersection of the sets `Char(P)` over the `P` of order `0` with `P u` smooth
  (`waveFrontSet_extendComplexCLM_eq_iInter_sectionClassicalCharacteristicSet`), and the same for
  `WF_s(u_ℂ)` with `P` of any fixed order `m` and `P u` microlocally `H^{s - m}` everywhere.

The last item identifies the Fourier-decay definition of the wave front set with the classical
definition by elliptic test operators, with a condition at the single covector `ξ`. For the
symmetric set `WF(u)` the test operator must be noncharacteristic at `-ξ` too
(`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM`).

## The argument

By `TauCeti.BundleTest.exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`,
`P u` is `(u ∘ ϕ) ∘ Q ∘ ψ⁻¹` for the formal adjoint `Q` of `P`, which has the characteristic set of
`P`, and the isomorphisms `ϕ`, `ψ = ⟪v, ·⟫ ρ` of `E` and `F` with their dual-density bundles. These
are conjugate-linear, and `Q` is complex-linear, so the same formula computes `(P u)_ℂ` from `u_ℂ`,
and `T = u_ℂ ∘ ϕ` is a conjugate-linear functional on the tests of `E`. Bundle isomorphisms change
no wave front set, so the statements are those for the transpose `T ↦ T ∘ Q`:
`TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_subset` and
`waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear`.

For the test operators, `ϕ` and `ψ` can be fixed before the operators, and then every `Q` is the
formal adjoint of some `P`
(`exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq` in
`TauCeti.BundleTest`), so a test operator `Q` of `u_ℂ ∘ ϕ` gives one of `u`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles, their characteristic
  sets, and the wave front set of `P u`).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (`WF(u) ⊆ WF(Pu) ∪ Char(P)`, and Proposition 7.3 and Corollary 7.4: the wave front set by elliptic
  test operators).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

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

namespace BundleTest

open BundleDistribution

omit [NeZero n] in
/-- **Complex-linear extensions read through the dual-density bundles.** Let `ϕ`, `ψ` be smooth
conjugate-linear isomorphisms of `E` and `F` with their dual-density bundles, and `e u = u_ℂ ∘ ϕ`.
Then `e u` is a conjugate-linear functional on the tests of `E` with the wave front sets of `u_ℂ`,
and whenever the action of an operator `P` on distributional sections is the transpose by an
operator `Q` read through `ϕ` and `ψ`, `(P u)_ℂ` has the wave front sets of `e u ∘ Q`. -/
private theorem exists_forall_waveFrontSet_extendComplexCLM_eq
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
          (ψ p.proj p.snd))
    (hϕI : ∀ x v w, ϕ x (Complex.I • v) w = -ϕ x v (Complex.I • w))
    (hψI : ∀ x v w, ψ x (Complex.I • v) w = -ψ x v (Complex.I • w)) :
    ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →
        (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℂ),
      (∀ u s, e u (Complex.I • s) = -(Complex.I * e u s)) ∧
      (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) =
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM u)) ∧
      (∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM u)) ∧
      ∀ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
        (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
        (∀ u, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
          localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ψ x).symm.toLinearMap)
              (contMDiff_bundle_symm ψ hψ))
            (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
            (sectionPseudodifferentialDualCLM Q hQ (localOperatorDualCLM
              (ContMDiffSection.mapLinearMap (fun x ↦ (ϕ x).toLinearMap) hϕ)
              (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _) u))) →
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
        ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  have hϕ' := contMDiff_bundle_symm ϕ hϕ
  have hψ' := contMDiff_bundle_symm ψ hψ
  let e (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :=
    localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ϕ x).toLinearMap) hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
      (extendComplexCLM u)
  have heI (u) (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
      e u (Complex.I • s) = -(Complex.I * e u s) := by
    simp only [e, localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM]
    rw [mapCLM_I_smul_eq_neg (ϕ := fun x ↦ (ϕ x).toLinearMap) hϕ hϕI, map_neg,
      extendComplexCLM_precompCLM_I]
  refine ⟨e, heI, fun u ↦ ?_, fun s u ↦ ?_, fun P hP Q hQ hPu ↦ ?_⟩
  · exact waveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ' (fun x v ↦ (ϕ x).apply_symm_apply v)
      _
  · exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ'
      (fun x v ↦ (ϕ x).apply_symm_apply v) s _
  -- `(P u)_ℂ` is `e u ∘ Q` read back through `ψ`: that functional is complex-linear, with real part
  -- `P u`.
  have hPe (u) : extendComplexCLM ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
      u) = localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ψ x).symm.toLinearMap) hψ')
        (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
        (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
    symm
    refine (eq_extendComplexCLM fun τ ↦ ?_).trans (congrArg _ ?_)
    · have hτ : mapCLM (fun x ↦ (ψ x).symm.toLinearMap) hψ'
          (precompCLM (contMDiff_fiberSMulCLM W F Complex.I) τ) =
            -(Complex.I • mapCLM (fun x ↦ (ψ x).symm.toLinearMap) hψ' τ) := by
        refine BundleTest.ext fun x ↦ (ψ x).injective (ContinuousLinearMap.ext fun w ↦ ?_)
        simp [mapCLM_apply, hψI]
      simp only [localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM,
        sectionPseudodifferentialDualCLM_apply]
      rw [hτ, map_neg, map_neg, sectionPseudodifferentialCLM_smul, heI, neg_neg]
    · rw [hPu]
      ext τ
      simp only [e, ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply,
        localOperatorDualCLM_apply, sectionPseudodifferentialDualCLM_apply]
      exact congr($(re_postcomp_extendComplexCLM u) _)
  refine ⟨fun u ↦ ?_, fun s u ↦ ?_⟩ <;> rw [hPe]
  · exact waveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) _
  · exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) s _

/-- **The action of `P` on complex-linear extensions.** There are a classical pseudodifferential
operator `Q : Γ(F) → Γ(E)` of the order and with the characteristic set of `P`, and an assignment
`u ↦ e u` of conjugate-linear functionals on the tests of `E` to the distributional sections of `E`,
such that `u_ℂ` and `e u` have the same wave front sets and `H^s` wave front sets, and so do
`(P u)_ℂ` and the transpose `e u ∘ Q`. -/
private theorem exists_waveFrontSet_extendComplexCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hQ : Q ∈ sectionClassicalPseudodifferentialOperators m,
      sectionClassicalCharacteristicSet m Q = sectionClassicalCharacteristicSet m P ∧
      ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →
          (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℂ),
        (∀ u s, e u (Complex.I • s) = -(Complex.I * e u s)) ∧
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM u)) ∧
        (∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM u)) ∧
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
        ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  obtain ⟨Q, hQ, hσ, ϕ, hϕ, ψ, hψ, hϕI, hψI, hPu⟩ :=
    exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq hP
  obtain ⟨e, heI, he, he', hPQ⟩ := exists_forall_waveFrontSet_extendComplexCLM_eq hϕ hψ hϕI hψI
  exact ⟨Q, hQ, by ext; simp [hσ], e, heI, he, he', hPQ P hP Q hQ hPu⟩

/-! ### Microlocality -/

/-- **Pseudodifferential operators do not enlarge complex wave front sets** (Hörmander III, §18.1).
For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` and a distributional section `u` of
`E`, `WF((P u)_ℂ) ⊆ WF(u_ℂ)`. -/
theorem waveFrontSet_extendComplexCLM_extendBundleDistributionCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM u) := by
  obtain ⟨Q, hQ, -, e, -, he, -, hPe, -⟩ := exists_waveFrontSet_extendComplexCLM_eq hP
  rw [hPe, ← he]
  exact waveFrontSet_sectionPseudodifferentialDualCLM_subset hQ (e u)

/-- **The order shift of the complex `H^s` wave front set** (Hörmander III, §18.1). For a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and a distributional section `u` of `E`,
`WF_{s - m}((P u)_ℂ) ⊆ WF_s(u_ℂ)`. -/
theorem sobolevWaveFrontSet_extendComplexCLM_extendBundleDistributionCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m) (extendComplexCLM
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM u) := by
  obtain ⟨Q, hQ, -, e, -, -, he, -, hPe⟩ := exists_waveFrontSet_extendComplexCLM_eq hP
  rw [hPe, ← he]
  exact sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset hQ s (e u)

/-! ### Microlocal elliptic regularity -/

/-- **Microlocal elliptic regularity on distributional sections of complex bundles** (Hörmander III,
§18.1). For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` and a distributional section
`u` of `E`, `WF(u_ℂ) ⊆ WF((P u)_ℂ) ∪ Char(P)`, for the complex-linear functionals `u_ℂ` and
`(P u)_ℂ` with real parts `u` and `P u`. The reflected characteristic set does not appear. -/
theorem waveFrontSet_extendComplexCLM_subset_union_sectionClassicalCharacteristicSet
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM u) ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) ∪
        sectionClassicalCharacteristicSet m P := by
  obtain ⟨Q, hQ, hC, e, heI, he, -, hPe, -⟩ := exists_waveFrontSet_extendComplexCLM_eq hP
  rw [hPe, ← he, ← hC]
  exact waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear hQ
    (heI u)

/-- **Microlocal Sobolev elliptic regularity on distributional sections of complex bundles**
(Hörmander III, §18.1). For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`,
a distributional section `u` of `E` and every real `s`,
`WF_{s + m}(u_ℂ) ⊆ WF_s((P u)_ℂ) ∪ Char(P)`. No a priori regularity of `u` is assumed. -/
theorem sobolevWaveFrontSet_extendComplexCLM_subset_union_sectionClassicalCharacteristicSet
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m) (extendComplexCLM u) ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) ∪
        sectionClassicalCharacteristicSet m P := by
  obtain ⟨Q, hQ, hC, e, heI, -, he, -, hPe⟩ := exists_waveFrontSet_extendComplexCLM_eq hP
  rw [hPe, ← he, ← hC]
  exact sobolevWaveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear hQ s
    (heI u)

/-! ### Elliptic test operators -/

/-- **Every transpose of conjugate-linear functionals is an action on complex-linear extensions.**
There is an assignment `u ↦ e u` of conjugate-linear functionals on the tests of `E` to the
distributional sections of `E`, such that `e u` has the wave front sets of `u_ℂ`, and for every
classical pseudodifferential operator `Q : Γ(F) → Γ(E)` some `P : Γ(E) → Γ(F)` of the order and with
the characteristic set of `Q` has `WF((P u)_ℂ) = WF(e u ∘ Q)`, and likewise for the `H^s` wave front
sets. -/
private theorem exists_forall_exists_waveFrontSet_extendComplexCLM_eq :
    ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →
        (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℂ),
      (∀ u s, e u (Complex.I • s) = -(Complex.I * e u s)) ∧
      (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) =
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM u)) ∧
      (∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM u)) ∧
      ∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
        ∃ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        ∃ hP : P ∈ sectionClassicalPseudodifferentialOperators m,
        sectionClassicalCharacteristicSet m P = sectionClassicalCharacteristicSet m Q ∧
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
        ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  obtain ⟨ϕ, hϕ, ψ, hψ, hϕI, hψI, hQP⟩ :=
    exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq (n := n)
      (M := M) (V := V) (E := E) (W := W) (F := F) (m := m)
  obtain ⟨e, heI, he, he', hPQ⟩ := exists_forall_waveFrontSet_extendComplexCLM_eq hϕ hψ hϕI hψI
  refine ⟨e, heI, he, he', fun Q hQ ↦ ?_⟩
  obtain ⟨P, hP, hσ, hPu⟩ := hQP Q hQ
  exact ⟨P, hP, by ext; simp [hσ], hPQ P hP Q hQ hPu⟩

/-- **The complex wave front set of a distributional section by elliptic test operators** (Hörmander
III, §18.1). For a distributional section `u` of `E`, a covector `ξ` at `x` lies outside the wave
front set of the complex-linear functional `u_ℂ` with real part `u` exactly when some classical
pseudodifferential operator `P : Γ(E) → Γ(E)` of order `0`, not characteristic at `ξ`, makes `P u`
smooth. For `WF(u)` in place of `WF(u_ℂ)`, `P` must not be characteristic at `-ξ` either
(`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM`). -/
theorem notMem_waveFrontSet_extendComplexCLM_iff_exists_extendBundleDistributionCLM
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} :
    TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM u) ↔
      ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators 0),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 P ∧
        waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅ := by
  refine ⟨fun hu ↦ ?_, fun ⟨P, hP, hPξ, hWF⟩ hu ↦ hPξ ?_⟩
  · obtain ⟨e, heI, he, -, hQP⟩ := exists_forall_exists_waveFrontSet_extendComplexCLM_eq (n := n)
      (M := M) (V := V) (E := E) (W := V) (F := E) (m := 0)
    obtain ⟨Q, hQ, hQξ, hQWF⟩ :=
      exists_sectionPseudodifferentialDualCLM_of_notMem_waveFrontSet_of_conjLinear (heI u)
        ((he u).symm ▸ hu)
    obtain ⟨P, hP, hC, hPu, -⟩ := hQP Q hQ
    refine ⟨P, hP, hC ▸ hQξ, ?_⟩
    simp [waveFrontSet_eq_waveFrontSet_extendComplexCLM_union, hPu, hQWF]
  · rw [waveFrontSet_eq_waveFrontSet_extendComplexCLM_union, union_empty_iff] at hWF
    simpa [hWF.1] using
      waveFrontSet_extendComplexCLM_subset_union_sectionClassicalCharacteristicSet hP u hu

/-- **The complex `H^s` wave front set of a distributional section by elliptic test operators**
(Hörmander III, §18.1). For a distributional section `u` of `E` and every real `m`, a covector `ξ`
at `x` lies outside the `H^s` wave front set of the complex-linear functional `u_ℂ` with real part
`u` exactly when some classical pseudodifferential operator `P : Γ(E) → Γ(E)` of order `m`, not
characteristic at `ξ`, makes `P u` microlocally `H^{s - m}` at every covector. -/
theorem notMem_sobolevWaveFrontSet_extendComplexCLM_iff_exists_extendBundleDistributionCLM
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {s : ℝ} (m : ℝ) :
    TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM u) ↔
      ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators m),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P ∧
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅ := by
  refine ⟨fun hu ↦ ?_, fun ⟨P, hP, hPξ, hWF⟩ hu ↦ hPξ ?_⟩
  · obtain ⟨e, heI, -, he, hQP⟩ := exists_forall_exists_waveFrontSet_extendComplexCLM_eq (n := n)
      (M := M) (V := V) (E := E) (W := V) (F := E) (m := m)
    obtain ⟨Q, hQ, hQξ, hQWF⟩ :=
      exists_sectionPseudodifferentialDualCLM_of_notMem_sobolevWaveFrontSet_of_conjLinear (heI u)
        ((he s u).symm ▸ hu) m
    obtain ⟨P, hP, hC, -, hPu⟩ := hQP Q hQ
    refine ⟨P, hP, hC ▸ hQξ, ?_⟩
    simp [sobolevWaveFrontSet_eq_sobolevWaveFrontSet_extendComplexCLM_union, hPu, hQWF]
  · rw [sobolevWaveFrontSet_eq_sobolevWaveFrontSet_extendComplexCLM_union, union_empty_iff] at hWF
    rw [← sub_add_cancel s m] at hu
    simpa [hWF.1] using
      sobolevWaveFrontSet_extendComplexCLM_subset_union_sectionClassicalCharacteristicSet hP _ u hu

/-- **The complex wave front set as an intersection of characteristic sets** (Hörmander III, §18.1).
For a distributional section `u` of `E`, `WF(u_ℂ)` is the intersection of the characteristic sets of
the classical pseudodifferential operators `P : Γ(E) → Γ(E)` of order `0` for which `P u` is
smooth. -/
theorem waveFrontSet_extendComplexCLM_eq_iInter_sectionClassicalCharacteristicSet
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM u) =
      ⋂ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators 0)
        (_ : waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅),
        sectionClassicalCharacteristicSet 0 P := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp P hP hWF ↦ ?_, fun h ↦ ?_⟩
  · by_contra hPξ
    exact notMem_waveFrontSet_extendComplexCLM_iff_exists_extendBundleDistributionCLM.2
      ⟨P, hP, hPξ, hWF⟩ hp
  · by_contra hp
    obtain ⟨P, hP, hPξ, hWF⟩ :=
      notMem_waveFrontSet_extendComplexCLM_iff_exists_extendBundleDistributionCLM.1 hp
    exact hPξ (h P hP hWF)

/-- **The complex `H^s` wave front set as an intersection of characteristic sets** (Hörmander III,
§18.1). For a distributional section `u` of `E` and every real `m`, `WF_s(u_ℂ)` is the intersection
of the characteristic sets of the classical pseudodifferential operators `P : Γ(E) → Γ(E)` of order
`m` for which `P u` is microlocally `H^{s - m}` at every covector. -/
theorem sobolevWaveFrontSet_extendComplexCLM_eq_iInter_sectionClassicalCharacteristicSet
    (s m : ℝ) (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM u) =
      ⋂ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
        (_ : sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅),
        sectionClassicalCharacteristicSet m P := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp P hP hWF ↦ ?_, fun h ↦ ?_⟩
  · by_contra hPξ
    exact (notMem_sobolevWaveFrontSet_extendComplexCLM_iff_exists_extendBundleDistributionCLM m).2
      ⟨P, hP, hPξ, hWF⟩ hp
  · by_contra hp
    obtain ⟨P, hP, hPξ, hWF⟩ :=
      (notMem_sobolevWaveFrontSet_extendComplexCLM_iff_exists_extendBundleDistributionCLM m).1 hp
    exact hPξ (h P hP hWF)

end BundleTest

/-! ### Elliptic operators -/

namespace IsSectionClassicalElliptic

open BundleTest BundleDistribution

/-- **Elliptic operators preserve complex wave front sets.** For an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` and a distributional section `u` of `E`,
`WF((P u)_ℂ) = WF(u_ℂ)`. -/
theorem waveFrontSet_extendComplexCLM_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) =
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (extendComplexCLM u) := by
  refine (waveFrontSet_extendComplexCLM_extendBundleDistributionCLM_subset hP u).antisymm ?_
  simpa [sectionClassicalCharacteristicSet_eq_empty_iff.2 hPe] using
    waveFrontSet_extendComplexCLM_subset_union_sectionClassicalCharacteristicSet hP u

/-- **Elliptic operators shift complex Sobolev wave front sets exactly.** For an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and a distributional section `u` of `E`,
`WF_{s - m}((P u)_ℂ) = WF_s(u_ℂ)`. -/
theorem sobolevWaveFrontSet_extendComplexCLM_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m) (extendComplexCLM
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) =
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (extendComplexCLM u) := by
  refine (sobolevWaveFrontSet_extendComplexCLM_extendBundleDistributionCLM_subset hP s u).antisymm
    ?_
  simpa [sectionClassicalCharacteristicSet_eq_empty_iff.2 hPe] using
    sobolevWaveFrontSet_extendComplexCLM_subset_union_sectionClassicalCharacteristicSet hP (s - m) u

end IsSectionClassicalElliptic

end TauCeti
