/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.MicrolocalEllipticRegularity.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap

/-!
# `WF(P u) ⊆ WF(u) ⊆ WF(P u) ∪ Char(P)` for distributional sections of complex bundles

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
* for elliptic `P`: `WF((P u)_ℂ) = WF(u_ℂ)` and `WF_{s - m}((P u)_ℂ) = WF_s(u_ℂ)`.

## The argument

By `TauCeti.BundleTest.exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`,
`P u` is `(u ∘ ϕ) ∘ Q ∘ ψ⁻¹` for the formal adjoint `Q` of `P`, which has the characteristic set of
`P`, and the isomorphisms `ϕ`, `ψ = ⟪v, ·⟫ ρ` of `E` and `F` with their dual-density bundles. These
are conjugate-linear, and `Q` is complex-linear, so the same formula computes `(P u)_ℂ` from `u_ℂ`,
and `T = u_ℂ ∘ ϕ` is a conjugate-linear functional on the tests of `E`. Bundle isomorphisms change
no wave front set, so the statements are those for the transpose `T ↦ T ∘ Q`:
`TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_subset` and
`waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles, their characteristic
  sets, and the wave front set of `P u`).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (`WF(u) ⊆ WF(Pu) ∪ Char(P)`).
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

omit [NeZero n] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ V] in
/-- A conjugate-linear isomorphism `ϕ` of `E` with its dual-density bundle turns multiplication of
tests by `i` into minus the complex structure `τ ↦ τ ∘ i` of dual-density tests. -/
private theorem mapCLM_I_smul_eq_neg
    {ϕ : ∀ x, E x ≃L[ℝ] (E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    (hϕ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] ℝ)) ∞ fun p : TotalSpace V E ↦
        TotalSpace.mk' (V →L[ℝ] ℝ)
          (E := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
          (ϕ p.proj p.snd))
    (hϕI : ∀ x v w, ϕ x (Complex.I • v) w = -ϕ x v (Complex.I • w))
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    mapCLM (fun x ↦ (ϕ x).toLinearMap) hϕ (Complex.I • s) =
      -precompCLM (contMDiff_fiberSMulCLM V E Complex.I)
        (mapCLM (fun x ↦ (ϕ x).toLinearMap) hϕ s) := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [mapCLM_apply, smul_apply_of_normedAlgebra, BundleTest.neg_apply, precompCLM_apply,
    mapCLM_apply]
  refine (hϕI x (s x) w).trans ?_
  rw [_root_.neg_apply, ContinuousLinearMap.comp_apply, fiberSMulCLM_apply]
  rfl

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
  have hϕ' := contMDiff_bundle_symm ϕ hϕ
  have hψ' := contMDiff_bundle_symm ψ hψ
  let e (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :=
    localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ϕ x).toLinearMap) hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
      (extendComplexCLM u)
  have heI (u) (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
      e u (Complex.I • s) = -(Complex.I * e u s) := by
    simp only [e, localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM]
    rw [mapCLM_I_smul_eq_neg hϕ hϕI, map_neg, extendComplexCLM_precompCLM_I]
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
  refine ⟨Q, hQ, by ext; simp [hσ], e, heI, fun u ↦ ?_, fun s u ↦ ?_, fun u ↦ ?_, fun s u ↦ ?_⟩
  · exact waveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ' (fun x v ↦ (ϕ x).apply_symm_apply v)
      _
  · exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ'
      (fun x v ↦ (ϕ x).apply_symm_apply v) s _
  · rw [hPe]
    exact waveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) _
  · rw [hPe]
    exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) s _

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
