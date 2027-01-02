/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation.BundleDistribution
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous.Concentration
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.BundleDistribution

/-!
# Wave front sets of real distributional sections by real elliptic test operators

Let `V` be a smooth real vector bundle of finite rank over a `σ`-compact manifold `M` of positive
dimension modelled on `ℝⁿ`. The wave front set of a distributional section `v` of `V` is defined by
Fourier decay in charts and frames. This file characterizes it by real pseudodifferential operators
`D : Γ(V) → Γ(V)`, those whose complexification `D_ℂ` is a classical pseudodifferential operator.
For every real `m`:

* `ξ ∉ WF(v)` exactly when some real `D` of order `m` with `ξ ∉ Char(D_ℂ)` makes `D v` smooth;
* `ξ ∉ WF_s(v)` exactly when some real `D` of order `m` with `ξ ∉ Char(D_ℂ)` makes `D v`
  microlocally `H^{s - m}` at every covector.

Equivalently, `WF(v)` and `WF_s(v)` are the intersections of the characteristic sets of these
operators (Hörmander III, §18.1). No condition at `-ξ` is needed, unlike for complex operators
acting on complex bundles
(`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM`), because
`Char(D_ℂ)` is symmetric under `ξ ↦ -ξ`.

## The argument

If `ξ` lies outside the characteristic set of a real `D` for which `D v` is smooth, microlocal
elliptic regularity shows `ξ ∉ WF(v)`.

Conversely, the characterization for complex bundles provides an operator `P` of order `0` on
`Γ(ℂ ⊗ V)`, noncharacteristic at `ξ`, for which `P (1 ⊗ v)` is smooth. The real part of `P` may be
characteristic at `ξ`, since its symbol there is the mean of `σ(P)(ξ)` and the conjugate of
`σ(P)(-ξ)`. So `P` is first multiplied by an operator `B` of order `m` with

`σ(B)(ξ) = σ(P)(ξ)⁻¹`, `σ(B)(-ξ) = 0`

(`TauCeti.exists_mem_sectionHomogeneousCotangentSymbols_apply_eq_and_apply_eq`). The real operator
`D s = Re (B (P (1 ⊗ s)))` of order `m` then has symbol `1/2` at `ξ`, and
`D v = Re (B (P (1 ⊗ v)))` is smooth. For `WF_s(v)` the operator `P` has order `m` and `B` has
order `0`.

## Main results

* `notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM_real`,
  `notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM_real`, in the namespace
  `TauCeti.BundleTest`: detection of the covectors outside `WF(v)` and `WF_s(v)` by real test
  operators.
* `waveFrontSet_eq_iInter_sectionClassicalCharacteristicSet_real`,
  `sobolevWaveFrontSet_eq_iInter_sectionClassicalCharacteristicSet_real`, in the namespace
  `TauCeti.BundleTest`: `WF(v)` and `WF_s(v)` as intersections of characteristic sets.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (characteristic sets and the wave front set by elliptic test operators).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (Proposition 7.3 and Corollary 7.4: the wave front set by elliptic test operators).
-/

public section

noncomputable section

open Bundle ContMDiffSection Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.BundleTest

open BundleDistribution

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {m : ℝ}

/-- Every operator `P` of order `m` on `Γ(ℂ ⊗ V)` that is noncharacteristic at `ξ` can be composed
with an operator `B` of any order `m'` so that the real part of `B ∘ P`, of order `m' + m`, is
noncharacteristic at `ξ`. -/
private theorem exists_notMem_sectionClassicalCharacteristicSet_realPartLinearMap_comp (m' : ℝ)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P) :
    ∃ B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯,
      B ∈ sectionClassicalPseudodifferentialOperators m' ∧
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet (m' + m)
        (complexifyLinearMap (realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V ∘ₗ
          (B ∘ₗ P).restrictScalars ℝ ∘ₗ oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V)) := by
  by_cases h0 : ξ = 0
  · exact ⟨0, zero_mem _, by simp [h0]⟩
  have hbij : Function.Bijective (sectionClassicalPrincipalSymbol m P x ξ) := by
    simpa [h0] using hξ
  -- An operator `B` with symbol `σ(P)(ξ)⁻¹` at `ξ` and `0` at `-ξ`.
  set A := LinearEquiv.ofBijective _ hbij
  obtain ⟨b, hb, hbξ, hbξ'⟩ :=
    exists_mem_sectionHomogeneousCotangentSymbols_apply_eq_and_apply_eq
      (V := Complexification F) (E := fun x ↦ ℂ ⊗[ℝ] V x) (W := Complexification F)
      (F := fun x ↦ ℂ ⊗[ℝ] V x) m' x
      (fun h ↦ h0 (eq_zero_of_sameRay_self_neg h)) A.symm.toLinearMap 0
  obtain ⟨⟨B, hB⟩, hBb⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective ⟨b, hb⟩
  obtain rfl : sectionClassicalPrincipalSymbol m' B = b := by
    simpa using congrArg Subtype.val hBb
  refine ⟨B, hB, fun h ↦ (mem_sectionClassicalCharacteristicSet_iff.1 h).2 ?_⟩
  have hBP := comp_mem_sectionClassicalPseudodifferentialOperators hB hP
  have hσ (η : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      sectionClassicalPrincipalSymbol (m' + m) (B ∘ₗ P) x η =
        sectionClassicalPrincipalSymbol m' B x η ∘ₗ sectionClassicalPrincipalSymbol m P x η :=
    sectionClassicalPrincipalSymbol_comp hB hP x η
  -- The real part of `B ∘ P` has symbol `1/2` at `ξ`.
  have hD : sectionClassicalPrincipalSymbol (m' + m) (complexifyLinearMap
      (realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V ∘ₗ (B ∘ₗ P).restrictScalars ℝ ∘ₗ
        oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V)) x ξ =
      (2⁻¹ : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun w ↦ ?_
    rw [complexifyLinearMap_realPartLinearMap_comp, sectionClassicalPrincipalSymbol_smul,
      sectionClassicalPrincipalSymbol_add hBP
        (intrinsicConj_mem_sectionClassicalPseudodifferentialOperators hBP)]
    have hw : A.symm (sectionClassicalPrincipalSymbol m P x ξ w) = w := A.symm_apply_apply w
    simp [sectionClassicalPrincipalSymbol_intrinsicConj, hσ, hbξ, hbξ', hw]
  rw [hD, LinearMap.bijective_smul_iff (by norm_num : (2⁻¹ : ℂ) ≠ 0).isUnit]
  exact Function.bijective_id

variable [NeZero n] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V}

/-- For an operator `P` of order `m` on `Γ(ℂ ⊗ V)` that is noncharacteristic at `ξ` and every real
`m'` there is a real operator `D` of order `m' + m`, noncharacteristic at `ξ`, such that
`WF(D v) ⊆ WF(P (1 ⊗ v))` and `WF_{s - m'}(D v) ⊆ WF_s(P (1 ⊗ v))` for every distributional section
`v` of `V`. -/
private theorem exists_realSectionPseudodifferentialCLM_waveFrontSet_subset (m' : ℝ)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P) :
    ∃ (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
      (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators (m' + m)),
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet (m' + m) (complexifyLinearMap D) ∧
      ∀ v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V,
        waveFrontSet 𝓘(ℝ, CoordinateSpace n)
            ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ⊆
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) ((sectionPseudodifferentialCLM P
            hP).extendBundleDistributionCLM (BundleDistribution.oneTmulCLM v)) ∧
        ∀ s, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m')
            ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ⊆
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s ((sectionPseudodifferentialCLM P
            hP).extendBundleDistributionCLM (BundleDistribution.oneTmulCLM v)) := by
  obtain ⟨B, hB, hBξ⟩ :=
    exists_notMem_sectionClassicalCharacteristicSet_realPartLinearMap_comp m' hP hξ
  have hBP := comp_mem_sectionClassicalPseudodifferentialOperators hB hP
  refine ⟨_,
    complexifyLinearMap_realPartLinearMap_comp_mem_sectionClassicalPseudodifferentialOperators hBP,
    hBξ, fun v ↦ ?_⟩
  rw [extendBundleDistributionCLM_realPartLinearMap_comp hBP,
    extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp hB hP]
  refine ⟨(waveFrontSet_realPartCLM_subset _).trans
      (waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hB _),
    fun s ↦ (sobolevWaveFrontSet_realPartCLM_subset _ _).trans
      (sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
        hB s _)⟩

/-- **The wave front set by real elliptic test operators** (Hörmander III, §18.1). For every real
`m`, a covector `ξ` at `x` lies outside the wave front set of a distributional section `v` of the
real bundle `V` exactly when some real operator `D : Γ(V) → Γ(V)`, whose complexification `D_ℂ` is a
classical pseudodifferential operator of order `m` with `ξ ∉ Char(D_ℂ)`, makes `D v` smooth, that
is, gives `D v` an empty wave front set. -/
theorem notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM_real (m : ℝ) :
    TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) v ↔
      ∃ (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
        (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m (complexifyLinearMap D) ∧
        waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) = ∅ := by
  refine ⟨fun hv ↦ ?_, fun ⟨D, hD, hDξ, hWF⟩ hv ↦ ?_⟩
  · rw [← waveFrontSet_oneTmulCLM v] at hv
    obtain ⟨P, hP, hPξ, -, hWF⟩ :=
      notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM.1 hv
    have h := exists_realSectionPseudodifferentialCLM_waveFrontSet_subset m hP hPξ
    rw [add_zero] at h
    obtain ⟨D, hD, hDξ, hDv⟩ := h
    exact ⟨D, hD, hDξ, subset_empty_iff.1 (hWF ▸ (hDv v).1)⟩
  · simpa [hWF, hDξ] using
      waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_real_union hD v hv

/-- **The `H^s` wave front set by real elliptic test operators** (Hörmander III, §18.1). For every
real `m`, a covector `ξ` at `x` lies outside the `H^s` wave front set of a distributional section
`v` of the real bundle `V` exactly when some real operator `D : Γ(V) → Γ(V)`, whose complexification
`D_ℂ` is a classical pseudodifferential operator of order `m` with `ξ ∉ Char(D_ℂ)`, makes `D v`
microlocally `H^{s - m}` at every covector. -/
theorem notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM_real {s : ℝ} (m : ℝ) :
    TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s v ↔
      ∃ (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
        (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m (complexifyLinearMap D) ∧
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) = ∅ := by
  refine ⟨fun hv ↦ ?_, fun ⟨D, hD, hDξ, hWF⟩ hv ↦ ?_⟩
  · rw [← sobolevWaveFrontSet_oneTmulCLM s v] at hv
    obtain ⟨P, hP, hPξ, -, hWF⟩ :=
      (notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM m).1 hv
    have h := exists_realSectionPseudodifferentialCLM_waveFrontSet_subset 0 hP hPξ
    simp only [sub_zero] at h
    rw [zero_add] at h
    obtain ⟨D, hD, hDξ, hDv⟩ := h
    exact ⟨D, hD, hDξ, subset_empty_iff.1 (hWF ▸ (hDv v).2 (s - m))⟩
  · have h := sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_real_union
      hD (s - m) v
    rw [sub_add_cancel] at h
    simpa [hWF, hDξ] using h hv

/-- **The wave front set as an intersection of characteristic sets of real operators** (Hörmander
III, §18.1). For every real `m`, the wave front set of a distributional section `v` of the real
bundle `V` is the intersection of the characteristic sets of the real pseudodifferential operators
`D : Γ(V) → Γ(V)` of order `m` for which `D v` is smooth. -/
theorem waveFrontSet_eq_iInter_sectionClassicalCharacteristicSet_real (m : ℝ)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) v =
      ⋂ (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
        (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
        (_ : waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) = ∅),
        sectionClassicalCharacteristicSet m (complexifyLinearMap D) := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp D hD hWF ↦ ?_, fun h ↦ ?_⟩
  · by_contra hDξ
    exact (notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM_real m).2
      ⟨D, hD, hDξ, hWF⟩ hp
  · by_contra hp
    obtain ⟨D, hD, hDξ, hWF⟩ :=
      (notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM_real m).1 hp
    exact hDξ (h D hD hWF)

/-- **The `H^s` wave front set as an intersection of characteristic sets of real operators**
(Hörmander III, §18.1). For a distributional section `v` of the real bundle `V` and every real `m`,
`WF_s(v)` is the intersection of the characteristic sets of the real pseudodifferential operators
`D : Γ(V) → Γ(V)` of order `m` for which `D v` is microlocally `H^{s - m}` at every covector. -/
theorem sobolevWaveFrontSet_eq_iInter_sectionClassicalCharacteristicSet_real (s m : ℝ)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s v =
      ⋂ (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
        (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
        (_ : sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) = ∅),
        sectionClassicalCharacteristicSet m (complexifyLinearMap D) := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp D hD hWF ↦ ?_, fun h ↦ ?_⟩
  · by_contra hDξ
    exact (notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM_real m).2
      ⟨D, hD, hDξ, hWF⟩ hp
  · by_contra hp
    obtain ⟨D, hD, hDξ, hWF⟩ :=
      (notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM_real m).1 hp
    exact hDξ (h D hD hWF)

end TauCeti.BundleTest
