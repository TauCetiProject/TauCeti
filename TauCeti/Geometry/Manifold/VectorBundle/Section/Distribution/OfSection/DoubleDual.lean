/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DualDensityTest
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Pairing bundle tests with dual-density tests

Let `V → M` be a finite-rank smooth real vector bundle with density line `|Λ|`. A bundle test `u`
of `V` and a dual-density test `φ`, a bundle test of `Hom(V, |Λ|)`, pair to the number `∫ φ (u)`,
the integral of the compactly supported smooth density `x ↦ φ x (u x)`. It can be read in two
ways: as the distributional section of `u` (`TauCeti.BundleDistribution.ofSection`) evaluated on
`φ`, or as the distributional section of `φ`, a section of the bundle `Hom(V, |Λ|)`, evaluated on
the dual-density test of `Hom(V, |Λ|)` that corresponds to `u` under
`TauCeti.DualDensityTest.doubleDualEquiv`
(`TauCeti.BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm`). The first
reading is continuous and linear in `φ`, and the second in `u`: for fixed `φ`, the pairing is the
continuous linear functional `TauCeti.BundleTest.ofSectionApplyCLM φ` on the bundle tests. So the
pairing is continuous in each variable, the separate continuity that the Schwartz kernel theorem
asks of a bilinear map on bundle tests
(`LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous`).

On continuous sections `ofSection` is injective
(`TauCeti.BundleDistribution.ofSection_injective_of_continuous`). Applied to the dual-density
bundle, this says that a dual-density test `φ` is determined by its pairings `u ↦ ∫ φ (u)` with the
bundle tests (`TauCeti.BundleTest.ofSectionApplyCLM_injective`), that is by the integrals
`∫ φ (u)` (`TauCeti.BundleTest.ext_integralDensity`). The map that sends `φ` to all its pairings is
the injective continuous linear map `TauCeti.BundleTest.ofSectionPairingCLM`.

The same holds for smooth sections `σ` of `Hom(V, |Λ|)` without compact support: the integrals
`∫ σ (u)` with the bundle tests `u` supported in an open set determine `σ` there
(`TauCeti.eqOn_of_forall_integralDensity_apply_eq`), and so all of them determine `σ`
(`TauCeti.eq_of_forall_integralDensity_apply_eq`). Indeed, the pairing of a cutoff `g σ` with `u`
is that of `σ` with `g u` (`TauCeti.BundleTest.integralDensity_cutoff_apply`), and `g σ` is a
dual-density test.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Two readings of the pairing `∫ φ (u)`.** The distributional section of a bundle test `u`
evaluated on a dual-density test `φ` is the distributional section of `φ`, as a section of
`Hom(V, |Λ|)`, evaluated on the dual-density test corresponding to `u`: both integrate the density
`x ↦ φ x (u x)`. -/
theorem BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm
    (u : BundleTest I F V) (φ : DualDensityTest I M F V) :
    BundleDistribution.ofSection I F (⇑u) φ =
      BundleDistribution.ofSection I (F →L[ℝ] ℝ) (⇑φ) (DualDensityTest.doubleDualEquiv.symm u) := by
  rw [BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection I),
    BundleDistribution.ofSection_apply (φ.contMDiff.continuous.locallyIntegrableSection I)]
  simp only [DualDensityTest.doubleDualEquiv_symm_apply_apply]

/-- **The pairing `u ↦ ∫ φ (u)` with a fixed dual-density test `φ`**, as a continuous linear
functional on the bundle tests: the distributional section of `φ`, a section of `Hom(V, |Λ|)`,
evaluated on the dual-density test of `Hom(V, |Λ|)` corresponding to `u`. Its value on `u` is the
distributional section of `u` evaluated on `φ` (`TauCeti.BundleTest.ofSectionApplyCLM_apply`). -/
def BundleTest.ofSectionApplyCLM (φ : DualDensityTest I M F V) : BundleTest I F V →L[ℝ] ℝ :=
  BundleDistribution.ofSection I (F →L[ℝ] ℝ) (⇑φ) ∘L
    (DualDensityTest.doubleDualEquiv.symm : BundleTest I F V ≃L[ℝ] _).toContinuousLinearMap

/-- The pairing of `φ` with a bundle test `u` is the distributional section of `u` evaluated on
`φ`. -/
@[simp]
theorem BundleTest.ofSectionApplyCLM_apply (φ : DualDensityTest I M F V) (u : BundleTest I F V) :
    BundleTest.ofSectionApplyCLM φ u = BundleDistribution.ofSection I F (⇑u) φ :=
  (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm u φ).symm

/-- **The pairings of a dual-density test with all bundle tests**, as a continuous linear map: it
sends `φ` to the function `u ↦ ∫ φ (u)`, for the topology of pointwise convergence. It is injective
(`TauCeti.BundleTest.ofSectionPairingCLM_injective`), so it separates the dual-density tests, as the
closed graph theorem for maps into them asks. -/
def BundleTest.ofSectionPairingCLM : DualDensityTest I M F V →L[ℝ] (BundleTest I F V → ℝ) where
  toFun φ u := BundleDistribution.ofSection I F (⇑u) φ
  map_add' φ ψ := funext fun _ ↦ map_add _ φ ψ
  map_smul' c φ := funext fun _ ↦ map_smul _ c φ
  cont := continuous_pi fun u ↦ (BundleDistribution.ofSection I F (⇑u)).continuous

omit [FiniteDimensional ℝ F] in
/-- The value of `TauCeti.BundleTest.ofSectionPairingCLM φ` at a bundle test `u` is the
distributional section of `u` evaluated on `φ`. -/
@[simp]
theorem BundleTest.ofSectionPairingCLM_apply (φ : DualDensityTest I M F V) (u : BundleTest I F V) :
    BundleTest.ofSectionPairingCLM φ u = BundleDistribution.ofSection I F (⇑u) φ :=
  (rfl)

end

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **A dual-density test is determined by its pairings with the bundle tests**: if
`∫ φ (u) = ∫ ψ (u)` for every bundle test `u` of `V`, then `φ = ψ`. Through the identification of
the bundle tests of `V` with the dual-density tests of `Hom(V, |Λ|)`
(`TauCeti.DualDensityTest.doubleDualEquiv`), the hypothesis says that `φ` and `ψ`, as continuous
sections of `Hom(V, |Λ|)`, have the same distributional section. -/
theorem BundleTest.ofSectionApplyCLM_injective :
    Function.Injective (BundleTest.ofSectionApplyCLM (I := I) (F := F) (V := V)) := by
  intro φ ψ h
  have h' : BundleDistribution.ofSection I (F →L[ℝ] ℝ) ⇑φ =
      BundleDistribution.ofSection I (F →L[ℝ] ℝ) ⇑ψ := by
    refine DFunLike.ext _ _ fun χ ↦ ?_
    -- The pairing of `φ` with `u` is the distributional section of `φ` at the test of `u`.
    have key (φ : DualDensityTest I M F V) (u : BundleTest I F V) :
        BundleTest.ofSectionApplyCLM φ u = BundleDistribution.ofSection I (F →L[ℝ] ℝ) ⇑φ
          (DualDensityTest.doubleDualEquiv.symm u) :=
      (BundleTest.ofSectionApplyCLM_apply φ u).trans
        (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm u φ)
    have hχ := DFunLike.congr_fun h (DualDensityTest.doubleDualEquiv χ)
    rwa [key, key, ContinuousLinearEquiv.symm_apply_apply] at hχ
  exact BundleTest.ext fun x ↦ congrFun (BundleDistribution.ofSection_injective_of_continuous
    φ.contMDiff.continuous ψ.contMDiff.continuous h') x

/-- A dual-density test is determined by the function `u ↦ ∫ φ (u)` on the bundle tests. -/
theorem BundleTest.ofSectionPairingCLM_injective :
    Function.Injective (BundleTest.ofSectionPairingCLM (I := I) (F := F) (V := V)) := fun φ ψ h ↦
  BundleTest.ofSectionApplyCLM_injective <| ContinuousLinearMap.ext fun u ↦ by
    rw [BundleTest.ofSectionApplyCLM_apply, BundleTest.ofSectionApplyCLM_apply,
      ← BundleTest.ofSectionPairingCLM_apply, ← BundleTest.ofSectionPairingCLM_apply, h]

/-! ### Smooth sections of `Hom(V, |Λ|)` determined by their pairings -/

section Pairing

open Set

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Pairing the cutoff `g σ` of a smooth section `σ` of `Hom(V, |Λ|)` with a test `u` is pairing `σ`
with the test `g u`. -/
theorem BundleTest.integralDensity_cutoff_apply {g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hg : HasCompactSupport g)
    (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) (u : BundleTest I F V) :
    integralDensity (fun x ↦ BundleTest.cutoff (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle I M x) g hg σ x (u x)) =
      integralDensity fun x ↦ σ x (BundleTest.smulLeftCLM g u x) := by
  congr 1
  funext x
  simp

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F]

/-- **A dual-density test is determined by its integrals against the bundle tests**: if
`∫ φ (u) = ∫ ψ (u)` for every bundle test `u` of `V`, then `φ = ψ`. -/
theorem BundleTest.ext_integralDensity {φ ψ : DualDensityTest I M F V}
    (h : ∀ u : BundleTest I F V,
      integralDensity (fun x ↦ φ x (u x)) = integralDensity fun x ↦ ψ x (u x)) : φ = ψ := by
  borelize E
  refine BundleTest.ofSectionApplyCLM_injective (ContinuousLinearMap.ext fun u ↦ ?_)
  rw [BundleTest.ofSectionApplyCLM_apply, BundleTest.ofSectionApplyCLM_apply,
    BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection I),
    BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection I)]
  exact h u

/-- **A smooth section of `Hom(V, |Λ|)` is determined on an open set by its pairings with the tests
of `V` supported there.** -/
theorem eqOn_of_forall_integralDensity_apply_eq {O : Set M} (hO : IsOpen O)
    {σ τ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯}
    (h : ∀ u : BundleTest I F V, closure {x | u x ≠ 0} ⊆ O →
      integralDensity (fun x ↦ σ x (u x)) = integralDensity fun x ↦ τ x (u x)) :
    ∀ x ∈ O, σ x = τ x := by
  intro x hx
  obtain ⟨g, hg, hg1, hgc, hgO, -⟩ := isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset
    I hO (singleton_subset_iff.2 hx)
  let g' : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨g, hg⟩
  have key : BundleTest.cutoff (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x) g' hgc σ =
      BundleTest.cutoff (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x) g' hgc τ :=
    BundleTest.ext_integralDensity fun u ↦ by
      rw [BundleTest.integralDensity_cutoff_apply, BundleTest.integralDensity_cutoff_apply]
      exact h _ ((BundleTest.tsupport_smulLeftCLM_subset g' u).trans
        (inter_subset_left.trans hgO))
  have hgx : g' x = 1 := (nhdsSet_singleton (x := x) ▸ hg1).self_of_nhds
  simpa [hgx] using congrArg (fun s ↦ s x) key

/-- **A smooth section of `Hom(V, |Λ|)` is determined by its pairings with the tests of `V`.** -/
theorem eq_of_forall_integralDensity_apply_eq
    {σ τ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯}
    (h : ∀ u : BundleTest I F V,
      integralDensity (fun x ↦ σ x (u x)) = integralDensity fun x ↦ τ x (u x)) : σ = τ :=
  ContMDiffSection.ext fun x ↦
    eqOn_of_forall_integralDensity_apply_eq isOpen_univ (fun u _ ↦ h u) x (mem_univ x)

end Pairing

end TauCeti
