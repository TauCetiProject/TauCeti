/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DualDensityTest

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
(`LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous`). On a manifold without
boundary, the second reading shows that a dual-density test is determined by its pairings with the
bundle tests (`TauCeti.DualDensityTest.ext_integralDensity`), since distributional sections
determine continuous sections (`TauCeti.BundleDistribution.ofSection_injective_of_continuous`).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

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

end TauCeti

/-! ### Dual-density tests are determined by their pairings -/

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Dual-density tests are determined by their pairings with tests.** On a σ-compact Hausdorff
manifold without boundary, two dual-density tests `σ₁` and `σ₂` of `V` with `∫ σ₁ (t) = ∫ σ₂ (t)`
for every test `t` of `V` are equal. -/
theorem DualDensityTest.ext_integralDensity {σ₁ σ₂ : DualDensityTest I M F V}
    (h : ∀ t : BundleTest I F V,
      integralDensity (fun x ↦ σ₁ x (t x)) = integralDensity fun x ↦ σ₂ x (t x)) :
    σ₁ = σ₂ := by
  -- As sections of `Hom(V, |Λ|)`, `σ₁` and `σ₂` have the same distributional section, since the
  -- tests of `V` are the dual-density tests of `Hom(V, |Λ|)`.
  have hT : BundleDistribution.ofSection I (F →L[ℝ] ℝ) (⇑σ₁) =
      BundleDistribution.ofSection I (F →L[ℝ] ℝ) (⇑σ₂) := by
    refine DFunLike.ext _ _ fun ψ ↦ ?_
    obtain ⟨t, rfl⟩ := DualDensityTest.doubleDualEquiv.symm.surjective ψ
    have hi := t.contMDiff.continuous.locallyIntegrableSection I
    refine (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm t σ₁).symm.trans
      ((BundleDistribution.ofSection_apply hi σ₁).trans ((h t).trans ?_))
    exact ((BundleDistribution.ofSection_apply hi σ₂).symm.trans
      (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm t σ₂))
  exact BundleTest.ext fun x ↦ congrFun (BundleDistribution.ofSection_injective_of_continuous
    σ₁.contMDiff.continuous σ₂.contMDiff.continuous hT) x

end TauCeti
