/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# Density transposes of operators between bundle tests

Let `W → N` and `V → M` be finite-rank smooth real vector bundles, with density lines `|Λ|_N` and
`|Λ|_M`, and let `A : Γ_c(W) → Γ_c(V)` be a continuous linear map between their bundle tests
(`TauCeti.BundleTest`). A continuous linear map `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))`
between the dual-density tests (`TauCeti.DualDensityTest`) is a **density transpose** of `A`
(`ContinuousLinearMap.IsDensityTranspose`) when

`∫ φ (A t) = ∫ (B φ) (t)`

for every dual-density test `φ` of `V` and every test `t` of `W`. The integrals are integrals of
compactly supported smooth densities (`TauCeti.integralDensity`), so the notion uses no measure,
metric or orientation. It is the test-level form of the density transpose of an operator on smooth
sections (`LinearMap.IsDensityTranspose`).

A density transpose is unique (`ContinuousLinearMap.IsDensityTranspose.unique`): a dual-density
test is determined by its pairings with the tests, since distributional sections determine
continuous sections (`TauCeti.BundleDistribution.ofSection_injective_of_continuous`).
`ContinuousLinearMap.densityTranspose A` picks it when it exists. Density transposition reverses
composition (`ContinuousLinearMap.IsDensityTranspose.comp`).

The density transpose is what extends `A` to distributional sections, the continuous linear
functionals on the dual-density tests (`TauCeti.BundleDistribution`): the continuous linear map
`ContinuousLinearMap.extendBundleDistributionCLM A` sends `T` to `T ∘ Aᵗ`. When `A` has a density
transpose this extends `A`: the distributional section of a test `t` goes to that of `A t`
(`ContinuousLinearMap.IsDensityTranspose.extendBundleDistributionCLM_ofSection`). The kernel of a
density transpose is the transposed kernel of `A`
(`ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel`).

## Main definitions

* `ContinuousLinearMap.IsDensityTranspose A B`: `B` is a density transpose of `A`.
* `ContinuousLinearMap.densityTranspose A`: the density transpose of `A`, if there is one, and
  `0` otherwise.
* `ContinuousLinearMap.extendBundleDistributionCLM A`: the action `T ↦ T ∘ Aᵗ` of `A` on
  distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities and distributional sections on manifolds, and the
  extension of operators to them by transposition).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff CompactConvergenceCLM

namespace ContinuousLinearMap

open TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
  {B B₁ B₂ : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}

/-- A continuous linear map `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` between dual-density
tests is a *density transpose* of the continuous linear map `A : Γ_c(W) → Γ_c(V)` between bundle
tests when `∫ φ (A t) = ∫ (B φ) (t)` for every dual-density test `φ` of `V` and every test `t` of
`W`. The integrals are integrals of densities (`TauCeti.integralDensity`), with no choice of
measure or metric. -/
def IsDensityTranspose (A : BundleTest J F' W →L[ℝ] BundleTest I F V)
    (B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W) : Prop :=
  ∀ φ t, integralDensity (fun x ↦ φ x (A t x)) = integralDensity fun y ↦ B φ y (t y)

/-- Unfolding `ContinuousLinearMap.IsDensityTranspose`. -/
theorem isDensityTranspose_iff :
    A.IsDensityTranspose B ↔
      ∀ φ t, integralDensity (fun x ↦ φ x (A t x)) = integralDensity fun y ↦ B φ y (t y) :=
  Iff.rfl

open Classical in
/-- The density transpose of a continuous linear map `A : Γ_c(W) → Γ_c(V)` between bundle tests:
a continuous linear map `B` between the dual-density tests with `∫ φ (A t) = ∫ (B φ) (t)`
(`ContinuousLinearMap.IsDensityTranspose`), if there is one, and `0` otherwise. On a σ-compact
Hausdorff manifold without boundary it is unique (`ContinuousLinearMap.IsDensityTranspose.unique`).
-/
def densityTranspose (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W :=
  if h : ∃ B, A.IsDensityTranspose B then h.choose else 0

/-- If `A` has a density transpose, then `A.densityTranspose` is one. -/
theorem IsDensityTranspose.isDensityTranspose_densityTranspose (h : A.IsDensityTranspose B) :
    A.IsDensityTranspose A.densityTranspose := by
  have h' : ∃ B, A.IsDensityTranspose B := ⟨B, h⟩
  rw [densityTranspose, dite_eq_left h']
  exact h'.choose_spec

/-- **Density transposition reverses composition.** If `B` is a density transpose of
`A : Γ_c(W) → Γ_c(V)` and `B'` one of `A' : Γ_c(V) → Γ_c(U)`, then `B ∘ B'` is a density transpose
of `A' ∘ A`. -/
theorem IsDensityTranspose.comp {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U]
    [VectorBundle ℝ F'' U] [ContMDiffVectorBundle ∞ F'' U I]
    {A' : BundleTest I F V →L[ℝ] BundleTest I F'' U}
    {B' : DualDensityTest I M F'' U →L[ℝ] DualDensityTest I M F V}
    (h' : A'.IsDensityTranspose B') (h : A.IsDensityTranspose B) :
    (A'.comp A).IsDensityTranspose (B.comp B') := fun φ t ↦ by
  simpa only [comp_apply] using (h' φ (A t)).trans (h (B' φ) t)

/-- The identity is its own density transpose. -/
theorem isDensityTranspose_id :
    (ContinuousLinearMap.id ℝ (BundleTest I F V)).IsDensityTranspose
      (ContinuousLinearMap.id ℝ (DualDensityTest I M F V)) := fun _ _ ↦ rfl

/-! ### The action on distributional sections -/

/-- **The action of an operator between bundle tests on distributional sections.** A continuous
linear map `A : Γ_c(W) → Γ_c(V)` sends a distributional section `T` of `W`, a continuous linear
functional on the dual-density tests of `W`, to the distributional section `T ∘ Aᵗ` of `V`, where
`Aᵗ` is its density transpose (`ContinuousLinearMap.densityTranspose`). When `A` has a density
transpose this extends `A`
(`ContinuousLinearMap.IsDensityTranspose.extendBundleDistributionCLM_ofSection`). -/
def extendBundleDistributionCLM (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    BundleDistribution J N F' W →L[ℝ] BundleDistribution I M F V :=
  A.densityTranspose.precompCompactConvergenceCLM ℝ

/-- The action of `A` on a distributional section `T` evaluates `T` at the density transpose of the
test. -/
@[simp]
theorem extendBundleDistributionCLM_apply (T : BundleDistribution J N F' W)
    (φ : DualDensityTest I M F V) :
    A.extendBundleDistributionCLM T φ = T (A.densityTranspose φ) :=
  precompCompactConvergenceCLM_apply_apply _ _ _

end ContinuousLinearMap

/-! ### Uniqueness -/

namespace ContinuousLinearMap

open TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W I]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  [ContMDiffVectorBundle ∞ F'' U I]
  {A : BundleTest I F' W →L[ℝ] BundleTest I F V}
  {B B₁ B₂ : DualDensityTest I M F V →L[ℝ] DualDensityTest I M F' W}
  {A' : BundleTest I F V →L[ℝ] BundleTest I F'' U}
  {B' : DualDensityTest I M F'' U →L[ℝ] DualDensityTest I M F V}

/-- **Dual-density tests are determined by their pairings with tests.** On a σ-compact Hausdorff
manifold without boundary, two dual-density tests `σ₁` and `σ₂` of `W` with `∫ σ₁ (t) = ∫ σ₂ (t)`
for every test `t` of `W` are equal. -/
theorem _root_.TauCeti.DualDensityTest.ext_integralDensity
    {σ₁ σ₂ : DualDensityTest I M F' W}
    (h : ∀ t : BundleTest I F' W,
      integralDensity (fun x ↦ σ₁ x (t x)) = integralDensity fun x ↦ σ₂ x (t x)) :
    σ₁ = σ₂ := by
  -- As sections of `Hom(W, |Λ|)`, `σ₁` and `σ₂` have the same distributional section, since the
  -- tests of `W` are the dual-density tests of `Hom(W, |Λ|)`.
  have hT : BundleDistribution.ofSection I (F' →L[ℝ] ℝ) (⇑σ₁) =
      BundleDistribution.ofSection I (F' →L[ℝ] ℝ) (⇑σ₂) := by
    refine DFunLike.ext _ _ fun ψ ↦ ?_
    obtain ⟨t, rfl⟩ := DualDensityTest.doubleDualEquiv.symm.surjective ψ
    have hi := t.contMDiff.continuous.locallyIntegrableSection I
    refine (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm t σ₁).symm.trans
      ((BundleDistribution.ofSection_apply hi σ₁).trans ((h t).trans ?_))
    exact ((BundleDistribution.ofSection_apply hi σ₂).symm.trans
      (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm t σ₂))
  exact BundleTest.ext fun x ↦ congrFun (BundleDistribution.ofSection_injective_of_continuous
    σ₁.contMDiff.continuous σ₂.contMDiff.continuous hT) x

/-- **Uniqueness of density transposes.** On a σ-compact Hausdorff manifold without boundary, a
continuous linear map between bundle tests has at most one density transpose. -/
theorem IsDensityTranspose.unique (h₁ : A.IsDensityTranspose B₁) (h₂ : A.IsDensityTranspose B₂) :
    B₁ = B₂ :=
  ContinuousLinearMap.ext fun φ ↦ DualDensityTest.ext_integralDensity fun t ↦
    (h₁ φ t).symm.trans (h₂ φ t)

/-- A density transpose of `A` is `A.densityTranspose`. -/
theorem IsDensityTranspose.densityTranspose_eq (h : A.IsDensityTranspose B) :
    A.densityTranspose = B :=
  h.isDensityTranspose_densityTranspose.unique h

/-- `B` is a density transpose of `A` exactly when `A` has one and `B` is `A.densityTranspose`. -/
theorem isDensityTranspose_iff_densityTranspose_eq :
    A.IsDensityTranspose B ↔ (∃ B', A.IsDensityTranspose B') ∧ A.densityTranspose = B :=
  ⟨fun h ↦ ⟨⟨B, h⟩, h.densityTranspose_eq⟩, fun ⟨⟨_, h⟩, hB⟩ ↦
    hB ▸ h.isDensityTranspose_densityTranspose⟩

/-- The density transpose of the identity is the identity. -/
@[simp]
theorem densityTranspose_id [FiniteDimensional ℝ F] :
    (ContinuousLinearMap.id ℝ (BundleTest I F V)).densityTranspose =
      ContinuousLinearMap.id ℝ (DualDensityTest I M F V) :=
  isDensityTranspose_id.densityTranspose_eq

/-- **Density transposition reverses composition**, for the chosen density transposes:
`(A' ∘ A)ᵗ = Aᵗ ∘ A'ᵗ` when `A` and `A'` have density transposes. -/
theorem densityTranspose_comp [FiniteDimensional ℝ F] (h' : A'.IsDensityTranspose B')
    (h : A.IsDensityTranspose B) :
    (A'.comp A).densityTranspose = A.densityTranspose.comp A'.densityTranspose := by
  rw [h.densityTranspose_eq, h'.densityTranspose_eq]
  exact (h'.comp h).densityTranspose_eq

/-- **Operators with a density transpose extend to distributional sections.** If `A` has a
density transpose, its action on distributional sections sends the distributional section of a
test `t` of `W` to the distributional section of `A t`. -/
theorem IsDensityTranspose.extendBundleDistributionCLM_ofSection (h : A.IsDensityTranspose B)
    (t : BundleTest I F' W) :
    A.extendBundleDistributionCLM (BundleDistribution.ofSection I F' (⇑t)) =
      BundleDistribution.ofSection I F (⇑(A t)) := by
  refine DFunLike.ext _ _ fun φ ↦ ?_
  rw [extendBundleDistributionCLM_apply, h.densityTranspose_eq]
  exact (BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection I)
    _).trans ((h φ t).symm.trans (BundleDistribution.ofSection_apply
      ((A t).contMDiff.continuous.locallyIntegrableSection I) φ).symm)

/-- The action on distributional sections of the identity is the identity. -/
@[simp]
theorem extendBundleDistributionCLM_id [FiniteDimensional ℝ F] :
    (ContinuousLinearMap.id ℝ (BundleTest I F V)).extendBundleDistributionCLM =
      ContinuousLinearMap.id ℝ (BundleDistribution I M F V) := by
  ext T φ
  simp

/-- **The action on distributional sections of a composite** is the composite of the actions, when
both operators have density transposes. -/
theorem extendBundleDistributionCLM_comp [FiniteDimensional ℝ F] (h' : A'.IsDensityTranspose B')
    (h : A.IsDensityTranspose B) :
    (A'.comp A).extendBundleDistributionCLM =
      A'.extendBundleDistributionCLM.comp A.extendBundleDistributionCLM := by
  ext T φ
  simp [densityTranspose_comp h' h]

end ContinuousLinearMap
