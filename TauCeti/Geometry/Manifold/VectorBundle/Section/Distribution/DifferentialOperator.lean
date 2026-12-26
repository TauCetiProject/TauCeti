/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalOperator

/-!
# Differential operators on distributional sections

Let `M` be a σ-compact Hausdorff manifold without boundary, with any model with corners on a
finite-dimensional real normed space, and `V`, `W` smooth real vector bundles of finite rank over
`M`. A differential operator `D : Γ(V) → Γ(W)` of order at most `m`, in Grothendieck's sense, acts
on distributional sections: a distributional section of `V` is a functional `T` on the compactly
supported sections of the dual-density bundle `Hom(V, |Λ|)`, and `D T` is the functional
`φ ↦ T (Dᵗ φ)`, for the density transpose `Dᵗ` of `D` (`LinearMap.densityTranspose`).

This is the general action `T ↦ T ∘ Aᵗ` of an operator `A` between bundle tests
(`ContinuousLinearMap.extendBundleDistributionCLM`), for the action `A` of `D` on bundle tests
(`TauCeti.BundleTest.localOperatorCLM`): the action of `Dᵗ` on dual-density tests is a density
transpose of `A` (`TauCeti.BundleTest.isDensityTranspose_localOperatorCLM_densityTranspose`). This
file defines the action of `D` on distributional sections in this way
(`TauCeti.BundleDistribution.differentialOperatorCLM`), evaluates it
(`TauCeti.BundleDistribution.differentialOperatorCLM_apply`), shows that it extends the action on
smooth sections (`TauCeti.BundleDistribution.differentialOperatorCLM_ofSection`), and that it is
compatible with composition, sums and identities
(`TauCeti.BundleDistribution.differentialOperatorCLM_comp`,
`TauCeti.BundleDistribution.differentialOperatorCLM_add`,
`TauCeti.BundleDistribution.differentialOperatorCLM_id`). These properties identify the action
through the uniqueness of density transposes on tests
(`ContinuousLinearMap.IsDensityTranspose.unique`), so they assume that the model space is a real
inner product space.

## Main definitions

* `TauCeti.BundleDistribution.differentialOperatorCLM`: the action of a differential operator on
  distributional sections.

## Main results

* `TauCeti.BundleTest.isDensityTranspose_localOperatorCLM_densityTranspose`: the density transpose
  of `D` acts on dual-density tests as a density transpose of the action of `D` on tests.
* `TauCeti.BundleDistribution.differentialOperatorCLM_ofSection`: the action extends that on smooth
  sections.
* `TauCeti.BundleDistribution.differentialOperatorCLM_comp`: the action of a composite is the
  composite of the actions.
* `TauCeti.BundleDistribution.differentialOperatorCLM_add`: the action of a sum is the sum of the
  actions.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §2 (the action of differential operators on distributional sections).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM

namespace TauCeti

/-! ### The action on distributional sections

The action of a differential operator on tests has a density transpose, and so defines the action
on distributional sections, over any boundaryless model with corners on a finite-dimensional
real normed space. -/

section NormedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {m : ℕ}

namespace BundleTest

/-- **The density transpose acts on tests as a density transpose.** For a differential operator
`D : Γ(V) → Γ(W)`, the action of its density transpose `Dᵗ` on the dual-density tests of `W` is a
density transpose, in the sense of `ContinuousLinearMap.IsDensityTranspose`, of the action of `D`
on the tests of `V`. -/
theorem isDensityTranspose_localOperatorCLM_densityTranspose
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m) :
    ContinuousLinearMap.IsDensityTranspose
      (localOperatorCLM D fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hD)
      (localOperatorCLM D.densityTranspose fun _ _ ↦
        differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (LinearMap.densityTranspose_mem_differentialOperators hD)) := by
  refine ContinuousLinearMap.isDensityTranspose_iff.2 fun φ t ↦ ?_
  simp only [localOperatorCLM_apply]
  exact ((LinearMap.isDensityTranspose_densityTranspose_of_mem_differentialOperators
    hD).integralDensity_eq _ _ (.inl (ContMDiffSection.mem_compactlySupported.1
      ((ofCompactlySupported _ _ _).symm t).property))).symm

end BundleTest

namespace BundleDistribution

/-- **The action of a differential operator on distributional sections.** A differential operator
`D : Γ(V) → Γ(W)` sends a distributional section `T` of `V` to the distributional section
`φ ↦ T (Dᵗ φ)` of `W`, where `Dᵗ` is the density transpose of `D`
(`LinearMap.densityTranspose`). It is the action `T ↦ T ∘ Aᵗ`
(`ContinuousLinearMap.extendBundleDistributionCLM`) of the action `A` of `D` on bundle tests. -/
def differentialOperatorCLM
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m) :
    BundleDistribution I M F V →L[ℝ] BundleDistribution I M G W :=
  (BundleTest.localOperatorCLM D fun _ _ ↦
    differentialOperators_section_apply_eq_zero_of_eventuallyEq hD).extendBundleDistributionCLM

end BundleDistribution

end NormedSpace

/-! ### Properties of the action

Identifying the action uses uniqueness of density transposes of operators on tests, for which the
model space is a finite-dimensional real inner product space. -/

section InnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {U : M → Type*} [TopologicalSpace (TotalSpace L U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle L U] [VectorBundle ℝ L U] [ContMDiffVectorBundle ∞ L U I]
  {D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {m k : ℕ}

namespace BundleDistribution

/-- The action of `D` on distributional sections is the transpose of the action of `Dᵗ` on
tests. -/
theorem differentialOperatorCLM_def
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m) :
    differentialOperatorCLM hD = BundleTest.localOperatorDualCLM D.densityTranspose fun _ _ ↦
      differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (LinearMap.densityTranspose_mem_differentialOperators hD) := by
  borelize E
  ext T φ
  rw [differentialOperatorCLM, ContinuousLinearMap.extendBundleDistributionCLM_apply,
    (BundleTest.isDensityTranspose_localOperatorCLM_densityTranspose hD).densityTranspose_eq,
    BundleTest.localOperatorDualCLM_apply]

/-- The value of `D T` at a dual-density test `φ` is the value of `T` at `Dᵗ φ`. -/
@[simp]
theorem differentialOperatorCLM_apply
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ m) (T : BundleDistribution I M F V)
    (φ : BundleTest I (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)) :
    differentialOperatorCLM hD T φ = T (BundleTest.localOperatorCLM D.densityTranspose
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (LinearMap.densityTranspose_mem_differentialOperators hD)) φ) := by
  rw [differentialOperatorCLM_def]
  exact BundleTest.localOperatorDualCLM_apply _ T φ

/-- **Composition.** On distributional sections, the composite of the actions of `R` and `D` is the
action of `R ∘ D`. The order bound `n` of the composite is a separate parameter. -/
theorem differentialOperatorCLM_comp
    {R : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; L, U⟯}
    (hR : R ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; L, U⟯ k)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m) {n : ℕ}
    (hRD : R ∘ₗ D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; L, U⟯ n) :
    (differentialOperatorCLM hR).comp (differentialOperatorCLM hD) =
      differentialOperatorCLM hRD := by
  borelize E
  rw [differentialOperatorCLM, differentialOperatorCLM, differentialOperatorCLM,
    BundleTest.localOperatorCLM_comp
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hR)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hD),
    ContinuousLinearMap.extendBundleDistributionCLM_comp
      ⟨_, BundleTest.isDensityTranspose_localOperatorCLM_densityTranspose hR⟩
      ⟨_, BundleTest.isDensityTranspose_localOperatorCLM_densityTranspose hD⟩]

/-- On distributional sections, the action of a sum of differential operators is the sum of their
actions. The order bound `n` of the sum is a separate parameter. -/
theorem differentialOperatorCLM_add {D' : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ k) {n : ℕ}
    (h : D + D' ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ n) :
    differentialOperatorCLM h = differentialOperatorCLM hD + differentialOperatorCLM hD' := by
  have hadd : (D + D').densityTranspose = D.densityTranspose + D'.densityTranspose :=
    ((LinearMap.isDensityTranspose_densityTranspose_of_mem_differentialOperators hD).add
      (LinearMap.isDensityTranspose_densityTranspose_of_mem_differentialOperators hD')
      (tsupport_differentialOperators_section_apply_subset hD)
      (tsupport_differentialOperators_section_apply_subset hD')
      (tsupport_differentialOperators_section_apply_subset
        (LinearMap.densityTranspose_mem_differentialOperators hD))
      (tsupport_differentialOperators_section_apply_subset
        (LinearMap.densityTranspose_mem_differentialOperators hD'))).densityTranspose_eq
  ext T φ
  rw [add_apply, add_apply, differentialOperatorCLM_apply, differentialOperatorCLM_apply,
    differentialOperatorCLM_apply, ← map_add]
  congr 1
  ext x
  simp [BundleTest.localOperatorCLM_apply, hadd]

/-- The identity acts on distributional sections as the identity. -/
@[simp]
theorem differentialOperatorCLM_id
    (h : LinearMap.id ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ m) :
    differentialOperatorCLM h = ContinuousLinearMap.id ℝ (BundleDistribution I M F V) := by
  borelize E
  rw [differentialOperatorCLM, BundleTest.localOperatorCLM_id,
    ContinuousLinearMap.extendBundleDistributionCLM_id]

variable [MeasurableSpace E] [BorelSpace E]

/-- On the distributional section of a smooth section, a differential operator acts by
differentiating the section. -/
@[simp]
theorem differentialOperatorCLM_ofSection
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ m) (u : Cₛ^∞⟮I; F, V⟯) :
    differentialOperatorCLM hD (ofSection I F u) = ofSection I G (D u) := by
  rw [differentialOperatorCLM]
  refine ContinuousLinearMap.extendBundleDistributionCLM_ofSection_of_integralDensity_eq
    (u.contMDiff.continuous.locallyIntegrableSection _)
    ((D u).contMDiff.continuous.locallyIntegrableSection _) fun φ ↦ ?_
  rw [(BundleTest.isDensityTranspose_localOperatorCLM_densityTranspose hD).densityTranspose_eq]
  simp only [BundleTest.localOperatorCLM_apply]
  exact ((LinearMap.isDensityTranspose_densityTranspose_of_mem_differentialOperators
    hD).integralDensity_eq u _ (.inr (ContMDiffSection.mem_compactlySupported.1
      ((BundleTest.ofCompactlySupported _ _ _).symm φ).property))).symm

end BundleDistribution

end InnerProductSpace

end TauCeti
