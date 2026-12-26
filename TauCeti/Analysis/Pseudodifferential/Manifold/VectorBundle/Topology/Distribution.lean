/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.Module.RealAdditive
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Frechet
import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# The action on bundle tests and distributional sections depends continuously on the operator

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a compact
manifold `M` modelled on `ℝⁿ`, `n ≠ 0`. The classical pseudodifferential operators
`P : Γ(E) → Γ(F)` of order `m` form a Fréchet space for the coefficient and remainder seminorms of
their local symbols (`TauCeti.sectionClassicalPseudodifferentialOperators.instCompleteSpace`). Such
an operator acts on

* the bundle tests, `P : Γ_c(E) → Γ_c(F)` (`TauCeti.BundleTest.sectionPseudodifferentialCLM`), and
  by the transpose `T ↦ T ∘ P` on functionals on the bundle tests of `F`
  (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`);
* the dual-density tests, by its density transpose `Pᵗ : Γ_c(Hom(F, |Λ|)) → Γ_c(Hom(E, |Λ|))`, with
  `∫ (Pᵗ φ) (u) = ∫ φ (P u)` (`ContinuousLinearMap.densityTranspose`);
* the distributional sections, by `u ↦ u ∘ Pᵗ` (`ContinuousLinearMap.extendBundleDistributionCLM`).

This file proves that the actions on bundle tests and on dual-density tests depend continuously on
`P`, uniformly on bounded sets of tests; for a fixed functional `T` and a fixed distributional
section `u`, `T ∘ P` and `P u` depend continuously on `P`, uniformly on compact sets of tests.

## The argument

Every step is an instance of the closed graph theorem, for the Fréchet space of operators and the
Fréchet space of bundle tests over a compact manifold
(`TauCeti.BundleTest.completeSpace_rightUniformSpace`). The values `(P u)(x)` depend continuously on
`P` (`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_coe_apply`). Point values
separate bundle tests and are continuous on them, so `P Φ` depends continuously on `P` in the test
topology, for every bundle test `Φ`. Hence so does `∫ (Pᵗ φ) (t) = ∫ φ (P t)`, for every
dual-density test `φ` of `F` and test `t` of `E`. These integrals are continuous in `Pᵗ φ` and
determine it, so `Pᵗ φ` depends continuously on `P`. Since the operators form a barrelled space, the
Banach–Steinhaus theorem makes the dependence of `P Φ` and `Pᵗ φ` on `P` uniform for `Φ` and `φ` in
bounded sets.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `continuous_sectionPseudodifferentialCLM`: the action on bundle tests depends continuously on `P`,
  for uniform convergence on bounded sets, and in particular pointwise
  (`continuous_sectionPseudodifferentialCLM_apply`).
* `continuous_densityTranspose_sectionPseudodifferentialCLM` and
  `continuous_densityTranspose_sectionPseudodifferentialCLM_apply`: the same for the density
  transpose.
* `continuous_sectionPseudodifferentialDualCLM_apply` and
  `continuous_extendBundleDistributionCLM_sectionPseudodifferentialCLM_apply`: the transpose `T ∘ P`
  of a fixed functional `T`, and the image `P u` of a fixed distributional section `u`, depend
  continuously on `P`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorems 2.6 and 2.15 (the
  Banach–Steinhaus and closed graph theorems).
-/

public section

noncomputable section

open Bundle Module Topology
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.sectionClassicalPseudodifferentialOperators

open BundleTest

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

/-! ### Bundle tests -/

section Real

variable [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)]

/-- **The action on a bundle test depends continuously on the operator.** Over a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`, for a bundle test `Φ` of `E`, the test `P Φ` of `F` depends continuously
on the classical pseudodifferential operator `P` of order `m`, in the test topology. -/
theorem continuous_sectionPseudodifferentialCLM_apply
    (Φ : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ sectionPseudodifferentialCLM P.val P.property Φ := by
  let _ := IsTopologicalAddGroup.rightUniformSpace (BundleTest 𝓘(ℝ, CoordinateSpace n) W F)
  have : IsUniformAddGroup (BundleTest 𝓘(ℝ, CoordinateSpace n) W F) :=
    isUniformAddGroup_of_addCommGroup
  have := completeSpace_rightUniformSpace 𝓘(ℝ, CoordinateSpace n) W F
  have (x : M) := VectorBundle.continuousSMul ℝ W F x
  have (x : M) := FiberBundle.t2Space W F x
  let e : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m →+ BundleTest 𝓘(ℝ, CoordinateSpace n) W F :=
    AddMonoidHom.mk' (fun P ↦ sectionPseudodifferentialCLM P.val P.property Φ) fun P Q ↦ by
      exact DFunLike.congr_fun (sectionPseudodifferentialCLM_add P.property Q.property
        (P + Q).property) Φ
  -- The point values `s ↦ s x` are continuous on the Fréchet space of tests and separate them.
  let g : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →+ ∀ x, F x :=
    AddMonoidHom.mk' (fun s x ↦ s x) fun _ _ ↦ rfl
  refine e.continuous_of_injective_comp g (continuous_pi continuous_eval_const)
    (fun s t h ↦ BundleTest.ext (congrFun h)) (continuous_pi fun x ↦ ?_)
  exact (continuous_coe_apply ((ofCompactlySupported _ V E).symm Φ).val x).congr fun P ↦
    (sectionPseudodifferentialCLM_apply P.property Φ x).symm

/-- **The action on bundle tests depends continuously on the operator**, for the topology of uniform
convergence on bounded sets of tests. -/
theorem continuous_sectionPseudodifferentialCLM :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ sectionPseudodifferentialCLM P.val P.property :=
  have : BaireSpace (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m) := baireSpace_of_complete_isUniformAddGroup
  (AddMonoidHom.mk' (fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m ↦ sectionPseudodifferentialCLM P.val P.property) fun P Q ↦
    sectionPseudodifferentialCLM_add P.property Q.property (P + Q).property
    ).continuous_of_barrelledSpace continuous_sectionPseudodifferentialCLM_apply

/-- Postcomposition by a fixed `T` carries continuity for bounded convergence to continuity for
compact convergence: if `A x` depends continuously on `x`, uniformly on bounded sets, then so does
`T ∘ A x`, uniformly on compact sets. -/
private theorem continuous_postcomp_compactConvergence {X D K H : Type*} [TopologicalSpace X]
    [AddCommGroup D] [Module ℝ D] [TopologicalSpace D] [IsTopologicalAddGroup D]
    [ContinuousSMul ℝ D]
    [AddCommGroup K] [Module ℝ K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [ContinuousConstSMul ℝ K] [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [ContinuousConstSMul ℝ H]
    {A : X → D →L[ℝ] K} (hA : Continuous A) (T : K →L_c[ℝ] H) {f : X → D →L_c[ℝ] H}
    (hf : ∀ x d, f x d = T (A x d)) : Continuous f :=
  ((((ContinuousLinearMap.toUniformConvergenceCLM _ H {S | IsCompact S}).symm
    T).postcompCompactConvergenceCLM D).continuous.comp
      ((ContinuousLinearMap.toUniformConvergenceCLM_continuous _ _ {S | IsCompact S}
        fun _ hS ↦ hS.isVonNBounded ℝ).comp hA)).congr fun x ↦ by
      ext d
      rw [Function.comp_apply, ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply,
        ContinuousLinearMap.toUniformConvergenceCLM_symm_apply, Function.comp_apply,
        ContinuousLinearMap.toUniformConvergenceCLM_apply, hf]

/-- **The transpose depends continuously on the operator.** Over a compact manifold modelled on
`ℝⁿ`, `n ≠ 0`, for a continuous linear map `T` on the bundle tests of `F`, for instance a
functional, the transpose `T ∘ P` depends continuously on the classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, uniformly on compact sets of tests. -/
theorem continuous_sectionPseudodifferentialDualCLM_apply {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul ℝ G]
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] G) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ sectionPseudodifferentialDualCLM P.val P.property T :=
  continuous_postcomp_compactConvergence continuous_sectionPseudodifferentialCLM T fun P Φ ↦
    sectionPseudodifferentialDualCLM_apply P.property T Φ

/-! ### Dual-density tests and distributional sections -/

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]

/-- **The density transpose of a test depends continuously on the operator.** Over a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, for a dual-density test `φ` of `F`, the dual-density test `Pᵗ φ`
of `E`, with `∫ (Pᵗ φ) (u) = ∫ φ (P u)`, depends continuously on the classical pseudodifferential
operator `P : Γ(E) → Γ(F)` of order `m`, in the test topology. -/
theorem continuous_densityTranspose_sectionPseudodifferentialCLM_apply
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      (sectionPseudodifferentialCLM P.val P.property).densityTranspose φ := by
  let _ := IsTopologicalAddGroup.rightUniformSpace (DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E)
  have : IsUniformAddGroup (DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) :=
    isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) :=
    completeSpace_rightUniformSpace 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ) _
  let e : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m →+ DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E :=
    AddMonoidHom.mk' (fun P ↦ (sectionPseudodifferentialCLM P.val P.property).densityTranspose φ)
      fun P Q ↦ by
        exact DFunLike.congr_fun (densityTranspose_sectionPseudodifferentialCLM_add P.property
          Q.property (P + Q).property) φ
  -- The pairings `ψ ↦ ∫ ψ (t)` with tests `t` of `E` are continuous and separate the tests `ψ`.
  let g : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E →+
      BundleTest 𝓘(ℝ, CoordinateSpace n) V E → ℝ :=
    AddMonoidHom.mk' (fun ψ t ↦ BundleDistribution.ofSection _ V (⇑t) ψ) fun _ _ ↦
      funext fun _ ↦ map_add _ _ _
  refine e.continuous_of_injective_comp g (continuous_pi fun t ↦ ContinuousLinearMap.continuous _)
    (fun ψ ψ' h ↦ ofSectionApplyCLM_injective <| ContinuousLinearMap.ext fun t ↦ by
      rw [ofSectionApplyCLM_apply, ofSectionApplyCLM_apply]
      exact congrFun h t) (continuous_pi fun t ↦ ?_)
  refine ((ofSectionApplyCLM φ).continuous.comp
    (continuous_sectionPseudodifferentialCLM_apply t)).congr fun P ↦ ?_
  have := DFunLike.congr_fun ((isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM
    P.property).extendBundleDistributionCLM_ofSection t) φ
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply] at this
  simp only [Function.comp_apply, ofSectionApplyCLM_apply, e, g, AddMonoidHom.mk'_apply]
  exact this.symm

/-- **The density transpose depends continuously on the operator**, for the topology of uniform
convergence on bounded sets of dual-density tests. -/
theorem continuous_densityTranspose_sectionPseudodifferentialCLM :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ (sectionPseudodifferentialCLM P.val P.property).densityTranspose :=
  have : BaireSpace (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m) := baireSpace_of_complete_isUniformAddGroup
  (AddMonoidHom.mk' (fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m ↦ (sectionPseudodifferentialCLM P.val P.property).densityTranspose)
      fun P Q ↦
    densityTranspose_sectionPseudodifferentialCLM_add P.property Q.property (P + Q).property
    ).continuous_of_barrelledSpace continuous_densityTranspose_sectionPseudodifferentialCLM_apply

/-- **The action on a distributional section depends continuously on the operator.** Over a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, the image `P u` of a fixed distributional section `u` of `E`
depends continuously on the classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, in
the topology of the distributional sections of `F`. -/
theorem continuous_extendBundleDistributionCLM_sectionPseudodifferentialCLM_apply
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      (sectionPseudodifferentialCLM P.val P.property).extendBundleDistributionCLM u :=
  continuous_postcomp_compactConvergence continuous_densityTranspose_sectionPseudodifferentialCLM u
    fun _ φ ↦ ContinuousLinearMap.extendBundleDistributionCLM_apply u φ

end Real

end TauCeti.sectionClassicalPseudodifferentialOperators
