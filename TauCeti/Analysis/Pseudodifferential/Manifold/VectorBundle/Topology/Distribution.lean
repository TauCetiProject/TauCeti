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

This file proves that all these actions depend continuously on `P`, uniformly on bounded sets of
tests.

## The argument

Every step is an instance of the closed graph theorem, for the Fréchet space of operators and the
Fréchet space of bundle tests over a compact manifold
(`TauCeti.BundleTest.completeSpace_rightUniformSpace`). A value `(P u)(x)` is a finite sum of values
of matrix entries of `P`, operators on functions, so it depends continuously on `P`. Point values
separate bundle tests and are continuous on them, so `P Φ` depends continuously on `P` in the test
topology, for every bundle test `Φ`. Hence so does `∫ (Pᵗ φ) (t) = ∫ φ (P t)`, for every
dual-density test `φ` of `F` and test `t` of `E`. These integrals are continuous in `Pᵗ φ` and
determine it, so `Pᵗ φ` depends continuously on `P`. Since the operators form a barrelled space, the
Banach–Steinhaus theorem makes the dependence of `P Φ` and `Pᵗ φ` on `P` uniform for `Φ` and `φ` in
bounded sets.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `continuous_coe_apply`: the values `(P u)(x)` depend continuously on `P`.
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

/-- If the operators `L a : X → Y` depend continuously on `a`, uniformly on bounded sets, then so
does `T ∘ L a`, uniformly on compact sets, for a fixed continuous linear map `T : Y → G`. -/
private theorem continuous_precompCompactConvergenceCLM_apply
    {A X Y G : Type*} [TopologicalSpace A]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousConstSMul ℝ G] {L : A → X →L[ℝ] Y} (hL : Continuous L) (T : Y →L_c[ℝ] G) :
    Continuous fun a ↦ (L a).precompCompactConvergenceCLM G T := by
  have h : Continuous fun a ↦ (T : Y →L[ℝ] G) ∘L L a :=
    (ContinuousLinearMap.postcomp X (T : Y →L[ℝ] G)).continuous.comp hL
  -- Compact sets are bounded, so bounded convergence is finer than compact convergence.
  exact continuous_le_rng (UniformConvergenceCLM.topologicalSpace_mono (RingHom.id ℝ) G
    (𝔖₁ := {S | Bornology.IsVonNBounded ℝ S}) (𝔖₂ := {S | IsCompact S})
    fun _ hs ↦ IsCompact.isVonNBounded ℝ hs) h

/-- **The values of an operator between bundles depend continuously on it.** Over a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`, for a smooth section `u` of `E` and a point `x`, the value `(P u)(x)` in
the fibre of `F` is a continuous function of the classical pseudodifferential operator `P` of order
`m`. -/
theorem continuous_coe_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ P.val u x := by
  obtain ⟨α, _, a, b, ρ, θ, χ, hρ, hθ, hχ, v, ℓ, ℓ', σ, h⟩ :=
    exists_forall_eq_sum_comp_entry_comp n V E W F
  -- Finitely many matrix entries, operators on functions, determine `P`.
  have := VectorBundle.continuousSMul ℂ W F x
  have := VectorBundle.isTopologicalAddGroup ℂ W F x
  have hP (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m) : P.val u x = ∑ i, (entry (trivializationAt V E (a i)) (θ i) (hθ i) (v i)
        (trivializationAt W F (b i)) (χ i) (hχ i) (ℓ' i) P).val
          ((trivializationAt V E (a i)).cutoffFrameCoeff (ρ i) (hρ i) (ℓ i) u) x • σ i x := by
    conv_lhs => rw [h P]
    simp [LinearMap.sum_apply]
  simp only [hP]
  exact continuous_finsetSum _ fun i _ ↦
    ((classicalPseudodifferentialOperators.continuous_apply_of_hasCompactSupport
      (.of_compactSpace _) x).comp (continuous_entry _ _ _ _ _ _ _ _)).smul continuous_const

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

/-- **The transpose depends continuously on the operator.** Over a compact manifold modelled on
`ℝⁿ`, `n ≠ 0`, for a continuous linear map `T` on the bundle tests of `F`, for instance a
functional, the transpose `T ∘ P` depends continuously on the classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, uniformly on compact sets of tests. -/
theorem continuous_sectionPseudodifferentialDualCLM_apply {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul ℝ G]
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] G) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ sectionPseudodifferentialDualCLM P.val P.property T :=
  (continuous_precompCompactConvergenceCLM_apply
    continuous_sectionPseudodifferentialCLM T).congr fun P ↦ by
      ext Φ
      rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
        sectionPseudodifferentialDualCLM_apply]

/-! ### Dual-density tests and distributional sections -/

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]

/-- The identity `∫ (Pᵗ φ) (t) = ∫ φ (P t)`, as an identity of functionals of `φ` and `t`. -/
private theorem ofSection_densityTranspose_apply
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
    (t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    BundleDistribution.ofSection _ V (⇑t)
        ((sectionPseudodifferentialCLM P hP).densityTranspose φ) =
      ofSectionApplyCLM φ (sectionPseudodifferentialCLM P hP t) := by
  rw [ofSectionApplyCLM_apply,
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    BundleDistribution.ofSection_apply
      ((sectionPseudodifferentialCLM P hP t).contMDiff.continuous.locallyIntegrableSection _),
    integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply]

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
  exact (ofSection_densityTranspose_apply P.property φ t).symm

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
  (continuous_precompCompactConvergenceCLM_apply
    continuous_densityTranspose_sectionPseudodifferentialCLM u).congr fun P ↦ by
      ext φ
      rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
        ContinuousLinearMap.extendBundleDistributionCLM_apply]

end Real

end TauCeti.sectionClassicalPseudodifferentialOperators
