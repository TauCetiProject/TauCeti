/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Localization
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

Over a σ-compact manifold `M`, not necessarily compact, the operators need not form a Fréchet space
and the supports of `P Φ` need not be locally bounded in `P`. The pointwise statements hold in the
following form: if the operators `T a` depend additively and continuously on `a` in a real F-space
`A`, and all their outputs are supported in one compact set `K`, then `(T a) Φ` depends continuously
on `a`, and so does `(T a)ᵗ φ` if every `T a` also vanishes on the sections vanishing on `K`. For
compact `M` this applies to `T = id` and `K = M`.

## The argument

The pointwise statements are instances of the closed graph theorem, for the F-space `A` and the
Fréchet space of bundle tests supported in `K`
(`TauCeti.BundleTest.continuous_of_injective_comp_of_forall_tsupport_subset`). For a compactly
supported section `u`, the values `(P u)(x)` depend continuously on `P`
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_coe_apply_of_isCompact_tsupport`).
Point values separate bundle tests and are continuous on them, so `(T a) Φ` depends continuously on
`a` in the test topology, for every bundle test `Φ`. Hence so does
`∫ ((T a)ᵗ φ) (t) = ∫ φ ((T a) t)`, for every dual-density test `φ` of `F` and test `t` of `E`.
These integrals are continuous in `(T a)ᵗ φ` and determine it, so `(T a)ᵗ φ` depends continuously on
`a`. Over a compact manifold the operators form a barrelled space, and the Banach–Steinhaus theorem
makes the dependence of `P Φ` and `Pᵗ φ` on `P` uniform for `Φ` and `φ` in bounded sets.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`. The first item
holds over σ-compact manifolds, the others over compact ones.

* `continuous_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset` and
  `continuous_densityTranspose_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset`: the
  action on a bundle test and the density transpose of a dual-density test, for families of
  operators with outputs supported in a fixed compact set.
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
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

section Real

variable [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)]

/-! ### Families of operators with a common compact support -/

section Family

variable [SigmaCompactSpace M] {A : Type*} [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [IsUniformAddGroup A] [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A]
  [ContinuousSMul ℝ A]
  {T : A →+ sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
    (F := F) m}

/-- **The action of a family of operators on a bundle test is continuous.** Over a σ-compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, let `T a` be classical pseudodifferential operators
`Γ(E) → Γ(F)` of order `m`, depending additively and continuously on `a` in a real F-space `A`, for
instance a Fréchet space, with all outputs supported in one compact set. Then for every bundle test
`Φ` of `E` the test `(T a) Φ` of `F` depends continuously on `a`, in the test topology. -/
theorem continuous_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset
    (hT : Continuous T) {K : Set M} (hK : IsCompact K)
    (hTK : ∀ a u, ((T a).val u).tsupport ⊆ K) (Φ : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    Continuous fun a ↦ sectionPseudodifferentialCLM (T a).val (T a).property Φ := by
  have (x : M) := VectorBundle.continuousSMul ℝ W F x
  have (x : M) := FiberBundle.t2Space W F x
  let e : A →+ BundleTest 𝓘(ℝ, CoordinateSpace n) W F :=
    AddMonoidHom.mk' (fun a ↦ sectionPseudodifferentialCLM (T a).val (T a).property Φ)
      fun a b ↦ BundleTest.ext fun x ↦ by simp
  -- The point values `s ↦ s x` are continuous on the tests and separate them.
  let g : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →+ ∀ x, F x :=
    AddMonoidHom.mk' (fun s x ↦ s x) fun _ _ ↦ rfl
  refine continuous_of_injective_comp_of_forall_tsupport_subset e hK (fun a ↦ ?_) g
    (continuous_pi continuous_eval_const) (fun s t h ↦ BundleTest.ext (congrFun h))
    (continuous_pi fun x ↦ ?_)
  · have := hTK a ((ofCompactlySupported _ V E).symm Φ).val
    simpa [e, ContMDiffSection.tsupport_def] using this
  · exact ((continuous_coe_apply_of_isCompact_tsupport (ContMDiffSection.mem_compactlySupported.1
      ((ofCompactlySupported _ V E).symm Φ).property) x).comp hT).congr fun a ↦
        (sectionPseudodifferentialCLM_apply (T a).property Φ x).symm

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]

/-- If `P` vanishes on the sections vanishing on the compact set `K`, then the density transpose of
`P` has all its outputs supported in `K`. -/
theorem _root_.TauCeti.BundleTest.tsupport_densityTranspose_sectionPseudodifferentialCLM_subset
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {K : Set M} (hK : IsCompact K)
    (hPK : ∀ u, (∀ x ∈ K, u x = 0) → P u = 0)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) :
    closure {x | (sectionPseudodifferentialCLM P hP).densityTranspose φ x ≠ 0} ⊆ K := by
  refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
  by_contra hxK
  refine hx (((isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP
    ).forall_apply_eq_zero_iff isOpen_univ hK.isClosed.isOpen_compl).2 (fun t ht z _ ↦ ?_) φ
      (Set.subset_univ _) x hxK)
  rw [sectionPseudodifferentialCLM_apply, hPK _ fun y hy ↦ ?_]
  · rfl
  · by_contra hty
    exact ht (subset_closure hty) hy

/-- **The density transposes of a family of operators are continuous on tests.** Over a σ-compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, let `T a` be classical pseudodifferential operators
`Γ(E) → Γ(F)` of order `m`, depending additively and continuously on `a` in a real F-space `A`, with
all outputs supported in one compact set `K`, and vanishing on the sections vanishing on `K`. Then
for every dual-density test `φ` of `F` the dual-density test `(T a)ᵗ φ` of `E` depends continuously
on `a`, in the test topology. -/
theorem continuous_densityTranspose_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset
    (hT : Continuous T) {K : Set M} (hK : IsCompact K)
    (hTK : ∀ a u, ((T a).val u).tsupport ⊆ K) (hTK' : ∀ a u, (∀ x ∈ K, u x = 0) → (T a).val u = 0)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) :
    Continuous fun a ↦ (sectionPseudodifferentialCLM (T a).val (T a).property).densityTranspose φ
      := by
  let e : A →+ DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E :=
    AddMonoidHom.mk' (fun a ↦
      (sectionPseudodifferentialCLM (T a).val (T a).property).densityTranspose φ) fun a b ↦ by
        have := densityTranspose_sectionPseudodifferentialCLM_add (T a).property (T b).property
          (T a + T b).property
        simp only [map_add]
        exact DFunLike.congr_fun this φ
  -- The pairings `ψ ↦ ∫ ψ (t)` with tests `t` of `E` are continuous and separate the tests `ψ`.
  let g : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E →+
      BundleTest 𝓘(ℝ, CoordinateSpace n) V E → ℝ :=
    AddMonoidHom.mk' (fun ψ t ↦ BundleDistribution.ofSection _ V (⇑t) ψ) fun _ _ ↦
      funext fun _ ↦ map_add _ _ _
  refine continuous_of_injective_comp_of_forall_tsupport_subset e hK
    (fun a ↦ tsupport_densityTranspose_sectionPseudodifferentialCLM_subset _ hK (hTK' a) φ) g
    (continuous_pi fun t ↦ ContinuousLinearMap.continuous _)
    (fun ψ ψ' h ↦ ofSectionApplyCLM_injective <| ContinuousLinearMap.ext fun t ↦ by
      rw [ofSectionApplyCLM_apply, ofSectionApplyCLM_apply]
      exact congrFun h t) (continuous_pi fun t ↦ ?_)
  refine ((ofSectionApplyCLM φ).continuous.comp
    (continuous_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset hT hK hTK t)).congr
      fun a ↦ ?_
  have := DFunLike.congr_fun ((isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM
    (T a).property).extendBundleDistributionCLM_ofSection t) φ
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply] at this
  simp only [Function.comp_apply, ofSectionApplyCLM_apply, e, g, AddMonoidHom.mk'_apply]
  exact this.symm

end Family

variable [CompactSpace M]

/-! ### Bundle tests -/

/-- **The action on a bundle test depends continuously on the operator.** Over a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`, for a bundle test `Φ` of `E`, the test `P Φ` of `F` depends continuously
on the classical pseudodifferential operator `P` of order `m`, in the test topology. -/
theorem continuous_sectionPseudodifferentialCLM_apply
    (Φ : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ sectionPseudodifferentialCLM P.val P.property Φ :=
  have : ContinuousSMul ℝ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m) := IsScalarTower.continuousSMul ℂ
  continuous_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset
    (T := AddMonoidHom.id _) continuous_id isCompact_univ (fun _ _ ↦ Set.subset_univ _) Φ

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
  ContinuousLinearMap.continuous_postcomp_compactConvergence continuous_sectionPseudodifferentialCLM
    T fun P Φ ↦ sectionPseudodifferentialDualCLM_apply P.property T Φ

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
      (sectionPseudodifferentialCLM P.val P.property).densityTranspose φ :=
  have : ContinuousSMul ℝ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m) := IsScalarTower.continuousSMul ℂ
  continuous_densityTranspose_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset
    (T := AddMonoidHom.id _) continuous_id isCompact_univ (fun _ _ ↦ Set.subset_univ _)
    (fun P u hu ↦ by rw [show u = 0 from ContMDiffSection.ext fun x ↦ hu x trivial, map_zero]) φ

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
  ContinuousLinearMap.continuous_postcomp_compactConvergence
    continuous_densityTranspose_sectionPseudodifferentialCLM u fun _ φ ↦
      ContinuousLinearMap.extendBundleDistributionCLM_apply u φ

end Real

end TauCeti.sectionClassicalPseudodifferentialOperators
