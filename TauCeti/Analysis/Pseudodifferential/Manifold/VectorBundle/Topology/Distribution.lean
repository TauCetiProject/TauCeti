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
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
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
following form, for operators `T a` depending additively and continuously on `a` in a real F-space
`A`: `(T a) Φ` depends continuously on `a` if all the tests `(T a) Φ` are supported in one compact
set, and `(T a)ᵗ φ` depends continuously on `a` if every `T a` vanishes on the sections vanishing on
one compact set `K`. For compact `M` this applies to `T = id` and `K = M`.

## The argument

The pointwise statements are instances of the closed graph theorem, for the F-space `A` and the
Fréchet space of bundle tests supported in `K`
(`TauCeti.BundleTest.continuous_of_injective_comp_of_forall_tsupport_subset`). For a compactly
supported section `u`, the values `(P u)(x)` depend continuously on `P`
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_coe_apply_of_isCompact_tsupport`).
Point values separate bundle tests and are continuous on them, so `(T a) Φ` depends continuously on
`a` in the test topology, when the `(T a) Φ` have a common compact support. Only the values of
`(T a) t` near the support of a dual-density test `φ` of `F` enter `∫ φ ((T a) t)`, so `(T a) t` may
be replaced by `f (T a) t`, supported in the support of a cutoff `f = 1` near that of `φ`. Hence
`∫ ((T a)ᵗ φ) (t) = ∫ φ ((T a) t)` depends continuously on `a`, for every test `t` of `E`.
These integrals are continuous in `(T a)ᵗ φ` and determine it, so `(T a)ᵗ φ` depends continuously on
`a`. Over a compact manifold the operators form a barrelled space, and the Banach–Steinhaus theorem
makes the dependence of `P Φ` and `Pᵗ φ` on `P` uniform for `Φ` and `φ` in bounded sets.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`. The first item
holds over σ-compact manifolds, the others over compact ones.

* `continuous_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset` and
  `continuous_densityTranspose_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset`: the
  action on a bundle test and the density transpose of a dual-density test, for families of
  operators whose outputs on the test have a common compact support, respectively which vanish on
  the sections vanishing on a fixed compact set.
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
instance a Fréchet space. Let `Φ` be a bundle test of `E` such that all the tests `(T a) Φ` are
supported in one compact set. Then the test `(T a) Φ` of `F` depends continuously on `a`, in the
test topology. -/
theorem continuous_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset
    (hT : Continuous T) {K : Set M} (hK : IsCompact K) (Φ : BundleTest 𝓘(ℝ, CoordinateSpace n) V E)
    (hTK : ∀ a, closure {x | sectionPseudodifferentialCLM (T a).val (T a).property Φ x ≠ 0} ⊆ K) :
    Continuous fun a ↦ sectionPseudodifferentialCLM (T a).val (T a).property Φ := by
  have (x : M) := VectorBundle.continuousSMul ℝ W F x
  have (x : M) := FiberBundle.t2Space W F x
  let e : A →+ BundleTest 𝓘(ℝ, CoordinateSpace n) W F :=
    AddMonoidHom.mk' (fun a ↦ sectionPseudodifferentialCLM (T a).val (T a).property Φ)
      fun a b ↦ BundleTest.ext fun x ↦ by simp
  -- The point values `s ↦ s x` are continuous on the tests and separate them.
  let g : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →+ ∀ x, F x :=
    AddMonoidHom.mk' (fun s x ↦ s x) fun _ _ ↦ rfl
  refine continuous_of_injective_comp_of_forall_tsupport_subset e hK hTK g
    (continuous_pi continuous_eval_const) (fun s t h ↦ BundleTest.ext (congrFun h))
    (continuous_pi fun x ↦ ?_)
  exact ((continuous_coe_apply_of_isCompact_tsupport (ContMDiffSection.mem_compactlySupported.1
    ((ofCompactlySupported _ V E).symm Φ).property) x).comp hT).congr fun a ↦
      (sectionPseudodifferentialCLM_apply (T a).property Φ x).symm

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]

/-- **The density transposes of a family of operators are continuous on tests.** Over a σ-compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, let `T a` be classical pseudodifferential operators
`Γ(E) → Γ(F)` of order `m`, depending additively and continuously on `a` in a real F-space `A`, and
vanishing on the sections vanishing on one compact set `K`. Then for every dual-density test `φ` of
`F` the dual-density test `(T a)ᵗ φ` of `E` depends continuously on `a`, in the test topology. -/
theorem continuous_densityTranspose_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset
    (hT : Continuous T) {K : Set M} (hK : IsCompact K)
    (hTK : ∀ a u, (∀ x ∈ K, u x = 0) → (T a).val u = 0)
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
    (fun a ↦ tsupport_densityTranspose_sectionPseudodifferentialCLM_subset _ hK.isClosed
      (fun u hu ↦ hTK a u fun x hx ↦ hu.self_of_nhdsSet x hx) φ) g
    (continuous_pi fun t ↦ ContinuousLinearMap.continuous _)
    (fun ψ ψ' h ↦ ofSectionApplyCLM_injective <| ContinuousLinearMap.ext fun t ↦ by
      rw [ofSectionApplyCLM_apply, ofSectionApplyCLM_apply]
      exact congrFun h t) (continuous_pi fun t ↦ ?_)
  -- Only the values of `(T a) t` near the support of `φ` matter, so cut them off by `f = 1` there:
  -- the tests `f (T a) t` are supported in the support of `f`, a fixed compact set.
  obtain ⟨f, hfc, hf⟩ :=
    (BundleTest.isCompact_tsupport φ).exists_contMDiffMap_one_nhds_hasCompactSupport
      𝓘(ℝ, CoordinateSpace n)
  let T' : A →+ sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m :=
    AddMonoidHom.mk' (fun a ↦ ⟨_, smul_mem_sectionClassicalPseudodifferentialOperators
      (T a).property (ContMDiffMap.ofReal f)⟩) fun a b ↦ Subtype.ext (by simp [smul_add])
  have hT'_apply (a) (x : M) : sectionPseudodifferentialCLM (T' a).val (T' a).property t x =
      f x • sectionPseudodifferentialCLM (T a).val (T a).property t x := by
    simp [sectionPseudodifferentialCLM_apply, T']
  have hT' : Continuous T' := (continuous_smul_left _).comp hT
  refine ((ofSectionApplyCLM φ).continuous.comp
    (continuous_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset hT' hfc t
      fun a ↦ closure_mono fun x hx hfx ↦ hx (by rw [hT'_apply, hfx, zero_smul]))).congr
        fun a ↦ ?_
  have := DFunLike.congr_fun ((isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM
    (T a).property).extendBundleDistributionCLM_ofSection t) φ
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply] at this
  simp only [Function.comp_apply, ofSectionApplyCLM_apply, e, g, AddMonoidHom.mk'_apply]
  rw [this, BundleDistribution.ofSection_apply ((sectionPseudodifferentialCLM _ (T' a).property
      t).contMDiff.continuous.locallyIntegrableSection _), BundleDistribution.ofSection_apply
    ((sectionPseudodifferentialCLM _ (T a).property t).contMDiff.continuous.locallyIntegrableSection
      _)]
  congr 1
  funext x
  by_cases hx : φ x = 0
  · simp [hx]
  rw [hT'_apply, hf.self_of_nhdsSet x (subset_closure hx), one_smul]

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
    (T := AddMonoidHom.id _) continuous_id isCompact_univ Φ fun _ ↦ Set.subset_univ _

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
    (T := AddMonoidHom.id _) continuous_id isCompact_univ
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
