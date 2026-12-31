/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.FixedLocus
import TauCeti.Topology.Algebra.IsUniformGroup.Subgroup
import TauCeti.Topology.Algebra.Module.RealAdditive

/-!
# Fréchet spaces of bundle tests and the closed graph theorem

Over a compact manifold `M` every smooth section of a vector bundle `V` is compactly supported, and
the test topology of the bundle tests `TauCeti.BundleTest I F V` is the `C^∞` topology of the smooth
sections (`TauCeti.BundleTest.ofCompactSpaceCLE`). So the bundle tests are first countable and,
when the model fibre `F` is a Banach space, complete, hence, being locally convex and Hausdorff, a
Fréchet space. This makes the closed graph theorem available for maps into the bundle tests.

Over a Hausdorff Lindelöf manifold which is not compact the bundle tests are not first countable,
but, when `F` is a Banach space, the smooth sections supported in a fixed compact set still form a
Fréchet space. So the closed graph theorem holds for the maps from an F-space to the bundle tests
all of whose values are supported in one compact set: such a map is continuous as soon as its
composite with one injective continuous additive map is. Since a linear map out of the bundle tests
is continuous as soon as it is so on the tests supported in each compact set, the same holds for
linear maps from the bundle tests of another bundle.

## Main results

* `TauCeti.BundleTest.instFirstCountableTopologyOfCompactSpace`: the bundle tests over a compact
  manifold are first countable.
* `TauCeti.BundleTest.completeSpace_rightUniformSpace`: they are complete when the model fibre is
  a Banach space, for the uniform structure of their additive topological group.
* `TauCeti.BundleTest.continuous_of_injective_comp_of_forall_tsupport_subset`: the closed graph
  theorem for additive maps from an F-space to the bundle tests with Banach model fibre and values
  supported in a fixed compact set, over a Hausdorff Lindelöf manifold which need not be compact.
* `TauCeti.BundleTest.continuous_linearMap_of_injective_comp_of_forall_tsupport_subset`: the closed
  graph theorem for linear maps between bundle tests with values supported in a fixed compact set.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 10 (the Fréchet spaces of smooth functions).
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.15 (the closed graph
  theorem).
-/

public section

open Bundle ContMDiffSection TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

variable (I F V) in
/-- For the uniform structure of the frame seminorms, the smooth sections supported in a compact set
`K` form an F-space, over a Hausdorff Lindelöf manifold and with Banach model fibre: the
hypotheses of the closed graph theorem `AddMonoidHom.continuous_of_injective_comp`. -/
private theorem supportedIn_fSpace [T2Space M] [LindelofSpace M] [CompleteSpace F]
    (K : Compacts M) :
    letI := frameUniformSpace (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    IsUniformAddGroup (supportedIn I F ∞ V K) ∧ CompleteSpace (supportedIn I F ∞ V K) ∧
      (𝓝 (0 : supportedIn I F ∞ V K)).IsCountablyGenerated ∧ T0Space (supportedIn I F ∞ V K) ∧
      ContinuousSMul ℝ (supportedIn I F ∞ V K) := by
  let U (x : M) : Opens M := ⟨_, (trivializationAt F V x).open_baseSet⟩
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, mem_baseSet_trivializationAt F V x⟩
  let _ := frameUniformSpace (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    fun _ ↦ subset_rfl
  have := isUniformAddGroup_frameUniformSpace (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt F V x) U fun _ ↦ subset_rfl
  have := metrizableSpace_frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    (fun _ ↦ subset_rfl) hcover
  have := continuousSMul_frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    fun _ ↦ subset_rfl
  have := completeSpace_frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    (fun _ ↦ subset_rfl) hcover
  refine ⟨inferInstance, (isClosed_supportedIn (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt F V x) U (fun _ ↦ subset_rfl) hcover
    K.isCompact.isClosed).completeSpace_coe, ?_, inferInstance, inferInstance⟩
  rw [nhds_induced]
  infer_instance

/-- **The closed graph theorem for families of bundle tests with a common compact support.** Let
`e` be an additive map from a real F-space `A`, for instance a Fréchet space, to the bundle tests
with Banach model fibre over a Hausdorff Lindelöf manifold, such that every `e a` is supported in
the compact set `K`. Let `g` be an injective continuous additive map from the bundle tests to a
Hausdorff real topological vector space, for instance the family of all point values. If `g ∘ e`
is continuous, then `e` is continuous for the test topology. -/
theorem continuous_of_injective_comp_of_forall_tsupport_subset [T2Space M] [LindelofSpace M]
    [CompleteSpace F] {A G : Type*} [AddCommGroup A] [Module ℝ A] [UniformSpace A]
    [IsUniformAddGroup A] [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A]
    [ContinuousSMul ℝ A] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousSMul ℝ G]
    [T2Space G] (e : A →+ BundleTest I F V) {K : Set M} (hK : IsCompact K)
    (he : ∀ a, closure {x | e a x ≠ 0} ⊆ K) (g : BundleTest I F V →+ G) (hg : Continuous g)
    (hg_inj : Function.Injective g) (h : Continuous fun a ↦ g (e a)) : Continuous e := by
  let _ := frameUniformSpace (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
  -- The sections supported in `K` form a Fréchet space, through which `e` factors.
  let S := supportedIn I F ∞ V K
  obtain ⟨_, _, _, _, _⟩ := supportedIn_fSpace I F V ⟨K, hK⟩
  let ι : S →+ BundleTest I F V := ((ofCompactlySupported I F V).toLinearMap ∘ₗ
    ofSupportedIn (⟨K, hK⟩ : Compacts M)).toAddMonoidHom
  have hι : Continuous ι := continuous_ofSupportedIn ⟨K, hK⟩
  have hι_apply (s : S) (x : M) : ι s x = s.val x := by
    simp only [ι, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply, coe_ofCompactlySupported]
    rw [ofSupportedIn_apply]
  let e' : A →+ S := AddMonoidHom.mk' (fun a ↦ ⟨((ofCompactlySupported I F V).symm (e a)).val,
    mem_supportedIn.2 (by rw [tsupport_def]; exact he a)⟩) fun a b ↦ Subtype.ext <| by
      simp only [map_add, Submodule.coe_add]
  have he'_apply (a : A) (x : M) : (e' a).val x = e a x := by
    conv_rhs => rw [← (ofCompactlySupported I F V).apply_symm_apply (e a)]
    simp only [e', AddMonoidHom.mk'_apply, coe_ofCompactlySupported]
  have hιe (a : A) : ι (e' a) = e a := BundleTest.ext fun x ↦ (hι_apply _ x).trans (he'_apply a x)
  have hι_inj : Function.Injective ι := fun s t hst ↦ Subtype.ext <| ContMDiffSection.ext fun x ↦ by
    rw [← hι_apply, hst, hι_apply]
  have he' : Continuous e' := e'.continuous_of_injective_comp (g.comp ι) (hg.comp hι)
    (hg_inj.comp hι_inj) (h.congr fun a ↦ congrArg g (hιe a).symm)
  exact (hι.comp he').congr hιe

/-- **The closed graph theorem for linear maps between bundle tests.** Let `e` be a linear map from
the bundle tests of `V'`, with Banach model fibre, over a Hausdorff Lindelöf manifold `N` to those
of `V`, with Banach model fibre, over a Hausdorff Lindelöf manifold `M`, such that every `e s` is
supported in the compact set `K`. Let `g` be an injective continuous additive map from the bundle
tests of `V` to a Hausdorff real topological vector space. If `g ∘ e` is continuous, then `e` is
continuous for the test topologies. -/
theorem continuous_linearMap_of_injective_comp_of_forall_tsupport_subset [T2Space M]
    [LindelofSpace M] [CompleteSpace F]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [LocallyCompactSpace E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [T2Space N] [LindelofSpace N]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    {V' : N → Type*} [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)]
    [∀ y, TopologicalSpace (V' y)] [TopologicalSpace (TotalSpace F' V')]
    [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' J]
    {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousSMul ℝ G]
    [T2Space G] (e : BundleTest J F' V' →ₗ[ℝ] BundleTest I F V) {K : Set M} (hK : IsCompact K)
    (he : ∀ s, closure {x | e s x ≠ 0} ⊆ K) (g : BundleTest I F V →+ G) (hg : Continuous g)
    (hg_inj : Function.Injective g) (h : Continuous fun s ↦ g (e s)) : Continuous e := by
  let _ := frameUniformSpace (I := J) (n := ∞) (fun y : N ↦ trivializationAt F' V' y)
    (fun y ↦ ⟨_, (trivializationAt F' V' y).open_baseSet⟩) fun _ ↦ subset_rfl
  -- It suffices to treat the tests supported in a fixed compact set `L`, a Fréchet space.
  refine (continuous_iff_continuous_comp e).2 fun L ↦ ?_
  obtain ⟨_, _, _, _, _⟩ := supportedIn_fSpace J F' V' L
  exact continuous_of_injective_comp_of_forall_tsupport_subset
    (e ∘ₗ (ofCompactlySupported J F' V').toLinearMap ∘ₗ ofSupportedIn L).toAddMonoidHom hK
    (fun _ ↦ he _) g hg hg_inj (h.comp (continuous_ofSupportedIn L))

section CompactSpace

variable [CompactSpace M]

/-- **Bundle tests over a compact manifold are first countable.** -/
instance instFirstCountableTopologyOfCompactSpace : FirstCountableTopology (BundleTest I F V) := by
  let U (x : M) : Opens M := ⟨_, (trivializationAt F V x).open_baseSet⟩
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, mem_baseSet_trivializationAt F V x⟩
  let _ := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    fun _ ↦ subset_rfl
  have := metrizableSpace_frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    (fun _ ↦ subset_rfl) hcover
  exact (ofCompactSpaceCLE (I := I) (fun x : M ↦ trivializationAt F V x) U (fun _ ↦ subset_rfl)
    hcover).symm.toHomeomorph.isInducing.firstCountableTopology

variable (I F V) in
/-- **Bundle tests over a compact manifold are complete**, when the model fibre is a Banach space.
With the first countability of `TauCeti.BundleTest.instFirstCountableTopologyOfCompactSpace` they
form a Fréchet space. The uniform structure is that of the additive topological group, supplied
explicitly because the bundle tests carry only their topology. -/
theorem completeSpace_rightUniformSpace [CompleteSpace F] :
    let _ := IsTopologicalAddGroup.rightUniformSpace (BundleTest I F V)
    CompleteSpace (BundleTest I F V) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace (BundleTest I F V)
  have : IsUniformAddGroup (BundleTest I F V) := isUniformAddGroup_of_addCommGroup
  let U (x : M) : Opens M := ⟨_, (trivializationAt F V x).open_baseSet⟩
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, mem_baseSet_trivializationAt F V x⟩
  let _ := frameUniformSpace (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    fun _ ↦ subset_rfl
  have := isUniformAddGroup_frameUniformSpace (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt F V x) U fun _ ↦ subset_rfl
  have := completeSpace_frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    (fun _ ↦ subset_rfl) hcover
  -- A linear homeomorphism is a uniform equivalence.
  let e := ofCompactSpaceCLE (I := I) (fun x : M ↦ trivializationAt F V x) U (fun _ ↦ subset_rfl)
    hcover
  have he : IsUniformInducing e.symm :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := e.symm) e.symm.toHomeomorph.isInducing
  exact (completeSpace_congr (e := e.symm.toEquiv) he.isUniformEmbedding).2 inferInstance

end CompactSpace

end TauCeti.BundleTest
