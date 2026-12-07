/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Pointwise limits of continuous functionals on bundle tests

Let `V → M` be a smooth real vector bundle with complete model fibre over a Hausdorff Lindelöf
manifold `M`, for instance a compact or σ-compact one, modelled on a finite-dimensional space. A
linear map `f` on the bundle tests `TauCeti.BundleTest I F V`, the compactly supported smooth
sections of `V`, which is the pointwise limit of a sequence of continuous linear maps `Tₙ` into a
normed space, is itself continuous
(`TauCeti.BundleTest.continuous_of_tendsto`). In particular a pointwise limit of distributional
sections is a distributional section.

This is the **Banach–Steinhaus theorem** for the test topology. That topology is the final locally
convex topology of the fixed-compact support stages, so `f` is continuous as soon as it is on each
stage. The stage of the sections supported in a compact set `K` is closed in the compact derivative
topology of all smooth sections (`ContMDiffSection.isClosed_supportedIn`), because it is cut out by
the vanishing of the continuous point evaluations off `K`. That topology is completely metrizable
over a Lindelöf base (`ContMDiffSection.isCompletelyMetrizableSpace_frameTopology`), so the stage is
completely metrizable, hence a Baire space, hence barrelled; and on a barrelled space a pointwise
limit of continuous linear maps is continuous (`continuousLinearMapOfTendsto`).

## Main results

* `ContMDiffSection.isClosed_supportedIn`: the sections supported in a closed set form a closed
  subspace of the smooth sections, for the compact derivative topology of a covering frame system.
* `TauCeti.BundleTest.continuous_of_tendsto`: the Banach–Steinhaus theorem for bundle tests.

## References

* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III, §3, Théorème XIII (a
  pointwise limit of distributions is a distribution).
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Theorem 33.2 and its corollary (Banach–Steinhaus on barrelled spaces).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **The fixed-support stages are closed.** For the compact derivative topology of a covering
frame system, the `C^n` sections whose closed support lies in a closed set `K` form a closed
subspace: they are the sections vanishing at every point off `K`, and point evaluations are
continuous. -/
theorem isClosed_supportedIn (hcover : ∀ x, ∃ i, x ∈ U i) {K : Set M} (hK : IsClosed K) :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsClosed (supportedIn I F n V K : Set Cₛ^n⟮I; F, V⟯) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  have h : (supportedIn I F n V K : Set Cₛ^n⟮I; F, V⟯) =
      ⋂ x ∈ Kᶜ, {s : Cₛ^n⟮I; F, V⟯ | s x = 0} := by
    ext s
    simp [tsupport_subset_iff hK]
  rw [h]
  refine isClosed_biInter fun x _ ↦ ?_
  -- The fibre `V x` is Hausdorff, being linearly homeomorphic to the model fibre.
  have : T2Space (V x) := ((trivializationAt F V x).continuousLinearEquivAt 𝕜 x
    (FiberBundle.mem_baseSet_trivializationAt' x)).toHomeomorph.isEmbedding.t2Space
  exact isClosed_eq (continuous_eval_const e U hU hcover x) continuous_const

end ContMDiffSection

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [LindelofSpace M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The Banach–Steinhaus theorem for bundle tests.** Over a Lindelöf manifold, a linear map `f`
from the bundle tests of `V` to a normed space which is the pointwise limit of a sequence of
continuous linear maps `Tₙ` is continuous. In particular a pointwise limit of distributional
sections is a distributional section. -/
theorem continuous_of_tendsto (T : ℕ → BundleTest I F V →L[ℝ] G) (f : BundleTest I F V →ₗ[ℝ] G)
    (h : ∀ φ, Tendsto (fun k ↦ T k φ) atTop (𝓝 (f φ))) : Continuous f := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
  have hcover : ∀ x : M, ∃ y, x ∈ (⟨_, (trivializationAt F V y).open_baseSet⟩ : Opens M) :=
    fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
  have := ContMDiffSection.continuousSMul_frameTopology (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
  have := ContMDiffSection.isCompletelyMetrizableSpace_frameTopology (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) (fun _ ↦ subset_rfl) hcover
  refine (continuous_iff_continuous_comp f).2 fun K ↦ ?_
  -- The stage of the sections supported in `K` is completely metrizable, hence barrelled.
  have := (ContMDiffSection.isClosed_supportedIn (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) (fun _ ↦ subset_rfl) hcover
    K.isCompact.isClosed).isCompletelyMetrizableSpace
  let S := ContMDiffSection.supportedIn I F ∞ V (K : Set M)
  let _ : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  have : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  let ι : S →L[ℝ] BundleTest I F V :=
    ⟨(ofCompactlySupported I F V).toLinearMap ∘ₗ ContMDiffSection.ofSupportedIn K,
      continuous_ofSupportedIn K⟩
  exact (continuousLinearMapOfTendsto (fun k ↦ (T k).comp ι)
    (tendsto_pi_nhds.2 fun s ↦ h (ι s))).continuous

end TauCeti.BundleTest
