/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
public import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction
public import TauCeti.Analysis.LocallyConvex.FinalTopology
import TauCeti.Analysis.Distribution.TestFunction.WeakWhitney
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization

/-!
# The fixed-compact inductive topology on bundle tests

Compactly supported native bundle sections carry the final locally convex topology of their
fixed-compact support stages. Each stage has the subspace topology of the compact derivative
section topology. Linear maps from this space into locally convex real topological vector
spaces are continuous exactly when they are continuous on every stage. This is the fixed-support
presentation of the topology used for bundle-valued tests.

A native test function on the target of a smooth chart, read in a smooth bundle frame, extends by
zero to a compactly supported section (`Bundle.Trivialization.chartTestSection`). These chart
extensions are continuous from the native LF topology of `TestFunction`
(`Bundle.Trivialization.continuous_chartTestSection`), so precomposing a continuous linear
functional on bundle tests with a chart extension gives a continuous linear functional on the
native test functions of the chart target. When the model space is locally compact and a single
chart with `C^n` inverse covers the entire manifold inside a bundle frame, chart extension is a
continuous linear equivalence with Mathlib's `TestFunction`
(`Bundle.Trivialization.chartTestSectionEquiv`). In any smooth frame the coefficients of an
extended test are the test function composed with the chart and multiplied by the smooth
transition matrix, and both operations are continuous in the weak Whitney topology on coefficient
functions (`Bundle.Trivialization.continuous_frameCoordinates_chartTestSection_ofSupportedIn`).

Each fixed-support stage is closed in the compact derivative topology of a covering frame system
(`ContMDiffSection.isClosed_supportedIn`), being cut out by the vanishing of the continuous point
evaluations off the support set. The test topology is Hausdorff for a covering frame system, is
independent of that frame cover, and on a compact base agrees with the compact derivative
topology on all sections. In particular, taking the final topology does not discard the section
values. Convergence in a single fixed-support stage implies convergence in the test topology.

We reuse `TauCeti.finalLocallyConvexTopology`, rather than the final topology of topological
spaces, so the test topology is a locally convex vector topology. No completeness or strict
inductive-limit assertion is made.
-/

public noncomputable section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace ContMDiffSection

section ClosedStage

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

end ClosedStage

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞ω}

variable [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- The final locally convex topology of the fixed-compact support stages, each with its
compact derivative subspace topology. It is not defined as a subspace topology on tests. -/
@[instance_reducible]
def compactlySupportedTopology : TopologicalSpace (compactlySupported I F n V) :=
  letI := frameTopology (I := I) (n := n) e U hU
  TauCeti.finalLocallyConvexTopology (ofSupportedIn (I := I) (F := F) (V := V) (n := n))

/-- The test topology is the final locally convex topology of the fixed-compact stages. -/
theorem compactlySupportedTopology_def :
    compactlySupportedTopology (I := I) (n := n) e U hU =
      letI := frameTopology (I := I) (n := n) e U hU
      TauCeti.finalLocallyConvexTopology (ofSupportedIn (I := I) (F := F) (V := V) (n := n)) :=
  (rfl)

/-- The test topology is a group topology. -/
theorem isTopologicalAddGroup_compactlySupportedTopology :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    IsTopologicalAddGroup (compactlySupported I F n V) := by
  rw [compactlySupportedTopology_def]
  infer_instance

/-- Real scalar multiplication is continuous for the test topology. -/
theorem continuousSMul_compactlySupportedTopology :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    ContinuousSMul ℝ (compactlySupported I F n V) := by
  rw [compactlySupportedTopology_def]
  infer_instance

/-- The test topology is locally convex. -/
theorem locallyConvexSpace_compactlySupportedTopology :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    LocallyConvexSpace ℝ (compactlySupported I F n V) := by
  rw [compactlySupportedTopology_def]
  infer_instance

/-- Every fixed-compact support inclusion is continuous. -/
theorem continuous_ofSupportedIn (K : Compacts M) :
    letI := frameTopology (I := I) (n := n) e U hU
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    Continuous (ofSupportedIn (I := I) (F := F) (V := V) (n := n) K) := by
  let := frameTopology (I := I) (n := n) e U hU
  exact TauCeti.FinalLocallyConvexTopology.continuous
    (ofSupportedIn (I := I) (F := F) (V := V) (n := n)) K

variable {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]

/-- The linear universal property of compactly supported section tests for maps into locally
convex real topological vector spaces. Continuity is checked on fixed-compact stages, not just
on individual section values. -/
theorem continuous_compactlySupportedTopology_iff
    (g : compactlySupported I F n V →ₗ[ℝ] G) :
    letI := frameTopology (I := I) (n := n) e U hU
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    Continuous g ↔ ∀ K : Compacts M, Continuous (g ∘ ofSupportedIn K) := by
  let := frameTopology (I := I) (n := n) e U hU
  exact TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp _ g

/-- Forgetting compact support is continuous into the compact derivative section topology. -/
theorem continuous_val_compactlySupportedTopology :
    letI := frameTopology (I := I) (n := n) e U hU
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    Continuous (Subtype.val : compactlySupported I F n V → Cₛ^n⟮I; F, V⟯) := by
  let := frameTopology (I := I) (n := n) e U hU
  let := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  let := continuousSMul_frameTopology (I := I) (n := n) e U hU
  let := locallyConvexSpace_frameTopology (I := I) (n := n) e U hU
  exact (continuous_compactlySupportedTopology_iff e U hU
    (compactlySupported I F n V).subtype).2 fun K => by
      simpa only [Submodule.coe_subtype, val_comp_ofSupportedIn]
        using (continuous_subtypeVal :
          Continuous (Subtype.val : supportedIn I F n V K → Cₛ^n⟮I; F, V⟯))

/-- Each fixed-compact stage retains exactly its compact derivative topology inside the
test space; the final locally convex construction does not collapse a stage. Its
`Topology.IsEmbedding.tendsto_nhds_iff` characterizes convergence within a fixed stage. -/
theorem isEmbedding_ofSupportedIn (K : Compacts M) :
    letI := frameTopology (I := I) (n := n) e U hU
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    Topology.IsEmbedding (ofSupportedIn (I := I) (F := F) (V := V) (n := n) K) := by
  let := frameTopology (I := I) (n := n) e U hU
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  exact Topology.IsEmbedding.of_comp (continuous_ofSupportedIn e U hU K)
    (continuous_val_compactlySupportedTopology e U hU) (by
      simpa only [val_comp_ofSupportedIn]
        using (Topology.IsEmbedding.subtypeVal :
          Topology.IsEmbedding (Subtype.val : supportedIn I F n V K → Cₛ^n⟮I; F, V⟯)))

/-- On a compact base the test topology is the compact derivative topology, transported
through the inclusion of compactly supported sections into all sections. -/
theorem compactlySupportedTopology_eq_induced [CompactSpace M] :
    compactlySupportedTopology (I := I) (n := n) e U hU =
      TopologicalSpace.induced (Subtype.val : compactlySupported I F n V → Cₛ^n⟮I; F, V⟯)
        (frameTopology (I := I) (n := n) e U hU) := by
  let := frameTopology (I := I) (n := n) e U hU
  let := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  let := continuousSMul_frameTopology (I := I) (n := n) e U hU
  let := locallyConvexSpace_frameTopology (I := I) (n := n) e U hU
  let K : Compacts M := ⟨univ, isCompact_univ⟩
  let r : compactlySupported I F n V →ₗ[ℝ] supportedIn I F n V K :=
    (compactlySupported I F n V).subtype.codRestrict _
      (fun s => mem_supportedIn.2 (subset_univ s.val.tsupport))
  let R : compactlySupported I F n V →L[ℝ] supportedIn I F n V K :=
    ⟨r, continuous_subtypeVal.subtype_mk _⟩
  exact TauCeti.FinalLocallyConvexTopology.eq_of_rightInverse
    (ofSupportedIn (I := I) (F := F) (V := V) (n := n))
    (fun K => continuous_induced_rng.2 (by
      simpa only [val_comp_ofSupportedIn]
        using (continuous_subtypeVal :
          Continuous (Subtype.val : supportedIn I F n V K → Cₛ^n⟮I; F, V⟯)))) K R
    (fun s => Subtype.ext (ofSupportedIn_apply K (R s)))

section Cover

variable [LocallyCompactSpace E] (hcover : ∀ x : M, ∃ i, x ∈ U i)

omit [LocallyCompactSpace E] in
include hcover in
/-- The test topology is Hausdorff: the continuous forgetful map separates sections. -/
theorem t2Space_compactlySupportedTopology :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    T2Space (compactlySupported I F n V) := by
  let := frameTopology (I := I) (n := n) e U hU
  let := t2Space_frameTopology (I := I) (n := n) e U hU hcover
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  exact T2Space.of_injective_continuous Subtype.val_injective
    (continuous_val_compactlySupportedTopology e U hU)

include hcover in
/-- Any two covering smooth frame systems give the same test topology, since they give the
same topology on each fixed-support stage. -/
theorem compactlySupportedTopology_eq_of_covers
    {κ : Type*} (e' : κ → Trivialization F (π F V))
    [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)
    (hcover' : ∀ x : M, ∃ j, x ∈ U' j) :
    compactlySupportedTopology (I := I) (n := n) e U hU =
      compactlySupportedTopology (I := I) (n := n) e' U' hU' := by
  unfold compactlySupportedTopology
  rw [frameTopology_eq_of_covers e U hU hcover e' U' hU' hcover']

end Cover

end ContMDiffSection

namespace Bundle.Trivialization

open ContMDiffSection
open scoped Distributions TauCeti.ManifoldWeakWhitney

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) n c c.source) (hct : c.source ⊆ t.baseSet)

/-- For test functions supported in a fixed compact subset of the chart target, the coefficients
of the extended sections in any smooth frame depend continuously on the test function, in the
weak Whitney topology. Near the chart source the coefficients are the test function composed with
the chart, multiplied by the transition matrix; away from the image of the support they vanish. -/
theorem continuous_frameCoordinates_chartTestSection_ofSupportedIn {K : Compacts E}
    (hK : (K : Set E) ⊆ c.target) (t' : Trivialization F (π F V)) [MemTrivializationAtlas t']
    {U : Opens M} (hU : (U : Set M) ⊆ t'.baseSet) :
    Continuous (fun φ : 𝓓^{n}_{K}(E, F) ↦ t'.frameCoordinates hU
      (t.chartTestSection c hc hct (TestFunction.ofSupportedIn hK φ)).val) := by
  have hL : IsClosed (c.symm '' K) :=
    (K.isCompact.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
  let val : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  -- Cover `U` by the chart source, where the coefficients are computed in the chart, and by the
  -- complement of the image of `K`, where they vanish.
  let W : Bool → Opens U := fun b ↦
    bif b then Opens.comap val ⟨c.source, c.open_source⟩ else
      Opens.comap val ⟨(c.symm '' K)ᶜ, hL.isOpen_compl⟩
  have hW : ∀ x : U, ∃ b, x ∈ W b := by
    intro x
    by_cases hx : (x : M) ∈ c.source
    · exact ⟨true, hx⟩
    · exact ⟨false, fun ⟨y, hy, hyx⟩ ↦ hx (hyx ▸ c.map_target (hK hy) : val x ∈ c.source)⟩
  refine ContMDiffMap.continuous_of_forall_continuous_restrict W hW fun b ↦ ?_
  cases b with
  | false =>
    -- Away from the image of `K` every extended test vanishes.
    convert continuous_const (y := (0 : C^n⟮I, W false; 𝓘(ℝ, F), F⟯)) using 1
    funext φ
    ext x
    have hx : ((x : U) : M) ∉
        (t.chartTestSection c hc hct (TestFunction.ofSupportedIn hK φ)).val.tsupport := by
      rw [tsupport_chartTestSection, TestFunction.coe_ofSupportedIn]
      exact fun hmem ↦ x.property (image_mono φ.tsupport_subset hmem)
    rw [ContMDiffMap.restrict_apply, frameCoordinates_apply, eq_zero_of_notMem_tsupport _ hx,
      ← t'.continuousLinearMapAt_apply_of_mem (R := ℝ) (hU (x : U).property), map_zero]
    simp
  | true =>
    -- On the chart source, compose with the chart and apply the transition matrix.
    let j : C^n⟮I, W true; 𝓘(ℝ, E), E⟯ :=
      ⟨fun x ↦ c ((x : U) : M), fun x ↦
        (hc.contMDiffAt (c.open_source.mem_nhds x.property)).comp x
          (contMDiff_subtypeVal.comp contMDiff_subtypeVal).contMDiffAt⟩
    let A : C^n⟮I, W true; 𝓘(ℝ, F →L[ℝ] F), F →L[ℝ] F⟯ :=
      ⟨fun x ↦ (t.coordChangeL ℝ t' ((x : U) : M) : F →L[ℝ] F), fun x ↦
        (contMDiffAt_coordChangeL (e := t) (e' := t') (hct x.property) (hU (x : U).property)).comp x
          (contMDiff_subtypeVal.comp contMDiff_subtypeVal).contMDiffAt⟩
    have hincl : Continuous (ContDiffMapSupportedIn.toContMDiffMap :
        𝓓^{n}_{K}(E, F) → C^n⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) := by
      rw [ContMDiffMap.manifoldWeakWhitneyTopology_self]
      exact ContDiffMapSupportedIn.continuous_toContMDiffMap
    have hcomp : Continuous fun φ : 𝓓^{n}_{K}(E, F) ↦
        (ContDiffMapSupportedIn.toContMDiffMap φ).comp j :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hincl.prodMk continuous_const)
    convert (ContMDiffMap.continuous_clmApplyLinearMap A).comp hcomp using 1
    funext φ
    ext x
    have hx : ((x : U) : M) ∈ c.source := x.property
    rw [ContMDiffMap.restrict_apply, frameCoordinates_apply,
      ← t'.continuousLinearMapAt_apply_of_mem (R := ℝ) (hU (x : U).property),
      t.continuousLinearMapAt_chartTestSection_eq_coordChangeL c hc hct t' _ hx (hU
          (x : U).property)]
    simp only [Function.comp_apply, ContMDiffMap.clmApplyLinearMap_apply,
      ContMDiffMap.comp_apply, TestFunction.coe_ofSupportedIn,
      ContDiffMapSupportedIn.coe_toContMDiffMap]
    -- Both sides are the transition matrix applied to `φ ∘ c`; the right side only unfolds the
    -- local multiplier `A` and chart map `j`.
    rfl

variable {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **Chart extensions of test functions are continuous.** Extending native test functions on a
chart target by zero, through a smooth bundle frame, is continuous from the LF topology of
`TestFunction` to the fixed-compact inductive topology on compactly supported sections. -/
theorem continuous_chartTestSection :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    Continuous (t.chartTestSection c hc hct) := by
  let := frameTopology (I := I) (n := n) e U hU
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  refine (TestFunction.continuous_iff_continuous_comp (𝕜 := ℝ) _).2 fun K hK ↦ ?_
  -- A test supported in `K` extends to a section supported in the compact set `c.symm '' K`.
  let K' : Compacts M := ⟨c.symm '' K, K.isCompact.image_of_continuousOn
    (c.continuousOn_symm.mono hK)⟩
  have hval : Continuous fun φ : 𝓓^{n}_{K}(E, F) ↦
      (t.chartTestSection c hc hct (TestFunction.ofSupportedIn hK φ)).val :=
    (continuous_frameTopology_iff_frameCoordinates e U hU).2 fun i ↦
      continuous_frameCoordinates_chartTestSection_ofSupportedIn t c hc hct hK (e i) (hU i)
  let g : 𝓓^{n}_{K}(E, F) → supportedIn I F n V K' := fun φ ↦
    ⟨_, t.chartTestSection_mem_supportedIn c hc hct (TestFunction.ofSupportedIn hK φ) (by
      rw [TestFunction.coe_ofSupportedIn]
      exact φ.tsupport_subset)⟩
  refine ((continuous_ofSupportedIn e U hU K').comp (hval.subtype_mk _ : Continuous g)).congr
    fun φ ↦ ?_
  exact Subtype.ext (ofSupportedIn_apply K' (g φ))

end Bundle.Trivialization

namespace Bundle.Trivialization

open ContMDiffSection
open scoped Distributions

section GlobalChart

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn 𝓘(ℝ, E) I n c.symm c.target) (hct : c.source ⊆ t.baseSet)
  (hc' : ContMDiffOn I 𝓘(ℝ, E) n c c.source) (hcsource : c.source = univ)
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (hcover : ∀ x : M, ∃ i, x ∈ U i)

private def stageReadback (K : Compacts M) (hK : (K : Set M) ⊆ c.source) :
    supportedIn I F n V K →ₗ[ℝ] 𝓓^{n}(⟨c.target, c.open_target⟩, F) :=
  (TestFunction.ofSupportedInCLM ℝ (c.imageCompact_subset_target hK)).toLinearMap.comp
    (t.chartTestCoeff c hc hct hK (c.coe_imageCompact hK).symm.subset)

omit [LocallyCompactSpace E] [IsManifold I n M] in
private theorem chartTestSection_stageReadback (K : Compacts M) (hK : (K : Set M) ⊆ c.source)
    (sec : supportedIn I F n V K) :
    t.chartTestSection c hc' hct (stageReadback t c hc hct K hK sec) = ofSupportedIn K sec :=
  t.chartTestSection_ofSupportedIn_chartTestCoeff c hc hct hc' hK
    (c.coe_imageCompact hK).symm.subset (c.imageCompact_subset_target hK) sec

private def supportCompacts (s : compactlySupported I F n V) : Compacts M :=
  ⟨s.val.tsupport, mem_compactlySupported.1 s.property⟩

private def chartReadback (s : compactlySupported I F n V) :
    𝓓^{n}(⟨c.target, c.open_target⟩, F) :=
  stageReadback t c hc hct (supportCompacts s)
    (hcsource ▸ subset_univ _) ⟨s.val, mem_supportedIn.2 Subset.rfl⟩

omit [LocallyCompactSpace E] [T2Space M] [IsManifold I n M] in
private theorem chartReadback_apply_of_mem (s : compactlySupported I F n V)
    {y : E} (hy : y ∈ c.target) :
    chartReadback t c hc hct hcsource s y =
      t.continuousLinearMapAt ℝ (c.symm y) (s.val (c.symm y)) := by
  rw [chartReadback, stageReadback, LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe, TestFunction.coe_ofSupportedInCLM, TestFunction.coe_ofSupportedIn,
    chartTestCoeff_apply_of_mem t c hc hct _ _ _ hy]

omit [LocallyCompactSpace E] [IsManifold I n M] in
private theorem chartTestSection_chartReadback (s : compactlySupported I F n V) :
    t.chartTestSection c hc' hct (chartReadback t c hc hct hcsource s) = s :=
  (chartTestSection_stageReadback t c hc hct hc'
    (supportCompacts s) (hcsource ▸ subset_univ _)
    ⟨s.val, mem_supportedIn.2 Subset.rfl⟩).trans (Subtype.ext (ofSupportedIn_apply _ _))

private def chartTestSectionLinearEquiv :
    𝓓^{n}(⟨c.target, c.open_target⟩, F) ≃ₗ[ℝ] compactlySupported I F n V where
  toLinearMap := t.chartTestSection c hc' hct
  invFun := chartReadback t c hc hct hcsource
  left_inv _ := t.chartTestSection_injective c hc' hct
    (chartTestSection_chartReadback t c hc hct hc' hcsource _)
  right_inv := chartTestSection_chartReadback t c hc hct hc' hcsource

omit [LocallyCompactSpace E] [IsManifold I n M] in
private theorem chartTestSectionLinearEquiv_symm_apply (s : compactlySupported I F n V) :
    (chartTestSectionLinearEquiv t c hc hct hc' hcsource).symm s =
      chartReadback t c hc hct hcsource s :=
  rfl

include hcover in
private theorem continuous_chartTestSectionLinearEquiv_symm :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    Continuous (chartTestSectionLinearEquiv t c hc hct hc' hcsource).symm := by
  let := frameTopology (I := I) (n := n) e U hU
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  refine (continuous_compactlySupportedTopology_iff e U hU
    (chartTestSectionLinearEquiv t c hc hct hc' hcsource).symm.toLinearMap).2 fun K ↦ ?_
  have hK : (K : Set M) ⊆ c.source := hcsource ▸ subset_univ _
  refine ((TestFunction.continuous_ofSupportedIn (c.imageCompact_subset_target hK)).comp
    (continuous_chartTestCoeff t c hc hct hK (c.coe_imageCompact hK).symm.subset
      e U hU hcover)).congr fun sec ↦
    t.chartTestSection_injective c hc' hct <|
      (chartTestSection_stageReadback t c hc hct hc' K hK sec).trans
        ((chartTestSectionLinearEquiv t c hc hct hc' hcsource).apply_symm_apply
          (ofSupportedIn K sec)).symm

/-- **Global-chart equivalence with native test functions.** When the model space is locally
compact and a smooth chart with `C^n` inverse covers the entire manifold inside a smooth bundle
frame (for instance, an open subset of a finite-dimensional real normed space with a trivial
bundle), chart extension is a continuous linear equivalence from Mathlib's `TestFunction` to
compactly supported sections with their fixed-compact inductive topology. -/
def chartTestSectionEquiv :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    𝓓^{n}(⟨c.target, c.open_target⟩, F) ≃L[ℝ] compactlySupported I F n V :=
  letI := compactlySupportedTopology (I := I) (n := n) e U hU
  { toLinearEquiv := chartTestSectionLinearEquiv t c hc hct hc' hcsource
    continuous_toFun := continuous_chartTestSection t c hc' hct e U hU
    continuous_invFun :=
      continuous_chartTestSectionLinearEquiv_symm t c hc hct hc' hcsource e U hU hcover }

private theorem chartTestSectionEquiv_symm_eq (s : compactlySupported I F n V) :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    (t.chartTestSectionEquiv c hc hct hc' hcsource e U hU hcover).symm s =
      (chartTestSectionLinearEquiv t c hc hct hc' hcsource).symm s :=
  rfl

/-- The forward map of `chartTestSectionEquiv` is `chartTestSection`. -/
@[simp]
theorem chartTestSectionEquiv_apply (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F)) :
    t.chartTestSectionEquiv c hc hct hc' hcsource e U hU hcover φ =
      t.chartTestSection c hc' hct φ := (rfl)

/-- On the chart target, the inverse of `chartTestSectionEquiv` evaluates the bundle frame on the
section at the inverse-chart point. -/
theorem chartTestSectionEquiv_symm_apply_of_mem (s : compactlySupported I F n V)
    {y : E} (hy : y ∈ c.target) :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    (t.chartTestSectionEquiv c hc hct hc' hcsource e U hU hcover).symm s y =
      t.continuousLinearMapAt ℝ (c.symm y) (s.val (c.symm y)) := by
  simp [chartTestSectionEquiv_symm_eq, chartTestSectionLinearEquiv_symm_apply,
    chartReadback_apply_of_mem t c hc hct hcsource s hy]

/-- Outside the chart target, the inverse of `chartTestSectionEquiv` vanishes. -/
@[simp]
theorem chartTestSectionEquiv_symm_apply_of_notMem (s : compactlySupported I F n V)
    {y : E} (hy : y ∉ c.target) :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    (t.chartTestSectionEquiv c hc hct hc' hcsource e U hU hcover).symm s y = 0 := by
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  exact ((t.chartTestSectionEquiv c hc hct hc' hcsource e U hU hcover).symm s).zero_on_compl hy

end GlobalChart

end Bundle.Trivialization
