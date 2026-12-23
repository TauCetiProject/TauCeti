/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Section neighbourhoods and freedom outside compact sets

A neighbourhood of a section in the compact derivative topology contains every section agreeing
with it near some fixed compact set. This follows by applying the weak Whitney convergence
criterion for maps to the frame coordinates, as in the cutoff argument of
`ContMDiffSection.dense_setOf_contMDiff`.

For real bundles over finite-dimensional Hausdorff manifolds and differentiability orders up
to smooth, evaluation on such a neighbourhood surjects onto each fibre outside a compact set.
Consequently a pointwise constraint that excludes some value in every fibre, such as positive
definiteness in positive rank, has empty interior on a noncompact base.
-/

public noncomputable section

open Bundle Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffSection

section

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

/-- Eventual agreement near each compact set implies convergence of sections in the compact
derivative topology of any family of frames. -/
theorem tendsto_frameTopology_of_eventually_eq_nhdsSet {P : Type*} {l : Filter P}
    {s : P → Cₛ^n⟮I; F, V⟯} {s₀ : Cₛ^n⟮I; F, V⟯}
    (h : ∀ K : Set M, IsCompact K → ∀ᶠ p in l, ∀ᶠ x in 𝓝ˢ K, s p x = s₀ x) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Tendsto s l (𝓝 s₀) := by
  intro _
  rw [(isInducing_sectionFrameCoordinates e U hU).tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_of_eventually_eventuallyEq_nhdsSet
    fun K hK ↦ ?_
  filter_upwards [h _ (hK.image continuous_subtypeVal)] with p hp
  filter_upwards [(continuous_subtypeVal.tendsto_nhdsSet (mapsTo_image _ K)).eventually hp]
    with x hx
  simp [hx]

/-- Every neighbourhood of a section contains all sections with the same germ along some
compact subset of the base. The compact set may depend on the neighbourhood. -/
theorem exists_isCompact_forall_mem_of_mem_nhds_frameTopology {s : Cₛ^n⟮I; F, V⟯}
    {A : Set Cₛ^n⟮I; F, V⟯} :
    let _ := frameTopology (I := I) (n := n) e U hU
    A ∈ 𝓝 s → ∃ K : Set M, IsCompact K ∧
      ∀ t : Cₛ^n⟮I; F, V⟯, (∀ᶠ x in 𝓝ˢ K, t x = s x) → t ∈ A := by
  intro _ hA
  by_contra! h
  -- A counterexample for each compact set would give a net outside A converging to s.
  choose t ht hn using fun K : Compacts M ↦ h K K.isCompact
  have hlim := tendsto_frameTopology_of_eventually_eq_nhdsSet e U hU
    (s := t) (s₀ := s) (l := atTop) fun K hK ↦ by
      filter_upwards [eventually_ge_atTop (⟨K, hK⟩ : Compacts M)] with L hL
      exact (ht L).filter_mono (nhdsSet_mono hL)
  obtain ⟨K, hK⟩ := (hlim.eventually_mem hA).exists
  exact hn K hK

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- In a neighbourhood of a section, the value at any single point outside a fixed compact
set can be prescribed arbitrarily. This holds at every differentiability order up to smooth. -/
theorem eventually_surjOn_eval_frameTopology
    {s : Cₛ^n⟮I; F, V⟯} {A : Set Cₛ^n⟮I; F, V⟯} :
    let _ := frameTopology (I := I) (n := n) e U hU
    A ∈ 𝓝 s → ∀ᶠ x in cocompact M, SurjOn (fun t : Cₛ^n⟮I; F, V⟯ ↦ t x) A univ := by
  intro _ hA
  obtain ⟨K, hK, hmem⟩ := exists_isCompact_forall_mem_of_mem_nhds_frameTopology e U hU hA
  filter_upwards [hK.compl_mem_cocompact] with x hx
  intro v _
  obtain ⟨t, ht, -, hsub⟩ := exists_apply_eq_isCompact_tsupport_subset (I := I) (F := F)
    (n := n) x (v - s x) (hK.isClosed.isOpen_compl.mem_nhds hx)
  refine ⟨t + s, hmem _ ?_, by simp [ht]⟩
  filter_upwards [t.isClosed_tsupport.isOpen_compl.mem_nhdsSet.2 (subset_compl_comm.1 hsub)]
    with y hy
  simp [t.eq_zero_of_notMem_tsupport hy]

/-- On a noncompact base a set of sections missing at least one value at each point has
empty interior in the compact derivative topology. -/
theorem interior_frameTopology_eq_empty_of_forall_not_surjOn_eval [NoncompactSpace M]
    {A : Set Cₛ^n⟮I; F, V⟯}
    (h : ∀ x, ¬ SurjOn (fun t : Cₛ^n⟮I; F, V⟯ ↦ t x) A univ) :
    let _ := frameTopology (I := I) (n := n) e U hU
    interior A = ∅ := by
  intro _
  refine eq_empty_iff_forall_notMem.2 fun s hs ↦ ?_
  obtain ⟨x, hx⟩ := (eventually_surjOn_eval_frameTopology e U hU
    (mem_interior_iff_mem_nhds.mp hs)).exists
  exact h x hx

end ContMDiffSection
