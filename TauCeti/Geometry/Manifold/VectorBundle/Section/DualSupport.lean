/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Neighborhood

/-!
# Continuous linear maps on smooth sections have compact support

Every neighbourhood of zero in `ContMDiffSection.frameTopology` contains all sections vanishing
near some fixed compact set. Apply this to the preimage of the open unit ball under a continuous
linear map to a normed space. Every scalar multiple of such a section also vanishes near that
set, so its image must be zero. This is the support part of the
identification of the continuous dual of smooth sections with compactly supported
distributions.

## References

* L. Schwartz, *Théorie des distributions*, Chapter III, §7, Theorem XXV.
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace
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

/-- **Continuous linear maps on smooth sections have compact support.** A linear map from
sections to a normed space which is continuous for the compact derivative frame topology
vanishes on every section which is zero near one fixed compact subset of the base. Neither a
covering nor countability of the frame system is needed. -/
theorem exists_isCompact_forall_eventually_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (f : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] G)
    (hf : let _ := frameTopology (I := I) (n := n) e U hU; Continuous f) :
    ∃ K : Set M, IsCompact K ∧ ∀ s : Cₛ^n⟮I; F, V⟯, (∀ᶠ y in 𝓝ˢ K, s y = 0) → f s = 0 := by
  let _ := frameTopology (I := I) (n := n) e U hU
  have hA : {s | ‖f s‖ < 1} ∈ 𝓝 (0 : Cₛ^n⟮I; F, V⟯) :=
    (hf.norm.tendsto 0) (gt_mem_nhds (by simp))
  obtain ⟨K, hK, hmem⟩ := exists_isCompact_forall_mem_of_mem_nhds_frameTopology e U hU hA
  refine ⟨K, hK, fun s hs ↦ ?_⟩
  by_contra hne
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (1 / ‖f s‖)
  have hbound := hmem (c • s) (by
    filter_upwards [hs] with y hy
    simp [hy])
  simp only [mem_ofPred_eq, map_smul, norm_smul] at hbound
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hc).not_ge hbound.le

end ContMDiffSection
