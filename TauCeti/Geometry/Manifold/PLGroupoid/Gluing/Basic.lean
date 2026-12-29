/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.PLGroupoid.OpenSubsetMap

/-!
# PL atlases assembled from open embeddings

A space covered by open embeddings of PL manifolds, whose overlaps are read by maps that are PL
near each point, has a PL atlas `TauCeti.chartedSpaceOfIsOpenEmbedding`
(`TauCeti.hasGroupoid_PLGroupoid_chartedSpaceOfIsOpenEmbedding`).
-/

open Function Set Filter Topology StructureGroupoid
open scoped Manifold

namespace TauCeti

section OpenEmbedding

universe u

variable {E M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] {U : J → Type u} [∀ j, TopologicalSpace (U j)]
  [∀ j, ChartedSpace E (U j)]
  {f : (j : J) → U j → M} (hf : ∀ j, IsOpenEmbedding (f j))
  (hcover : ∀ z, ∃ j x, f j x = z)
  (hglue : ∀ j k (x : U j) (y : U k), f j x = f k y →
    ∃ g : U j → U k, IsPLMapAt 𝓘(ℝ, E) 𝓘(ℝ, E) g x ∧ f k ∘ g =ᶠ[𝓝 x] f j)

include hglue in
private theorem isPLMapAt_symm_comp_openEmbedding {j k : J} [Nonempty (U k)]
    {x : U j} (hx : f j x ∈ range (f k)) :
    IsPLMapAt 𝓘(ℝ, E) 𝓘(ℝ, E) (((hf k).toOpenPartialHomeomorph _).symm ∘ f j) x := by
  obtain ⟨g, hg, heq⟩ :=
    hglue j k x _ ((hf k).toOpenPartialHomeomorph_right_inv _ hx).symm
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [heq] with z hz
  simp only [Function.comp_apply] at hz ⊢
  rw [← hz, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

variable [∀ j, HasGroupoid (U j) (PLGroupoid 𝓘(ℝ, E))]

include hglue in
private theorem isPLOn_openEmbedding_chartTransition {j k : J}
    (x : U j) (y : U k) :
    have : Nonempty (U j) := ⟨x⟩
    have : Nonempty (U k) := ⟨y⟩
    let c := (((hf j).toOpenPartialHomeomorph _).symm.trans (chartAt E x))
    let d := (((hf k).toOpenPartialHomeomorph _).symm.trans (chartAt E y))
    IsPLOn (c.symm.trans d) (c.symm.trans d).source := by
  let : Nonempty (U j) := ⟨x⟩
  let : Nonempty (U k) := ⟨y⟩
  dsimp only
  refine isPLOn_iff_forall_isPLWithinAt.2 fun z hz => ?_
  have hz' := hz
  simp only [mfld_simps, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz'
  obtain ⟨hcx, hjk, hdy⟩ := hz'
  set a := (chartAt E x).symm z
  have ha : a ∈ (chartAt E x).source := (chartAt E x).map_target hcx
  have h := (isPLMapAt_iff_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (PLGroupoid 𝓘(ℝ, E)) x) ha
    (chart_mem_maximalAtlas (PLGroupoid 𝓘(ℝ, E)) y) hdy).1
    (isPLMapAt_symm_comp_openEmbedding hf hglue hjk) |>.2
  rw [(chartAt E x).right_inv hcx] at h
  rw [modelWithCornersSelf_coe, range_id] at h
  simpa only [mfld_simps, Function.comp_assoc] using h.mono (subset_univ _)

include hglue in
/-- Open embeddings with locally PL overlap maps give a PL atlas on their common target. -/
public theorem hasGroupoid_PLGroupoid_chartedSpaceOfIsOpenEmbedding :
    let := chartedSpaceOfIsOpenEmbedding (H := E) hf hcover
    HasGroupoid M (PLGroupoid 𝓘(ℝ, E)) := by
  let := chartedSpaceOfIsOpenEmbedding (H := E) hf hcover
  refine hasGroupoid_PLGroupoid_of_isPLOn _ fun ha hb => ?_
  obtain ⟨x, rfl⟩ :=
    exists_eq_chartAt_of_mem_atlas_chartedSpaceOfIsOpenEmbedding (H := E) hf hcover ha
  obtain ⟨y, rfl⟩ :=
    exists_eq_chartAt_of_mem_atlas_chartedSpaceOfIsOpenEmbedding (H := E) hf hcover hb
  obtain ⟨j, p, -, hp⟩ := exists_chartAt_chartedSpaceOfIsOpenEmbedding_eq (H := E) hf hcover x
  obtain ⟨k, q, -, hq⟩ := exists_chartAt_chartedSpaceOfIsOpenEmbedding_eq (H := E) hf hcover y
  change IsPLOn (_ ∘ ((chartAt E x).symm ≫ₕ chartAt E y) ∘ _)
    (_ ⁻¹' ((chartAt E x).symm ≫ₕ chartAt E y).source ∩ _)
  rw [hp, hq]
  simpa only [mfld_simps] using isPLOn_openEmbedding_chartTransition hf hglue p q

end OpenEmbedding

end TauCeti
