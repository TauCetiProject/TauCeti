/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.Analysis.Convex.Exposed
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Exposed facets at a polyhedral ridge

An exposed facet can separate a nonempty exposed face from any point of the
polyhedron outside that face. Applied to a facet of a facet, this supplies
the second incident facet. The arguments use relative dimension and allow unbounded
polyhedra and lineality.

## Attribution

Adapted from the ridge construction in `Mei/Geometry/Convex/Polyhedron/Face/Ridge.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original author: Codex. Original copyright: Mei contributors.
-/

public section

open Set Module

namespace IsExposed

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {P F G Q : Set V}

private theorem exists_active_ne_zero_of_notMem
    {ι : Type*} [Finite ι] (g : ι → V →ᴬ[ℝ] ℝ)
    (hpres : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0})
    (hF : IsExposed ℝ P F) {x y : V} (hx : x ∈ F) (hy : y ∈ P) (hyF : y ∉ F) :
    ∃ j, g j x = 0 ∧ g j y ≠ 0 := by
  by_contra! h
  have hxP := hF.subset hx
  have hxrows := (hpres ▸ hxP).2
  have hv (j : ι) (hj : g j x = 0) : (g j).toAffineMap.linear (x - y) ≤ 0 := by
    rw [← vsub_eq_sub, AffineMap.linear_apply_vsub]
    simp [hj, h j hj]
  -- A short step from x away from y stays in the polyhedron and exceeds the exposing value.
  obtain ⟨ε, hε, hrows⟩ := TauCeti.exists_pos_smul_add_forall_le
    (fun j => (g j).toAffineMap) hxrows hv
  have hdir := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ P hxP) (subset_affineSpan ℝ P hy)
  have hz : ε • (x - y) + x ∈ P := by
    rw [hpres]
    exact ⟨(affineSpan ℝ P).vadd_mem_of_mem_direction
      (Submodule.smul_mem _ ε hdir) (subset_affineSpan ℝ P hxP), hrows⟩
  obtain ⟨l, hl⟩ : ∃ l : V →L[ℝ] ℝ, F = l.toExposed P := hF ⟨x, hx⟩
  have hpos := l.apply_sub_pos_of_notMem_toExposed hy (hl ▸ hyF) (hl ▸ hx)
  have hle := (hl ▸ hx).2 _ hz
  rw [map_add, map_smul, smul_eq_mul] at hle
  linarith [mul_pos hε hpos]

/-- A nonempty exposed face can be separated from a point of the polyhedron outside it
by an exposed facet containing the face. -/
theorem exists_facet_containing_of_notMem [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hF : IsExposed ℝ P F) (hP : TauCeti.IsConvexPolyhedron P) (hne : F.Nonempty)
    {y : V} (hy : y ∈ P) (hyF : y ∉ F) :
    ∃ G, IsExposed ℝ P G ∧
      finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ P) ∧ F ⊆ G ∧ y ∉ G := by
  obtain ⟨ι, _, g, hpres, hfacets⟩ := hP.exists_irredundant_presentation
  obtain ⟨x, hx, hzero⟩ := (hF.convex hP.convex).exists_mem_zero_iff_forall hne
    (fun j => (g j).toAffineMap) (fun j z hz => (hpres ▸ hF.subset hz).2 j)
  obtain ⟨j, hjx, hjy⟩ := exists_active_ne_zero_of_notMem g hpres hF hx hy hyF
  obtain ⟨hG, _, hspan, hnonzero⟩ := hfacets j
  refine ⟨_, hG, ?_, fun z hz => ⟨hF.subset hz, (hzero j).mp hjx z hz⟩, fun hz => hjy hz.2⟩
  rw [hspan, inf_comm]
  exact Module.Dual.finrank_ker_inf_add_one hnonzero

/-- Two distinct exposed faces of equal dimension intersect in a given nonempty facet of
the first whenever the second contains that facet. -/
theorem inter_eq_of_common_facet {𝕜 W : Type*} [Field 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] {P F G Q : Set W}
    [FiniteDimensional 𝕜 (vectorSpan 𝕜 P)]
    (hF : IsExposed 𝕜 P F) (hG : IsExposed 𝕜 P G) (hQ : IsExposed 𝕜 F Q)
    (hne : Q.Nonempty) (hQG : Q ⊆ G) (hFG : F ≠ G)
    (hfd : finrank 𝕜 (vectorSpan 𝕜 F) = finrank 𝕜 (vectorSpan 𝕜 G))
    (hqd : finrank 𝕜 (vectorSpan 𝕜 Q) + 1 = finrank 𝕜 (vectorSpan 𝕜 F)) :
    F ∩ G = Q := by
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 F) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono 𝕜 hF.subset)
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 G) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono 𝕜 hG.subset)
  have hsub := subset_inter hQ.subset hQG
  have hne' := hne.mono hsub
  have hI : IsExposed 𝕜 F (F ∩ G) := inter_comm G F ▸ hG.inter_of_subset hF.subset
  -- If the intersection had full dimension in the first face, the two faces would agree.
  have hlt : finrank 𝕜 (vectorSpan 𝕜 (F ∩ G)) < finrank 𝕜 (vectorSpan 𝕜 F) := by
    refine lt_of_le_of_ne (Submodule.finrank_mono (vectorSpan_mono 𝕜 inter_subset_left))
      fun he => hFG ?_
    have hIF := hI.eq_of_finrank_vectorSpan_eq hne' he
    have hFGsub : F ⊆ G := hIF ▸ inter_subset_right
    exact (hF.mono hG.subset hFGsub).eq_of_finrank_vectorSpan_eq (hne.mono hQ.subset) hfd
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 (F ∩ G)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono 𝕜 (inter_subset_left : F ∩ G ⊆ F))
  have hle := Submodule.finrank_mono (vectorSpan_mono 𝕜 hsub)
  exact ((hQ.mono inter_subset_left hsub).eq_of_finrank_vectorSpan_eq hne (by omega)).symm

/-- A nonempty facet of an exposed facet of a polyhedron is its intersection with a
different exposed facet of the polyhedron. -/
theorem exists_second_facet_at_ridge [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hF : IsExposed ℝ P F) (hQ : IsExposed ℝ F Q) (hP : TauCeti.IsConvexPolyhedron P)
    (hne : Q.Nonempty)
    (hfd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P))
    (hqd : finrank ℝ (vectorSpan ℝ Q) + 1 = finrank ℝ (vectorSpan ℝ F)) :
    ∃ G, IsExposed ℝ P G ∧
      finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ P) ∧ G ≠ F ∧ F ∩ G = Q := by
  have hproper : Q ≠ F := by rintro rfl; omega
  obtain ⟨y, hy, hyQ⟩ := Set.not_subset.mp (fun h => hproper (hQ.subset.antisymm h))
  obtain ⟨G, hG, hgd, hQG, hyG⟩ :=
    (hF.trans_of_isConvexPolyhedron hQ hP).exists_facet_containing_of_notMem hP hne
      (hF.subset hy) hyQ
  have hGF : G ≠ F := fun he => hyG (he ▸ hy)
  exact ⟨G, hG, hgd, hGF, hF.inter_eq_of_common_facet hG hQ hne hQG hGF.symm
    (by omega) hqd⟩

end IsExposed
