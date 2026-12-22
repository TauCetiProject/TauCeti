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
  obtain ⟨j, hjx, hjy⟩ := hF.exists_active_ne_zero_of_notMem g hpres hx hy hyF
  obtain ⟨hG, _, hspan, hnonzero⟩ := hfacets j
  refine ⟨_, hG, ?_, fun z hz => ⟨hF.subset hz, (hzero j).mp hjx z hz⟩, fun hz => hjy hz.2⟩
  rw [hspan, inf_comm]
  exact Module.Dual.finrank_ker_inf_add_one hnonzero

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
