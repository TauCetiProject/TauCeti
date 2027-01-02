/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Convex.Exposed.Face
public import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Exposed.Ridge
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Exposed facets at a polyhedral ridge

The polyhedra in this file have finite-dimensional affine hull. In such a polyhedron an exposed
facet can separate a nonempty exposed face from any point of the polyhedron outside that face; in
particular every nonempty proper exposed face lies in a facet (`IsExposed.exists_isFacet_superset`).
Applied to a facet of a facet, this supplies the second incident facet. No third facet contains the
ridge (`IsExposed.encard_setOf_facet_containing_le_two`), so a nonempty exposed face of codimension
two lies in exactly two facets (`IsExposed.ncard_setOf_facet_containing_eq_two`). The arguments use
relative dimension and allow unbounded polyhedra and lineality.

## Attribution

`IsExposed.exists_facet_containing_of_notMem` and `IsExposed.exists_second_facet_at_ridge` are
adapted from the ridge construction in `Mei/Geometry/Convex/Polyhedron/Face/Ridge.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original author: Codex. Original copyright: Mei contributors.
-/

public section

open Set Module

namespace IsExposed

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {P F G Q : Set V}

/-- A nonempty exposed face of a polyhedron with finite-dimensional affine hull can be separated
from a point of the polyhedron outside it by an exposed facet containing the face. -/
theorem exists_facet_containing_of_notMem [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hF : IsExposed ℝ P F) (hP : TauCeti.IsConvexPolyhedron P) (hne : F.Nonempty)
    {y : V} (hy : y ∈ P) (hyF : y ∉ F) :
    ∃ G, IsExposed ℝ P G ∧
      finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ P) ∧ F ⊆ G ∧ y ∉ G := by
  obtain ⟨ι, _, g, hpres, hfacets⟩ := hP.exists_irredundant_presentation
  obtain ⟨x, hx, hzero⟩ := (hF.convex hP.convex).exists_mem_zero_iff_forall hne
    (fun j => (g j).toAffineMap)
  obtain ⟨j, hjx, hjy⟩ := hF.exists_active_ne_zero_of_notMem g hpres hx hy hyF
  obtain ⟨hG, _, hspan, hnonzero⟩ := hfacets j
  refine ⟨_, hG, ?_, fun z hz => ⟨hF.subset hz, (hzero j).mp hjx z hz⟩, fun hz => hjy hz.2⟩
  rw [hspan, inf_comm]
  exact Module.Dual.finrank_ker_inf_add_one hnonzero

/-- A nonempty proper exposed face of a polyhedron with finite-dimensional affine hull lies in a
facet. -/
theorem exists_isFacet_superset [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hF : IsExposed ℝ P F) (hP : TauCeti.IsConvexPolyhedron P) (hne : F.Nonempty) (hFP : F ≠ P) :
    ∃ G, IsFacet P G ∧ F ⊆ G := by
  obtain ⟨y, hy, hyF⟩ := not_subset.mp fun h => hFP (hF.subset.antisymm h)
  obtain ⟨G, hG, hd, hFG, -⟩ := hF.exists_facet_containing_of_notMem hP hne hy hyF
  exact ⟨G, ⟨hG, hne.mono hFG, hd⟩, hFG⟩

/-- In a polyhedron with finite-dimensional affine hull, a nonempty facet of an exposed facet is
the intersection of that facet with a different exposed facet of the polyhedron. -/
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

/-- **A ridge lies in exactly two facets.** A nonempty exposed face of codimension two of a convex
polyhedron with finite-dimensional affine hull is contained in exactly two exposed facets of the
polyhedron. The affine hull is finite-dimensional by `hqd`, which makes its `finrank` positive. -/
theorem ncard_setOf_facet_containing_eq_two (hQ : IsExposed ℝ P Q)
    (hP : TauCeti.IsConvexPolyhedron P) (hne : Q.Nonempty)
    (hqd : finrank ℝ (vectorSpan ℝ Q) + 2 = finrank ℝ (vectorSpan ℝ P)) :
    {G | IsExposed ℝ P G ∧ finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ P) ∧
      Q ⊆ G}.ncard = 2 := by
  have : FiniteDimensional ℝ (vectorSpan ℝ P) := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨y, hy, hyQ⟩ : ∃ y ∈ P, y ∉ Q :=
    Set.not_subset.mp fun h => by rw [hQ.subset.antisymm h] at hqd; omega
  obtain ⟨F, hF, hFd, hQF, -⟩ := hQ.exists_facet_containing_of_notMem hP hne hy hyQ
  obtain ⟨G, hG, hGd, hGF, hFG⟩ :=
    hF.exists_second_facet_at_ridge (hQ.mono hF.subset hQF) hP hne hFd (by omega)
  have hQG : Q ⊆ G := hFG ▸ inter_subset_right
  have hnt : 1 < {G | IsExposed ℝ P G ∧
      finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ P) ∧ Q ⊆ G}.encard :=
    one_lt_encard_iff_nontrivial.mpr ⟨F, ⟨hF, hFd, hQF⟩, G, ⟨hG, hGd, hQG⟩, hGF.symm⟩
  rw [ncard_def, (hQ.encard_setOf_facet_containing_le_two hne hqd).antisymm
    (Order.add_one_le_of_lt hnt)]
  rfl

end IsExposed
