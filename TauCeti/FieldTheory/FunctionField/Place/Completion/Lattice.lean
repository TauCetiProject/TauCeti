/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Lattice

/-!
# Rank-one lattices in the completion at a place

Let `P` be a place of `F / k` with completion `F_P`. The lattice `𝔪_P^a` of `F`, namely
`TauCeti.Place.lattice P a`, generates over the completed valuation ring the power of the completed
maximal ideal with the same exponent.

## Main declarations

* `TauCeti.Place.span_completionEmbedding_image_filtration`: `𝔪_P^a` generates the corresponding
  lattice of the completion.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, Chapter II, §1.
-/

public section

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- **The lattice `𝔪_P^a` generates the lattice of the same exponent in the completion** over the
completed valuation ring. -/
theorem span_completionEmbedding_image_filtration (a : ℤ) :
    Submodule.span P.completionPlace.integers (P.completionEmbedding '' P.filtration a) =
      P.completionPlace.lattice a := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact P.completionPlace.mem_lattice_iff.mpr (P.completionEmbedding_mem_filtration_iff.mpr hz)
  · obtain ⟨z, hz, rfl⟩ := P.exists_ne_zero_ord_eq a
    have hspan := P.completionPlace.span_singleton_eq_lattice
      ((map_ne_zero P.completionEmbedding).mpr hz)
    rw [P.ord_completionEmbedding] at hspan
    rw [← hspan]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨z, P.mem_filtration_ord z, rfl⟩)

end TauCeti.Place
