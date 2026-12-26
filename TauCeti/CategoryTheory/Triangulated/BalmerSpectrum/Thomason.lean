/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Spectral
public import TauCeti.Topology.Spectral.InverseTopology

/-!
# Thomason subsets of the Balmer spectrum

Passing to the inverse topology turns complements of quasi-compact opens into basic opens.
For the Balmer spectrum these basic opens are precisely the finite intersections of supports.
In particular a prime is visible exactly when finitely many supports cut out its closure.
This description does not require a braiding to combine the objects into a tensor product.
-/

public section

namespace TauCeti.Spc

open Topology CategoryTheory Limits MonoidalCategory Set TopologicalSpace

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- The compact opens in the inverse topology are finite intersections of supports. -/
theorem isOpen_inverseTopology_and_isCompact_iff_biInter_supp {Y : Set (Spc C)} :
    IsOpen[inverseTopology (Spc C)] Y ∧ @IsCompact _ (inverseTopology (Spc C)) Y ↔
      ∃ s : Set C, s.Finite ∧ Y = ⋂ X ∈ s, supp X := by
  rw [isOpen_inverseTopology_and_isCompact_iff, ← isOpen_compl_iff, and_comm,
    isCompact_open_iff_eq_finite_iUnion_of_isTopologicalBasis _
      isTopologicalBasis_compl_supp isCompact_compl_supp]
  simp only [← compl_iInter, compl_inj_iff]

/-- Finite intersections of supports form a basis for the inverse topology. -/
theorem isTopologicalBasis_biInter_supp :
    @IsTopologicalBasis _ (inverseTopology (Spc C))
      {Y | ∃ s : Set C, s.Finite ∧ Y = ⋂ X ∈ s, supp X} := by
  convert @PrespectralSpace.isTopologicalBasis (Spc C) (inverseTopology (Spc C))
    (prespectralSpace_inverseTopology (Spc C)) using 1
  exact Set.ext fun _ ↦ isOpen_inverseTopology_and_isCompact_iff_biInter_supp.symm

/-- A prime is visible exactly when finitely many supports cut out its closure. -/
theorem isOpen_closure_singleton_inverseTopology_iff_biInter_supp (P : Spc C) :
    IsOpen[inverseTopology (Spc C)] (closure {P}) ↔
      ∃ s : Set C, s.Finite ∧ closure {P} = ⋂ X ∈ s, supp X := by
  constructor
  · intro h
    obtain ⟨Y, hY, hP, hsub⟩ :=
      @IsTopologicalBasis.exists_subset_of_mem_open _ (inverseTopology (Spc C)) _
        isTopologicalBasis_biInter_supp P (closure {P})
        (subset_closure (mem_singleton P)) h
    have hc := (isOpen_inverseTopology_and_isCompact_iff.mp
      (isOpen_inverseTopology_and_isCompact_iff_biInter_supp.mpr hY)).1
    rw [(closure_minimal (singleton_subset_iff.mpr hP) hc).antisymm hsub]
    exact hY
  · exact fun h ↦ (isOpen_inverseTopology_and_isCompact_iff_biInter_supp.mpr h).1

end TauCeti.Spc
