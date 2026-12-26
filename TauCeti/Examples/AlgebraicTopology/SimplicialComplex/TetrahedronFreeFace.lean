/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.SimplicialHomology

/-!
# Collapsing the solid tetrahedron through a free triangle

The full simplex on the ordered vertex set `Fin 4` is the solid tetrahedron. Its triangle
`{0, 1, 2}` is a free face: the only faces containing it are itself and the tetrahedron. Deleting
this free pair keeps every vertex, so the result `openBook` is again an abstract simplicial complex
(three triangles around the vertex `3`, with all six edges). By
`PreAbstractSimplicialComplex.CollapsesTo.orderedSimplicialHomologyIso`, the ordered simplicial
homology of `openBook` agrees with that of the tetrahedron in every degree and over every
coefficient ring; the orientations are those of the vertex order of `Fin 4`.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.TetrahedronFreeFace

/-- The solid tetrahedron: the full simplex on `Fin 4`. -/
abbrev tetrahedron : _root_.AbstractSimplicialComplex (Fin 4) := ⊤

/-- The triangle `{0, 1, 2}` is a free face of the tetrahedron. -/
theorem isFreePair :
    IsFreePair tetrahedron.toPreAbstractSimplicialComplex {0, 1, 2} Finset.univ where
  lower_mem := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)
  upper_mem := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    clear hω
    revert ω
    decide

/-- The tetrahedron with the free pair `({0, 1, 2}, Fin 4)` deleted; every vertex is kept. -/
abbrev openBook : _root_.AbstractSimplicialComplex (Fin 4) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
    (deletion tetrahedron.toPreAbstractSimplicialComplex {0, 1, 2}) fun v =>
    mem_deletion.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp), by
      intro h
      have h0 := h (by simp : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))
      have h1 := h (by simp : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))
      simp only [Finset.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)⟩

/-- The tetrahedron collapses to `openBook` through its free triangle. -/
theorem collapsesTo_openBook :
    CollapsesTo tetrahedron.toPreAbstractSimplicialComplex
      openBook.toPreAbstractSimplicialComplex :=
  CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair isFreePair rfl)

/-- The ordered simplicial homology of `openBook` agrees with that of the tetrahedron in every
degree and over every coefficient ring. -/
theorem nonempty_orderedSimplicialHomology_iso (R : Type) [Ring R] (n : ℕ) :
    Nonempty ((TauCeti.orderedSimplicialChainComplex openBook R).homology n ≅
      (TauCeti.orderedSimplicialChainComplex tetrahedron R).homology n) :=
  ⟨collapsesTo_openBook.orderedSimplicialHomologyIso R n⟩

end TauCeti.TetrahedronFreeFace
