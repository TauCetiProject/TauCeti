/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Golay.Roots
public import TauCeti.LinearAlgebra.IntegralLattice.InvariantAlternatingForms
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier

/-!
# Invariant alternating forms of the rootful rank-24 lattices

The norm-`2` vectors of each of the 23 rootful Niemeier lattices span a sublattice of full rank
`24`. Hence none of them has a nonzero alternating form of positive degree invariant under its
isometry group. The same holds for the Construction A lattice of the extended binary Golay code,
whose roots are the vectors `±2 eᵢ`.

## Main results

* `TauCeti.RootfulNiemeierType.span_rat_vectorsOfNorm_two_lattice` and
  `TauCeti.BinaryGolay.span_rat_vectorsOfNorm_two`: the roots span the ambient rational space.
* `TauCeti.RootfulNiemeierType.invariantAlternatingForms_lattice_eq_bot` and
  `TauCeti.BinaryGolay.invariantAlternatingForms_constructionALattice_eq_bot`: there are no
  nonzero invariant alternating forms in positive degree.

## References

* G. Chenevier and O. Taïbi, *Siegel modular forms of weight 13 and the Leech lattice*,
  Proposition 4.1.
-/

public section

namespace TauCeti

open IntegralLattice

namespace RootfulNiemeierType

/-- The roots of each of the 23 rootful Niemeier lattices span the ambient rational space. -/
theorem span_rat_vectorsOfNorm_two_lattice (r : RootfulNiemeierType) :
    Submodule.span ℚ ((fun x : r.lattice ↦ (x : ∀ i, Fin (r.componentType i).rank → ℚ)) ''
      r.lattice.vectorsOfNorm 2) = ⊤ := by
  rw [← Submodule.span_span_of_tower ℤ ℚ, span_vectorsOfNorm_two_lattice]
  exact r.rootLattice.isFullLattice.span_eq_top

/-- **None of the 23 rootful Niemeier lattices has a nonzero invariant alternating form of positive
degree.** -/
theorem invariantAlternatingForms_lattice_eq_bot (r : RootfulNiemeierType) {g : ℕ} (hg : 0 < g) :
    r.lattice.invariantAlternatingForms g = ⊥ :=
  invariantAlternatingForms_eq_bot_of_roots_span _ r.span_rat_vectorsOfNorm_two_lattice hg

end RootfulNiemeierType

namespace BinaryGolay

/-- The roots `±2 eᵢ` of the Golay Construction A lattice span the ambient rational space. -/
theorem span_rat_vectorsOfNorm_two :
    Submodule.span ℚ ((fun x : constructionALattice ↦ (x : Fin 24 → ℚ)) ''
      constructionALattice.vectorsOfNorm 2) = ⊤ := by
  rw [← Submodule.span_span_of_tower ℤ ℚ, span_vectorsOfNorm_two]
  exact (ConstructionA.zeroLattice 2 (Fin 24)).isFullLattice.span_eq_top

/-- **The Golay Construction A lattice has no nonzero invariant alternating form of positive
degree.** -/
theorem invariantAlternatingForms_constructionALattice_eq_bot {g : ℕ} (hg : 0 < g) :
    constructionALattice.invariantAlternatingForms g = ⊥ :=
  invariantAlternatingForms_eq_bot_of_roots_span _ span_rat_vectorsOfNorm_two hg

end BinaryGolay

end TauCeti
