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

/-- **None of the 23 rootful Niemeier lattices has a nonzero invariant alternating form of positive
degree.** -/
theorem invariantAlternatingForms_lattice_eq_bot (r : RootfulNiemeierType) {g : ℕ} (hg : 0 < g) :
    r.lattice.invariantAlternatingForms g = ⊥ :=
  invariantAlternatingForms_eq_bot_of_roots_span _ r.span_rat_vectorsOfNorm_two_lattice hg

end RootfulNiemeierType

namespace BinaryGolay

/-- **The Golay Construction A lattice has no nonzero invariant alternating form of positive
degree.** -/
theorem invariantAlternatingForms_constructionALattice_eq_bot {g : ℕ} (hg : 0 < g) :
    constructionALattice.invariantAlternatingForms g = ⊥ :=
  invariantAlternatingForms_eq_bot_of_roots_span _ span_rat_vectorsOfNorm_two hg

end BinaryGolay

end TauCeti
