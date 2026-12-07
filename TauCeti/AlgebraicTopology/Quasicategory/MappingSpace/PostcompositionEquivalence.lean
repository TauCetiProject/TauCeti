/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.MappingSpace
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Postcomposition with an equivalence on right mapping spaces

For an equivalence edge `g : y ⟶ z` in a quasicategory `X`, postcomposition induces a weak
homotopy equivalence `Hom^R_X(x, y) ⟶ Hom^R_X(x, z)` for every vertex `x`.
This allows the target of a right mapping space to be transported along an equivalence.

The mapping-space criterion for Cartesian edges over a point identifies the target projection
from composition triangles as a weak homotopy equivalence. The chosen postcomposition map
factors through this projection using a section of the source projection, which is a trivial
fibration. The result therefore applies to the existing `SSet.rightMappingSpace.postcomp`,
whose independence of the section up to homotopy is proved in
`SSet.rightMappingSpace.exists_homotopy_postcomp`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.3, specialized to a point as base.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet.rightMappingSpace

variable {X : SSet.{u}} [Quasicategory X] {y z : X _⦋0⦌}

/-- Postcomposition with an equivalence edge of a quasicategory is a weak homotopy equivalence
on every right mapping space. -/
theorem isWeakHomotopyEquivalence_postcomp (x : X _⦋0⦌) (g : Edge y z)
    (hg : g.IsEquivalence) : IsWeakHomotopyEquivalence (postcomp x g) := by
  obtain ⟨s, hs, he⟩ := exists_section_postcomp (x := x) g
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms (postcompSpace.rlp_src x g)
  rw [← he, isWeakHomotopyEquivalence_section_comp_iff _ s hs]
  exact (g.isEquivalence_iff_forall_isWeakHomotopyEquivalence_tgt).1 hg x

end SSet.rightMappingSpace
