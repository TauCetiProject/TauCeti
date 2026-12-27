/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootLattice

/-!
# The weight lattice of a Chevalley datum of type F₄

In type F₄ the roots span the full weight lattice. Since the weights of every Chevalley
datum span a lattice containing the roots, any two such data have the same character
lattice. In particular, one can compare each of them with the simply connected datum.
-/

public section

namespace TauCeti.DynkinType

/-- Every F₄ datum has the full weight lattice. -/
@[simp] theorem ChevalleyDatum.weightLattice_F4 {ht : F4.Valid} (D : ChevalleyDatum F4 ht) :
    D.weightLattice = ⊤ :=
  D.weightLattice_eq_top_of_span_range_root_eq_top
    ((F4.span_range_root_eq_top_iff ht).mpr (.inr (.inl rfl)))

end TauCeti.DynkinType
