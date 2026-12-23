/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.SimplyConnectedModule.Lattice
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Fundamental.RankOne

/-!
# The full-weight lattice in rank one

In rank one the full-weight module has a single summand `L(ϖ)`, the two-dimensional standard
module with basis `v⁺`, `f v⁺`. So the full-weight lattice has rank two, and the simply connected
group scheme built on it is a closed subgroup scheme of `GL₂`.

## Main results

* `TauCeti.DynkinType.finrank_scLattice`: the rank of the full-weight lattice is the sum of the
  ranks of the fundamental lattices.
* `TauCeti.DynkinType.scWeightBasisCard_of_rank_eq_one`: in rank one the weight basis of the
  full-weight lattice has two vectors.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.
-/

public section

namespace TauCeti.DynkinType

variable (t : DynkinType) (ht : t.Valid)

/-- The rank of the full-weight lattice is the sum of the ranks of the fundamental lattices. -/
theorem finrank_scLattice :
    Module.finrank ℤ (t.scLattice ht) =
      ∑ i, Module.finrank ℤ (t.fundamentalLattice ht i) := by
  simp only [Submodule.IsFullLattice.finrank_eq ℚ]
  exact Module.finrank_directSum _ _

/-- **In rank one the weight basis of the full-weight lattice has two vectors.** -/
theorem scWeightBasisCard_of_rank_eq_one (hrank : t.rank = 1) : t.scWeightBasisCard ht = 2 := by
  rw [scWeightBasisCard_eq_finrank]
  refine (t.finrank_scLattice ht).trans ?_
  simp [t.finrank_fundamentalLattice_of_rank_eq_one ht hrank, hrank]

end TauCeti.DynkinType
