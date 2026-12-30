/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
public import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.RingTheory.Length.Free

/-!
# The index of a neighbor of a lattice class

Let `O` be a discrete valuation ring with fraction field `K` and residue field `κ`.
For a full lattice `L` in a `K`-vector space `V` and a neighbor of its class,
`TauCeti.LatticeClass.lengthIndex_neighbor` identifies the index of the representative
between `𝔪 L` and `L` with the codimension of the corresponding subspace of `κ ⊗[O] L`.
Reduction of the index modulo the dimension gives the type relative to `L`.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §§1.9 and 2.11, pp. 268 and 283.
* `TauCeti.LatticeClass.type_mk` and `TauCeti.LatticeClass.neighborSubspaceEquiv`
  give the type and the correspondence with subspaces.
* OpenAI Codex assisted with the formalization.
-/

public section

open IsLocalRing (ResidueField)
open Module Submodule

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- For a full lattice `L` and a neighbor `y` of its class, the index in `L` of the
representative of `y` strictly between `𝔪 L` and `L` is its residue codimension. -/
theorem lengthIndex_neighbor (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) :
    lengthIndex (L : Submodule O V) (neighborEquiv L y).val =
      ((finrank K V - finrank (ResidueField O) (neighborSubspaceEquiv L y).val : ℕ) : ℤ) := by
  have := Module.Finite.of_fg (IsLattice.fg K (L : Submodule O V))
  rw [lengthIndex_of_le (neighborEquiv L y).property.2.le, coe_neighborSubspaceEquiv_apply,
    length_quotient_eq_length_residue_quotient
      (L := (L : Submodule O V)) ⟨_, Set.Ioo_subset_Icc_self (neighborEquiv L y).property⟩]
  rw [Module.toNat_length_eq_finrank, Submodule.finrank_quotient,
    IsFullLattice.finrank_residueField_tensorProduct K]

end TauCeti.LatticeClass
