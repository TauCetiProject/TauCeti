/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.RingTheory.LocalRing.ResidueField.Submodule

/-!
# Neighbours with complementary residue subspaces

Two segments of lattice classes with a common initial vertex can be described using the
same decomposition of the initial lattice when the two residue subspaces are complementary.

## Main result

* `TauCeti.LatticeClass.exists_compl_of_isCompl_neighborSubspace`: for a full lattice `L` over
  a discrete valuation ring and two neighbours of its class with complementary residue
  subspaces, there are disjoint submodules `A` and `B` with sum `L`. The two representatives
  are `A ⊔ 𝔪 L` and `B ⊔ 𝔪 L`, where `𝔪` is the maximal ideal.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, Bull. Soc. Math. France 112 (1984), §§1.1–1.5, for the lattice chain model.
* `TauCeti.LatticeClass.neighborSubspaceEquiv` for the description of neighbours.
* `Submodule.exists_compl_of_isCompl_iccOrderIsoResidueSubmodule` for the local-ring splitting.
* `IsLocalRing.span_eq_top_of_tmul_eq_basis` and `Module.IsLocalRing.linearIndependent_of_flat`
  for lifting a basis of the reduction.
-/

public section

open IsLocalRing (maximalIdeal)
open Submodule

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- For two neighbours of the class of a full lattice `L` with complementary subspaces of the
reduction of `L`, there are disjoint submodules `A` and `B` of the ambient vector space with
sum `L` such that the representatives of the neighbours are the sums of `A` and `B` respectively
with the maximal ideal multiple of `L`. -/
theorem exists_compl_of_isCompl_neighborSubspace (L : fullLattices O K V)
    (x y : (graph O K V).neighborSet (mk L))
    (h : IsCompl (neighborSubspaceEquiv L x).val (neighborSubspaceEquiv L y).val) :
    ∃ A B : Submodule O V, Disjoint A B ∧ A ⊔ B = L.val ∧
      (neighborEquiv L x).val = A ⊔ maximalIdeal O • L.val ∧
      (neighborEquiv L y).val = B ⊔ maximalIdeal O • L.val := by
  have := IsLattice.free_of_valuationRing K L.val
  have := IsLattice.finite K L.val
  rw [coe_neighborSubspaceEquiv_apply, coe_neighborSubspaceEquiv_apply] at h
  exact Submodule.exists_compl_of_isCompl_iccOrderIsoResidueSubmodule L.val _ _ h

end TauCeti.LatticeClass
