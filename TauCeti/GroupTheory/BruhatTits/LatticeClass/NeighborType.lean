/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
public import TauCeti.GroupTheory.BruhatTits.LatticeClass.VertexType
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.RingTheory.Length.Free

/-!
# Types of neighbors of a lattice class

Let `O` be a discrete valuation ring with fraction field `K` and residue field `κ`.
For a full lattice `L` in a `K`-vector space `V`, the subspaces of `κ ⊗[O] L`
corresponding to neighbors of `[L]` determine the types of those neighbors.

## Main results

* `TauCeti.LatticeClass.type_neighbor`: relative to `L`, the type of a neighbor is
  the codimension of its residue subspace modulo the dimension of `V`.
* `TauCeti.LatticeClass.type_eq_iff_finrank_neighborSubspaceEquiv`: for any full
  reference lattice, two neighbors of `[L]` have equal types exactly when their
  residue subspaces have equal dimensions.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §§1.9 and 2.11, pp. 268 and 283.
* `TauCeti.LatticeClass.type_mk` and `TauCeti.LatticeClass.neighborSubspaceEquiv`
  give the type and the correspondence with subspaces.
* OpenAI Codex assisted with the formalization.
-/

public section

open scoped TensorProduct
open IsLocalRing (ResidueField)
open Module Submodule

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- Relative to a full lattice `L`, the type of a neighbor of its class is the
codimension of the corresponding residue subspace modulo the dimension of `V`. -/
theorem type_neighbor (L : fullLattices O K V) (y : (graph O K V).neighborSet (mk L)) :
    type L y.val = ((finrank K V - finrank (ResidueField O) (neighborSubspaceEquiv L y).val :
      ℕ) : ZMod (finrank K V)) := by
  have := Module.Finite.of_fg (IsLattice.fg K (L : Submodule O V))
  let W := (neighborSubspaceEquiv L y).val
  let π := TensorProduct.mk O (ResidueField O) (L : Submodule O V) 1
  let q := (W.mkQ.restrictScalars O).comp π
  have hπ : Function.Surjective π :=
    TensorProduct.mk_surjective O (L : Submodule O V) (ResidueField O)
      IsLocalRing.residue_surjective
  have hq : Function.Surjective q := W.mkQ_surjective.comp hπ
  have hker : (neighborEquiv L y).val.comap (L : Submodule O V).subtype = LinearMap.ker q := by
    ext x
    rw [LinearMap.mem_ker]
    unfold q π
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, TensorProduct.mk_apply]
    exact (one_tmul_mem_neighborSubspaceEquiv_iff L y x).symm
  -- The quotient by the representative has the length of the residue quotient.
  have hlength : length O ((L : Submodule O V) ⧸ (neighborEquiv L y).val.comap
      (L : Submodule O V).subtype) = length (ResidueField O) ((ResidueField O ⊗[O] L) ⧸ W) := by
    rw [hker, (q.quotKerEquivOfSurjective hq).length_eq]
    exact Module.length_eq_of_surjective IsLocalRing.residue_surjective
  rw [← mk_neighborEquiv_apply L y, type_mk, lengthIndex_of_le (neighborEquiv L y).property.2.le,
    hlength, Int.cast_natCast]
  rw [Module.toNat_length_eq_finrank, Submodule.finrank_quotient,
    IsFullLattice.finrank_residueField_tensorProduct K]

/-- For any full reference lattice `L₀`, two neighbors of the class of a full
lattice `L` have equal types exactly when their subspaces in the reduction of `L`
have equal dimensions. -/
theorem type_eq_iff_finrank_neighborSubspaceEquiv (L₀ L : fullLattices O K V)
    (y z : (graph O K V).neighborSet (mk L)) :
    type L₀ y.val = type L₀ z.val ↔
      finrank (ResidueField O) (neighborSubspaceEquiv L y).val =
        finrank (ResidueField O) (neighborSubspaceEquiv L z).val := by
  have := Module.Finite.of_fg (IsLattice.fg K (L : Submodule O V))
  have bounds (x : (graph O K V).neighborSet (mk L)) :
      0 < finrank (ResidueField O) (neighborSubspaceEquiv L x).val ∧
        finrank (ResidueField O) (neighborSubspaceEquiv L x).val < finrank K V := by
    have h := (neighborSubspaceEquiv L x).property
    rw [← IsFullLattice.finrank_residueField_tensorProduct K (L : Submodule O V),
      ← finrank_bot (ResidueField O) (ResidueField O ⊗[O] L)]
    exact ⟨Submodule.finrank_strictMono (bot_lt_iff_ne_bot.mpr h.1), Submodule.finrank_lt h.2⟩
  rw [← type_mk_add_type L₀ L y.val, ← type_mk_add_type L₀ L z.val, add_right_inj,
    type_neighbor, type_neighbor]
  constructor
  · intro h
    have hy := bounds y
    have hz := bounds z
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · intro h
    rw [h]

end TauCeti.LatticeClass
