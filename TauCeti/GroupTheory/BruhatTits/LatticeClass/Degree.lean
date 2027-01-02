/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
public import TauCeti.LinearAlgebra.Dimension.ProperSubspace
import TauCeti.Algebra.Module.Lattice.ValuationRing
public import TauCeti.RingTheory.LocalRing.CovBy
import TauCeti.RingTheory.LocalRing.Module

/-!
# The degree of a vertex of the tree of lattice classes

Let `O` be a discrete valuation ring with fraction field `K`, maximal ideal `𝔪` and residue field
`κ`, and let `V` be a `K`-vector space. By `TauCeti.LatticeClass.neighborEquiv`, the neighbours
of the class of a full lattice `L` in the graph `TauCeti.LatticeClass.graph O K V` correspond to
the submodules strictly between `𝔪 L` and `L`. These in turn correspond to the proper nonzero
subspaces of the reduction `κ ⊗[O] L ≅ L ⧸ 𝔪 L` of `L`
(`TauCeti.LatticeClass.neighborSubspaceEquiv`), a `κ`-vector space of dimension `dim_K V`. In
particular every vertex has a neighbour once `dim_K V ≥ 2`.

When `V` is a plane, the proper nonzero subspaces of `κ ⊗[O] L ≅ κ²` are its lines, the points of
the projective line over `κ` (`TauCeti.LatticeClass.neighborProjectivizationEquiv`). If `κ` has `q`
elements, every vertex of the tree of `SL₂(K)` therefore has exactly `q + 1` neighbours
(`TauCeti.LatticeClass.natCard_neighborSet`).

## Main results

* `TauCeti.LatticeClass.neighborSubspaceEquiv`: the neighbours of the class of `L` correspond to
  the proper nonzero subspaces of `κ ⊗[O] L`; `one_tmul_mem_neighborSubspaceEquiv_iff` reads the
  subspace of a neighbour on its representative between `𝔪 L` and `L`.
* `TauCeti.LatticeClass.eq_of_mem_neighborEquiv`: for `dim_K V ≤ 2`, a neighbour of the class of
  `L` is determined by one vector of its representative outside `𝔪 L`.
* `TauCeti.LatticeClass.neighborSet_nonempty`: if `dim_K V ≥ 2`, every vertex has a neighbour.
* `TauCeti.LatticeClass.finite_neighborSet`: if the residue field is finite, every vertex has
  finitely many neighbours.
* `TauCeti.LatticeClass.neighborProjectivizationEquiv`: for `dim_K V = 2`, the neighbours of the
  class of `L` are the points of the projective line `ℙ(κ ⊗[O] L)`;
  `submodule_neighborProjectivizationEquiv` identifies the point of a neighbour with its line.
* `TauCeti.LatticeClass.natCard_neighborSet`: for `dim_K V = 2` and a residue field with `q`
  elements, every vertex has `q + 1` neighbours.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter II, §1.1.
* P. Garrett, *Buildings and Classical Groups*, Chapman & Hall (1997), §19.3.
-/

public section

open scoped Pointwise TensorProduct LinearAlgebra.Projectivization
open IsLocalRing (maximalIdeal ResidueField)
open Module

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- **The neighbours of a lattice class as subspaces.** The classes adjacent to the class of a
full lattice `L` correspond to the proper nonzero subspaces of the reduction `κ ⊗[O] L` of `L`
over the residue field `κ`: the neighbour with representative `M` strictly between `𝔪 L` and `L`
corresponds to the image of `M` in `κ ⊗[O] L ≅ L ⧸ 𝔪 L`. -/
noncomputable def neighborSubspaceEquiv (L : fullLattices O K V) :
    (graph O K V).neighborSet (mk L) ≃
      {W : Submodule (ResidueField O) (ResidueField O ⊗[O] L) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  (neighborEquiv L).trans <| (Equiv.subtypeEquivRight fun _ ↦ Set.mem_Ioo.symm).trans
    (Submodule.iooOrderIsoResidueSubmodule (L : Submodule O V)).toEquiv

/-- The subspace of a neighbour `y` corresponds to the representative `neighborEquiv L y` under
`Submodule.iccOrderIsoResidueSubmodule`. -/
@[simp]
theorem coe_neighborSubspaceEquiv_apply (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) :
    (neighborSubspaceEquiv L y).val = Submodule.iccOrderIsoResidueSubmodule (L : Submodule O V)
      ⟨neighborEquiv L y, Set.Ioo_subset_Icc_self (neighborEquiv L y).property⟩ := by
  simp [neighborSubspaceEquiv]

/-- **Membership in the subspace of a neighbour.** For `x ∈ L`, the vector `1 ⊗ x` of the
reduction `κ ⊗[O] L` lies in the subspace attached to a neighbour `y` exactly when `x` lies in
the representative `neighborEquiv L y` of `y` strictly between `𝔪 L` and `L`. -/
theorem one_tmul_mem_neighborSubspaceEquiv_iff (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) (x : (L : Submodule O V)) :
    (1 : ResidueField O) ⊗ₜ[O] x ∈ (neighborSubspaceEquiv L y).val ↔
      (x : V) ∈ (neighborEquiv L y : Submodule O V) := by
  rw [coe_neighborSubspaceEquiv_apply, Submodule.one_tmul_mem_iccOrderIsoResidueSubmodule_iff]

/-- **A neighbour is determined by one vector.** In dimension at most two, two neighbours of the
class of `L` are equal as soon as their representatives between `𝔪 L` and `L` share a vector
outside `𝔪 L`. -/
theorem eq_of_mem_neighborEquiv (hV : finrank K V ≤ 2) {L : fullLattices O K V}
    {y z : (graph O K V).neighborSet (mk L)} {x : V}
    (hx : x ∉ maximalIdeal O • (L : Submodule O V)) (hy : x ∈ (neighborEquiv L y : Submodule O V))
    (hz : x ∈ (neighborEquiv L z : Submodule O V)) : y = z := by
  refine (neighborEquiv L).injective (Subtype.ext (by_contra fun hne => hx ?_))
  obtain ⟨e, f, hef⟩ := Submodule.IsFullLattice.exists_span_pair_eq K (L : Submodule O V) hV
  exact IsLocalRing.inf_le_maximalIdeal_smul hef (neighborEquiv L y).property.1.le
    (neighborEquiv L y).property.2 (neighborEquiv L z).property.1.le
    (neighborEquiv L z).property.2 hne ⟨hy, hz⟩

/-- **No isolated vertices.** If `dim_K V ≥ 2`, every lattice class has a neighbour. -/
theorem neighborSet_nonempty (hV : 2 ≤ finrank K V) (x : LatticeClass O K V) :
    ((graph O K V).neighborSet x).Nonempty := by
  induction x using ind with | h L => ?_
  obtain ⟨W, hW⟩ := Submodule.exists_ne_bot_and_ne_top_of_two_le_finrank
    ((Submodule.IsFullLattice.finrank_residueField_tensorProduct K (L : Submodule O V)).symm ▸ hV)
  exact ⟨_, ((neighborSubspaceEquiv L).symm ⟨W, hW⟩).property⟩

/-- If the residue field of `O` is finite, every lattice class has finitely many neighbours. -/
instance finite_neighborSet [Finite (ResidueField O)] (x : LatticeClass O K V) :
    Finite ((graph O K V).neighborSet x) := by
  induction x using ind with | h L => ?_
  have := Submodule.IsLattice.finite K (L : Submodule O V)
  have : Finite (ResidueField O ⊗[O] L) := Module.finite_of_finite (ResidueField O)
  exact .of_equiv _ (neighborSubspaceEquiv L).symm

/-- **The neighbours of a vertex of the tree.** When `V` is a plane, the classes adjacent to the
class of a full lattice `L` correspond to the points of the projective line `ℙ(κ ⊗[O] L)` over
the residue field `κ`. -/
noncomputable def neighborProjectivizationEquiv (hV : finrank K V = 2) (L : fullLattices O K V) :
    (graph O K V).neighborSet (mk L) ≃ ℙ (ResidueField O) (ResidueField O ⊗[O] L) :=
  have hL := (Submodule.IsFullLattice.finrank_residueField_tensorProduct K
    (L : Submodule O V)).trans hV
  (neighborEquiv L).trans <|
    (Equiv.subtypeEquivRight fun _ ↦
      (Submodule.maximalIdeal_smul_covBy_and_covBy_iff hL).symm).trans
    (Submodule.covByCovByEquivProjectivization (L : Submodule O V) hL)

/-- The point of `ℙ(κ ⊗[O] L)` attached to a neighbour `y` is the line
`neighborSubspaceEquiv L y` of `κ ⊗[O] L`. -/
@[simp]
theorem submodule_neighborProjectivizationEquiv (hV : finrank K V = 2) (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) :
    (neighborProjectivizationEquiv hV L y).submodule = (neighborSubspaceEquiv L y).val := by
  simp [neighborProjectivizationEquiv]

/-- **The tree of `SL₂` is `(q + 1)`-regular.** When `V` is a plane and the residue field of `O`
has `q` elements, every lattice class has exactly `q + 1` neighbours. -/
theorem natCard_neighborSet [Finite (ResidueField O)] (hV : finrank K V = 2)
    (x : LatticeClass O K V) :
    Nat.card ((graph O K V).neighborSet x) = Nat.card (ResidueField O) + 1 := by
  induction x using ind with | h L => ?_
  rw [Nat.card_congr (neighborProjectivizationEquiv hV L),
    Projectivization.card_of_finrank_two _ _
      ((Submodule.IsFullLattice.finrank_residueField_tensorProduct K (L : Submodule O V)).trans hV)]

end TauCeti.LatticeClass
