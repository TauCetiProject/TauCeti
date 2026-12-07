/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Module.Submodule.Quotient.Ioo
public import TauCeti.Algebra.Module.Submodule.RestrictScalars
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
public import TauCeti.LinearAlgebra.Dimension.ProperSubspace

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

* `TauCeti.LatticeClass.finrank_residueField_tensorProduct`: for a full lattice `L`, the
  reduction `κ ⊗[O] L` has dimension `dim_K V`.
* `TauCeti.LatticeClass.neighborSubspaceEquiv`: the neighbours of the class of `L` correspond to
  the proper nonzero subspaces of `κ ⊗[O] L`; `one_tmul_mem_neighborSubspaceEquiv_iff` reads the
  subspace of a neighbour on its representative between `𝔪 L` and `L`.
* `TauCeti.LatticeClass.neighborSet_nonempty`: if `dim_K V ≥ 2`, every vertex has a neighbour.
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

/-- **The reduction of a full lattice.** For a full lattice `L` over a discrete valuation ring `O`
with residue field `κ`, the `κ`-vector space `κ ⊗[O] L` has dimension `dim_K V`. -/
theorem finrank_residueField_tensorProduct (L : fullLattices O K V) :
    finrank (ResidueField O) (ResidueField O ⊗[O] L) = finrank K V := by
  have := Submodule.IsLattice.finite K (L : Submodule O V)
  have := Module.IsTorsionFree.trans K (S := O) (M := V)
  rw [finrank_baseChange, Submodule.IsFullLattice.finrank_eq K]

/-- The copy `𝔪 • ⊤` of `𝔪 L` inside `L` maps onto `𝔪 L`. -/
private theorem map_subtype_maximalIdeal_smul_top (L : Submodule O V) :
    (maximalIdeal O • (⊤ : Submodule O L)).map L.subtype = maximalIdeal O • L := by
  rw [Submodule.map_smul'', Submodule.map_subtype_top]

/-- Every scalar of the residue field acts on `κ ⊗[O] L` as a scalar of `O`. -/
private theorem exists_smul_eq_residue_smul (L : Submodule O V) (a : ResidueField O) :
    ∃ r : O, ∀ x : ResidueField O ⊗[O] L, r • x = a • x := by
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
  exact ⟨r, fun x ↦ (algebraMap_smul (ResidueField O) r x).symm⟩

/-- The `O`-submodules of `L ⧸ 𝔪 L` are the `κ`-subspaces of `κ ⊗[O] L`, through the
identification `κ ⊗[O] L ≅ L ⧸ 𝔪 L` of `TensorProduct.quotTensorEquivQuotSMul`. -/
private noncomputable def submoduleQuotientEquiv (L : Submodule O V) :
    Submodule O (L ⧸ maximalIdeal O • (⊤ : Submodule O L)) ≃o
      Submodule (ResidueField O) (ResidueField O ⊗[O] L) :=
  -- Mathlib states this identification for the quotient ring `O ⧸ 𝔪`; the residue field
  -- `ResidueField O` is by definition `O ⧸ maximalIdeal O`, which the `show` records.
  (Submodule.orderIsoMapComap
    (show ResidueField O ⊗[O] L ≃ₗ[O] L ⧸ maximalIdeal O • (⊤ : Submodule O L) from
      TensorProduct.quotTensorEquivQuotSMul L (maximalIdeal O)).symm).trans
    { Submodule.equivOfScalarAction (exists_smul_eq_residue_smul L) with
      map_rel_iff' := by simp [le_iff_mem_imp_mem] }

/-- **The neighbours of a lattice class as subspaces.** The classes adjacent to the class of a
full lattice `L` correspond to the proper nonzero subspaces of the reduction `κ ⊗[O] L` of `L`
over the residue field `κ`: the neighbour with representative `M` strictly between `𝔪 L` and `L`
corresponds to the image of `M` in `κ ⊗[O] L ≅ L ⧸ 𝔪 L`. -/
noncomputable def neighborSubspaceEquiv (L : fullLattices O K V) :
    (graph O K V).neighborSet (mk L) ≃
      {W : Submodule (ResidueField O) (ResidueField O ⊗[O] L) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  (neighborEquiv L).trans <|
    (Submodule.iooOrderIsoQuotientOfMapEq _
      (map_subtype_maximalIdeal_smul_top (L : Submodule O V))).toEquiv.trans <|
    (submoduleQuotientEquiv (L : Submodule O V)).toEquiv.subtypeEquiv fun W ↦ by
      simp only [ne_eq, OrderIso.coe_toEquiv, map_eq_bot_iff, map_eq_top_iff]

/-- **Membership in the subspace of a neighbour.** For `x ∈ L`, the vector `1 ⊗ x` of the
reduction `κ ⊗[O] L` lies in the subspace attached to a neighbour `y` exactly when `x` lies in
the representative `neighborEquiv L y` of `y` strictly between `𝔪 L` and `L`. -/
@[simp]
theorem one_tmul_mem_neighborSubspaceEquiv_iff (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) (x : (L : Submodule O V)) :
    (1 : ResidueField O) ⊗ₜ[O] x ∈ (neighborSubspaceEquiv L y).val ↔
      (x : V) ∈ (neighborEquiv L y : Submodule O V) := by
  have h := Submodule.mk_mem_iooOrderIsoQuotientOfMapEq_iff _
    (map_subtype_maximalIdeal_smul_top (L : Submodule O V)) (neighborEquiv L y) x
  rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (maximalIdeal O) x] at h
  simp only [neighborSubspaceEquiv, submoduleQuotientEquiv, Equiv.trans_apply,
    Equiv.subtypeEquiv_apply, OrderIso.coe_toEquiv, OrderIso.trans_apply,
    Submodule.orderIsoMapComap_apply, RelIso.coe_fn_mk, Submodule.mem_equivOfScalarAction,
    Submodule.mem_map_equiv]
  -- `h` is the goal: `(1 : ResidueField O)` is by definition `(1 : O ⧸ maximalIdeal O)`.
  exact h

/-- **No leaves.** If `dim_K V ≥ 2`, every lattice class has a neighbour. -/
theorem neighborSet_nonempty (hV : 2 ≤ finrank K V) (x : LatticeClass O K V) :
    ((graph O K V).neighborSet x).Nonempty := by
  induction x using ind with | h L => ?_
  obtain ⟨W, hW⟩ := Submodule.exists_ne_bot_and_ne_top_of_two_le_finrank
    ((finrank_residueField_tensorProduct L).symm ▸ hV)
  exact ⟨_, ((neighborSubspaceEquiv L).symm ⟨W, hW⟩).property⟩

/-- **The neighbours of a vertex of the tree.** When `V` is a plane, the classes adjacent to the
class of a full lattice `L` correspond to the points of the projective line `ℙ(κ ⊗[O] L)` over
the residue field `κ`. -/
noncomputable def neighborProjectivizationEquiv (hV : finrank K V = 2) (L : fullLattices O K V) :
    (graph O K V).neighborSet (mk L) ≃ ℙ (ResidueField O) (ResidueField O ⊗[O] L) :=
  (neighborSubspaceEquiv L).trans <|
    (Equiv.subtypeEquivRight fun W ↦ W.ne_bot_and_ne_top_iff_finrank_eq_one_of_finrank_eq_two
      ((finrank_residueField_tensorProduct L).trans hV)).trans
    (Projectivization.equivSubmodule _ _).symm

/-- The point of `ℙ(κ ⊗[O] L)` attached to a neighbour `y` is the line
`neighborSubspaceEquiv L y` of `κ ⊗[O] L`. -/
@[simp]
theorem submodule_neighborProjectivizationEquiv (hV : finrank K V = 2) (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) :
    (neighborProjectivizationEquiv hV L y).submodule = (neighborSubspaceEquiv L y).val :=
  Projectivization.submodule_mk'' _ _

/-- **The tree of `SL₂` is `(q + 1)`-regular.** When `V` is a plane and the residue field of `O`
has `q` elements, every lattice class has exactly `q + 1` neighbours. -/
theorem natCard_neighborSet [Finite (ResidueField O)] (hV : finrank K V = 2)
    (x : LatticeClass O K V) :
    Nat.card ((graph O K V).neighborSet x) = Nat.card (ResidueField O) + 1 := by
  induction x using ind with | h L => ?_
  rw [Nat.card_congr (neighborProjectivizationEquiv hV L),
    Projectivization.card_of_finrank_two _ _ ((finrank_residueField_tensorProduct L).trans hV)]

end TauCeti.LatticeClass
