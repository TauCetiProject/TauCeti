/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Module.Submodule.Quotient
public import TauCeti.Algebra.Module.Submodule.RestrictScalars
public import TauCeti.GroupTheory.BruhatTits.LatticeClass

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
  class of `L` are the points of the projective line `ℙ(κ ⊗[O] L)`.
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

/-- The submodules strictly between `𝔪 L` and `L` correspond to the proper nonzero
`O`-submodules of `L ⧸ 𝔪 L`: this is the interval correspondence
`Submodule.iccOrderIsoQuotientOfMapEq` restricted to the open interval. -/
private noncomputable def betweenEquivSubmodule (L : Submodule O V) :
    {M : Submodule O V // maximalIdeal O • L < M ∧ M < L} ≃
      {W : Submodule O (L ⧸ maximalIdeal O • (⊤ : Submodule O L)) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  let e := Submodule.iccOrderIsoQuotientOfMapEq (maximalIdeal O • (⊤ : Submodule O L))
    (by rw [Submodule.map_smul'', Submodule.map_subtype_top])
  have hle : maximalIdeal O • L ≤ L := Submodule.smul_le_right
  have hbot : e ⟨_, le_rfl, hle⟩ = ⊥ := e.map_bot' (fun M ↦ M.property.1) fun _ ↦ bot_le
  have htop : e ⟨L, hle, le_rfl⟩ = ⊤ := e.map_top' (fun M ↦ M.property.2) fun _ ↦ le_top
  { toFun M := ⟨e ⟨M, M.property.1.le, M.property.2.le⟩, by
      rw [← bot_lt_iff_ne_bot, ← lt_top_iff_ne_top, ← hbot, ← htop, e.lt_iff_lt, e.lt_iff_lt]
      exact M.property⟩
    invFun W := ⟨(e.symm W).val, by
      have hbot' : e.symm ⊥ = ⟨_, le_rfl, hle⟩ := by rw [← hbot, e.symm_apply_apply]
      have htop' : e.symm ⊤ = ⟨L, hle, le_rfl⟩ := by rw [← htop, e.symm_apply_apply]
      have h₁ := e.symm.lt_iff_lt.2 (bot_lt_iff_ne_bot.2 W.property.1)
      have h₂ := e.symm.lt_iff_lt.2 (lt_top_iff_ne_top.2 W.property.2)
      rw [hbot'] at h₁
      rw [htop'] at h₂
      exact ⟨h₁, h₂⟩⟩
    left_inv M := by
      ext1
      simp only [OrderIso.symm_apply_apply]
    right_inv W := Subtype.ext (e.apply_symm_apply W.val) }

private theorem mk_mem_betweenEquivSubmodule_iff (L : Submodule O V)
    (M : {M : Submodule O V // maximalIdeal O • L < M ∧ M < L}) (x : L) :
    Submodule.Quotient.mk x ∈ (betweenEquivSubmodule L M).val ↔ (x : V) ∈ M.val :=
  Submodule.mk_mem_iccOrderIsoQuotientOfMapEq_iff _ _ _ x

/-- Every scalar of the residue field acts on `κ ⊗[O] L` as a scalar of `O`. -/
private theorem exists_smul_eq_residue_smul (L : Submodule O V) (a : ResidueField O) :
    ∃ r : O, ∀ x : ResidueField O ⊗[O] L, r • x = a • x := by
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
  exact ⟨r, fun x ↦ (algebraMap_smul (ResidueField O) r x).symm⟩

/-- The reduction `κ ⊗[O] L` of `L` is `L ⧸ 𝔪 L`. -/
private noncomputable def reductionEquiv (L : Submodule O V) :
    ResidueField O ⊗[O] L ≃ₗ[O] L ⧸ maximalIdeal O • (⊤ : Submodule O L) :=
  TensorProduct.quotTensorEquivQuotSMul L (maximalIdeal O)

private theorem reductionEquiv_one_tmul (L : Submodule O V) (x : L) :
    reductionEquiv L ((1 : ResidueField O) ⊗ₜ[O] x) = Submodule.Quotient.mk x := by
  -- The residue field is the quotient `O ⧸ 𝔪` by definition, with `1` the class of `1`.
  have h := TensorProduct.quotTensorEquivQuotSMul_mk_tmul (M := L) (maximalIdeal O) 1 x
  rw [one_smul] at h
  exact h

/-- The `O`-submodules of `L ⧸ 𝔪 L` are the `κ`-subspaces of `κ ⊗[O] L`. -/
private noncomputable def submoduleQuotientEquiv (L : Submodule O V) :
    Submodule O (L ⧸ maximalIdeal O • (⊤ : Submodule O L)) ≃
      Submodule (ResidueField O) (ResidueField O ⊗[O] L) :=
  (Submodule.orderIsoMapComap (reductionEquiv L).symm).toEquiv.trans
    (Submodule.equivOfScalarAction (exists_smul_eq_residue_smul L))

private theorem submoduleQuotientEquiv_eq_bot_iff (L : Submodule O V)
    (W : Submodule O (L ⧸ maximalIdeal O • (⊤ : Submodule O L))) :
    submoduleQuotientEquiv L W = ⊥ ↔ W = ⊥ := by
  rw [← (Submodule.restrictScalars_eq_bot_iff O), submoduleQuotientEquiv, Equiv.trans_apply,
    ← Submodule.equivOfScalarAction_symm_apply (exists_smul_eq_residue_smul L),
    Equiv.symm_apply_apply, OrderIso.coe_toEquiv, map_eq_bot_iff]

private theorem submoduleQuotientEquiv_eq_top_iff (L : Submodule O V)
    (W : Submodule O (L ⧸ maximalIdeal O • (⊤ : Submodule O L))) :
    submoduleQuotientEquiv L W = ⊤ ↔ W = ⊤ := by
  rw [← (Submodule.restrictScalars_eq_top_iff O), submoduleQuotientEquiv, Equiv.trans_apply,
    ← Submodule.equivOfScalarAction_symm_apply (exists_smul_eq_residue_smul L),
    Equiv.symm_apply_apply, OrderIso.coe_toEquiv, map_eq_top_iff]

/-- **The neighbours of a lattice class as subspaces.** The classes adjacent to the class of a
full lattice `L` correspond to the proper nonzero subspaces of the reduction `κ ⊗[O] L` of `L`
over the residue field `κ`: the neighbour with representative `M` strictly between `𝔪 L` and `L`
corresponds to the image of `M` in `κ ⊗[O] L ≅ L ⧸ 𝔪 L`. -/
noncomputable def neighborSubspaceEquiv (L : fullLattices O K V) :
    (graph O K V).neighborSet (mk L) ≃
      {W : Submodule (ResidueField O) (ResidueField O ⊗[O] L) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  (neighborEquiv L).trans <| (betweenEquivSubmodule (L : Submodule O V)).trans <|
    (submoduleQuotientEquiv (L : Submodule O V)).subtypeEquiv fun W ↦ by
      simp only [ne_eq, submoduleQuotientEquiv_eq_bot_iff, submoduleQuotientEquiv_eq_top_iff]

/-- **Membership in the subspace of a neighbour.** For `x ∈ L`, the vector `1 ⊗ x` of the
reduction `κ ⊗[O] L` lies in the subspace attached to a neighbour `y` exactly when `x` lies in
the representative `neighborEquiv L y` of `y` strictly between `𝔪 L` and `L`. -/
theorem one_tmul_mem_neighborSubspaceEquiv_iff (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) (x : (L : Submodule O V)) :
    (1 : ResidueField O) ⊗ₜ[O] x ∈ (neighborSubspaceEquiv L y).val ↔
      (x : V) ∈ (neighborEquiv L y : Submodule O V) := by
  simp only [neighborSubspaceEquiv, submoduleQuotientEquiv, Equiv.trans_apply,
    Equiv.subtypeEquiv_apply, Submodule.mem_equivOfScalarAction, OrderIso.coe_toEquiv,
    Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv, LinearEquiv.symm_symm]
  rw [reductionEquiv_one_tmul, mk_mem_betweenEquivSubmodule_iff]

/-- A vector space of dimension at least two has a proper nonzero subspace, for instance a
line. -/
private theorem exists_ne_bot_and_ne_top {k Q : Type*} [Field k] [AddCommGroup Q] [Module k Q]
    (hQ : 2 ≤ finrank k Q) : ∃ W : Submodule k Q, W ≠ ⊥ ∧ W ≠ ⊤ := by
  have : FiniteDimensional k Q := .of_finrank_pos (by omega)
  have : Nontrivial Q := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : Q)
  refine ⟨k ∙ v, by simpa using hv, fun h ↦ ?_⟩
  have h₁ := finrank_span_singleton (K := k) hv
  rw [h, finrank_top] at h₁
  omega

/-- **No leaves.** If `dim_K V ≥ 2`, every lattice class has a neighbour. -/
theorem neighborSet_nonempty (hV : 2 ≤ finrank K V) (x : LatticeClass O K V) :
    ((graph O K V).neighborSet x).Nonempty := by
  induction x using ind with | h L => ?_
  obtain ⟨W, hW⟩ := exists_ne_bot_and_ne_top ((finrank_residueField_tensorProduct L).symm ▸ hV)
  exact ⟨_, ((neighborSubspaceEquiv L).symm ⟨W, hW⟩).property⟩

/-- In a vector space of dimension two, the proper nonzero subspaces are the lines. -/
private theorem ne_bot_and_ne_top_iff_finrank_eq_one {k Q : Type*} [Field k] [AddCommGroup Q]
    [Module k Q] (hQ : finrank k Q = 2) (W : Submodule k Q) :
    W ≠ ⊥ ∧ W ≠ ⊤ ↔ finrank k W = 1 := by
  have : FiniteDimensional k Q := .of_finrank_pos (by omega)
  have hle := Submodule.finrank_le W
  refine ⟨fun ⟨h₀, h₂⟩ ↦ ?_, fun h ↦ ⟨fun h₀ ↦ ?_, fun h₂ ↦ ?_⟩⟩
  · have h₀' : finrank k W ≠ 0 := Submodule.finrank_eq_zero.not.2 h₀
    have h₂' : finrank k W ≠ 2 := fun h ↦ h₂ (Submodule.eq_top_of_finrank_eq (h.trans hQ.symm))
    omega
  · rw [h₀, finrank_bot] at h
    omega
  · rw [h₂, finrank_top] at h
    omega

/-- **The neighbours of a vertex of the tree.** When `V` is a plane, the classes adjacent to the
class of a full lattice `L` correspond to the points of the projective line `ℙ(κ ⊗[O] L)` over
the residue field `κ`. -/
noncomputable def neighborProjectivizationEquiv (hV : finrank K V = 2) (L : fullLattices O K V) :
    (graph O K V).neighborSet (mk L) ≃ ℙ (ResidueField O) (ResidueField O ⊗[O] L) :=
  (neighborSubspaceEquiv L).trans <|
    (Equiv.subtypeEquivRight fun W ↦ ne_bot_and_ne_top_iff_finrank_eq_one
      ((finrank_residueField_tensorProduct L).trans hV) W).trans
    (Projectivization.equivSubmodule _ _).symm

/-- **The tree of `SL₂` is `(q + 1)`-regular.** When `V` is a plane and the residue field of `O`
has `q` elements, every lattice class has exactly `q + 1` neighbours. -/
theorem natCard_neighborSet [Finite (ResidueField O)] (hV : finrank K V = 2)
    (x : LatticeClass O K V) :
    Nat.card ((graph O K V).neighborSet x) = Nat.card (ResidueField O) + 1 := by
  induction x using ind with | h L => ?_
  rw [Nat.card_congr (neighborProjectivizationEquiv hV L),
    Projectivization.card_of_finrank_two _ _ ((finrank_residueField_tensorProduct L).trans hV)]

end TauCeti.LatticeClass
