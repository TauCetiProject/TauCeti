/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.TransferInstance
public import TauCeti.GroupTheory.GroupAction.Quotient.RightAction

/-!
# The left action of `P ⧸ N` on the right cosets `N \ G`

Let `P` be a subgroup of a group `G` and `N` a normal subgroup of `P`. Left multiplication by an
element `p` of `P` sends a right coset `N g` of `N` in `G` to the right coset `N p g`, because `p`
normalizes `N`, and the result depends only on the class of `p` modulo `N`. So the quotient group
`P ⧸ N` acts on the left of `N \ G`:

`[p] • N g = N p g`.

This action commutes with the right action of `G` on its right cosets
(`Subgroup.op_smul_quotientRightRel_mk`), so `N \ G` is a `(P ⧸ N, G)`-biset. It is the mirror
image of the right action of `P ⧸ N` on `G ⧸ N` (`Subgroup.op_mk_smul_mk`), and is defined by
transporting that action along the bijection `N g ↦ g⁻¹ N` from `N \ G` to `G ⧸ N`
(`QuotientGroup.quotientRightRelEquivQuotientLeftRel`), which turns left multiplication by `p` into
right multiplication by `p⁻¹`.

The motivating case is a parabolic subgroup `P` of a finite reductive group with unipotent radical
`N` and Levi quotient `P ⧸ N`: when the order of `N` is invertible in the coefficient ring,
tensoring with the permutation bimodule of the biset `N \ G` is Harish-Chandra restriction.

## Main definitions

* `Subgroup.instMulActionQuotientQuotientRightRelMapSubtype`: the left action of `P ⧸ N` on
  `N \ G`, characterised by `Subgroup.mk_smul_quotientRightRel_mk`.

## Main statements

* `TauCeti.smul_quotientRightRel_mk_of_smul_mk_one`: an operator on `H \ G` commuting with the right
  action of `G` and sending the base coset `H` to `H a` is left multiplication by `a`.
-/

public section

open MulOpposite QuotientGroup

/-- If an operator `m` on the right cosets `H \ G` commuting with the right action of `G` moves the
base coset `H` to `H a`, then it acts on every right coset as left multiplication by `a`. -/
theorem TauCeti.smul_quotientRightRel_mk_of_smul_mk_one {G M : Type*} [Group G] {H : Subgroup G}
    [SMul M (Quotient (rightRel H))] [SMulCommClass M Gᵐᵒᵖ (Quotient (rightRel H))] {m : M} {a : G}
    (h : m • (Quotient.mk'' 1 : Quotient (rightRel H)) = Quotient.mk'' a) (g : G) :
    m • (Quotient.mk'' g : Quotient (rightRel H)) = Quotient.mk'' (a * g) := by
  rw [← Subgroup.op_smul_quotientRightRel_mk, ← h, ← smul_comm,
    Subgroup.op_smul_quotientRightRel_mk, one_mul]

namespace Subgroup

variable {G : Type*} [Group G] {P : Subgroup G} (N : Subgroup P) [N.Normal]

/-- The left action of `P ⧸ N` on the right cosets `N \ G`, by `[p] • N g = N p g`. It is the
transport of the right action of `P ⧸ N` on `G ⧸ N`, turned into a left action by inversion, along
the bijection `N g ↦ g⁻¹ N`. -/
noncomputable instance instMulActionQuotientQuotientRightRelMapSubtype :
    MulAction (P ⧸ N) (Quotient (rightRel (N.map P.subtype))) :=
  letI : MulAction (P ⧸ N) (G ⧸ N.map P.subtype) :=
    MulAction.compHom _ (MulEquiv.inv' (P ⧸ N)).toMonoidHom
  (quotientRightRelEquivQuotientLeftRel (N.map P.subtype)).mulAction (P ⧸ N)

variable {N}

/-- Under `QuotientGroup.quotientRightRelEquivQuotientLeftRel` (`N g ↦ g⁻¹ N`), the left action of
`a : P ⧸ N` on `N \ G` corresponds to the right action of `a⁻¹` on `G ⧸ N`. -/
theorem quotientRightRelEquivQuotientLeftRel_smul (a : P ⧸ N)
    (x : Quotient (rightRel (N.map P.subtype))) :
    quotientRightRelEquivQuotientLeftRel (N.map P.subtype) (a • x) =
      op a⁻¹ • quotientRightRelEquivQuotientLeftRel (N.map P.subtype) x :=
  -- By definition, `a • x` is the preimage of the right-hand side under the bijection.
  Equiv.apply_symm_apply _ _

/-- The left action of `P ⧸ N` on `N \ G` is left multiplication by a representative. -/
@[simp]
theorem mk_smul_quotientRightRel_mk (p : P) (g : G) :
    (p : P ⧸ N) • (Quotient.mk'' g : Quotient (rightRel (N.map P.subtype))) =
      Quotient.mk'' (p * g) := by
  apply (quotientRightRelEquivQuotientLeftRel (N.map P.subtype)).injective
  rw [quotientRightRelEquivQuotientLeftRel_smul, quotientRightRelEquivQuotientLeftRel_mk,
    quotientRightRelEquivQuotientLeftRel_mk, ← QuotientGroup.mk_inv, op_mk_smul_mk, mul_inv_rev,
    InvMemClass.coe_inv]

/-- The left action of `P ⧸ N` on `N \ G` commutes with the right action of `G`. -/
instance : SMulCommClass (P ⧸ N) Gᵐᵒᵖ (Quotient (rightRel (N.map P.subtype))) where
  smul_comm a g x := (quotientRightRelEquivQuotientLeftRel (N.map P.subtype)).injective <| by
    induction g using MulOpposite.rec' with
    | h g =>
      rw [quotientRightRelEquivQuotientLeftRel_smul, op_smul_eq_rightCosetPerm,
        op_smul_eq_rightCosetPerm, quotientRightRelEquivQuotientLeftRel_rightCosetPerm,
        quotientRightRelEquivQuotientLeftRel_rightCosetPerm,
        quotientRightRelEquivQuotientLeftRel_smul, smul_comm g⁻¹]

end Subgroup
