/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# The right action of `P ⧸ N` on the cosets `G ⧸ N`

Let `P` be a subgroup of a group `G` and `N` a normal subgroup of `P`. Right multiplication by an
element `p` of `P` sends a left coset `gN` of `N` in `G` to the left coset `gpN`, because `p`
normalizes `N`, and the result depends only on the class of `p` modulo `N`. So the quotient group
`P ⧸ N` acts on the right of `G ⧸ N`, written here as a left action of `(P ⧸ N)ᵐᵒᵖ`:

`op [p] • [g] = [g * p]`.

This action commutes with the left action of `G` on its cosets, so `G ⧸ N` is a `(G, P ⧸ N)`-biset.
Mathlib's `MulAction.quotient` gives the right action of the normalizer of `N` (as a subgroup of
`Gᵐᵒᵖ`); the action here is its descent to the quotient by `N`, which is the group that acts
faithfully.

The motivating case is a parabolic subgroup `P` of a finite reductive group with unipotent radical
`N` and Levi quotient `P ⧸ N`: the biset `G ⧸ N` is the one whose permutation bimodule defines
Harish-Chandra induction.

## Main definitions

* `Subgroup.instMulActionOpQuotientQuotientMapSubtype`: the right action of `P ⧸ N` on
  `G ⧸ N.map P.subtype`, characterised by `Subgroup.op_mk_smul_mk`.
-/

public section

open MulOpposite

namespace Subgroup

variable {G : Type*} [Group G] {P : Subgroup G} (N : Subgroup P) [hN : N.Normal]

/-- The quotient `P ⧸ N` of a subgroup `P` of `G` by a normal subgroup `N` acts on the right of
the left cosets of `N` in `G`, by `[g] · [p] = [g * p]`. -/
instance instSMulOpQuotientQuotientMapSubtype : SMul (P ⧸ N)ᵐᵒᵖ (G ⧸ N.map P.subtype) where
  smul q x := Quotient.liftOn₂' q.unop x (fun p g ↦ ((g * p : G) : G ⧸ N.map P.subtype))
    fun p g p' g' hp hg ↦ by
      obtain ⟨n, hn, hng⟩ := QuotientGroup.leftRel_apply.mp hg
      refine QuotientGroup.eq.mpr ⟨p⁻¹ * n * p * (p⁻¹ * p'),
        N.mul_mem (hN.conj_mem' n hn p) (QuotientGroup.leftRel_apply.mp hp), ?_⟩
      simp only [coe_subtype, coe_mul, InvMemClass.coe_inv] at hng ⊢
      rw [hng]
      group

variable {N} in
/-- The right action of `P ⧸ N` on `G ⧸ N` is right multiplication by a representative. -/
@[simp]
theorem op_mk_smul_mk (p : P) (g : G) :
    op (p : P ⧸ N) • (g : G ⧸ N.map P.subtype) = ((g * p : G) : G ⧸ N.map P.subtype) :=
  (rfl)

/-- The right action of `P ⧸ N` on the left cosets of `N` in `G`, as an action of the opposite
group: `G ⧸ N` is a right `P ⧸ N`-set. -/
instance instMulActionOpQuotientQuotientMapSubtype :
    MulAction (P ⧸ N)ᵐᵒᵖ (G ⧸ N.map P.subtype) where
  one_smul x := by
    induction x using QuotientGroup.induction_on with
    | H g => simpa using op_mk_smul_mk (N := N) 1 g
  mul_smul a b x := by
    induction a using MulOpposite.rec' with | h a => ?_
    induction b using MulOpposite.rec' with | h b => ?_
    induction a using QuotientGroup.induction_on with | H p => ?_
    induction b using QuotientGroup.induction_on with | H p' => ?_
    induction x using QuotientGroup.induction_on with | H g => ?_
    rw [← op_mul, ← QuotientGroup.mk_mul, op_mk_smul_mk, op_mk_smul_mk, op_mk_smul_mk, coe_mul,
      mul_assoc]

/-- The right action of `P ⧸ N` on `G ⧸ N` commutes with the left action of `G`. -/
instance : SMulCommClass G (P ⧸ N)ᵐᵒᵖ (G ⧸ N.map P.subtype) where
  smul_comm g a x := by
    induction a using MulOpposite.rec' with | h a => ?_
    induction a using QuotientGroup.induction_on with | H p => ?_
    induction x using QuotientGroup.induction_on with | H x => ?_
    simp [MulAction.Quotient.smul_mk, mul_assoc]

end Subgroup
