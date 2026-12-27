/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.CosetRepresentation

/-!
# The left action of `P ⧸ N` on the right cosets `N \ G`

Let `P` be a subgroup of a group `G` and `N` a normal subgroup of `P`. Left multiplication by an
element `p` of `P` sends a right coset `N g` of `N` in `G` to the right coset `N p g`, because `p`
normalizes `N`, and the result depends only on the class of `p` modulo `N`. So the quotient group
`P ⧸ N` acts on the left of `N \ G`:

`[p] • N g = N p g`.

This action commutes with the right action of `G` on its right cosets
(`Subgroup.op_smul_quotientRightRel_mk`), so `N \ G` is a `(P ⧸ N, G)`-biset. It is the mirror
image of the right action of `P ⧸ N` on `G ⧸ N` (`Subgroup.op_mk_smul_mk`).

The motivating case is a parabolic subgroup `P` of a finite reductive group with unipotent radical
`N` and Levi quotient `P ⧸ N`: the biset `N \ G` is the one whose permutation bimodule defines
Harish-Chandra restriction.

## Main definitions

* `Subgroup.instMulActionQuotientQuotientRightRelMapSubtype`: the left action of `P ⧸ N` on
  `N \ G`, characterised by `Subgroup.mk_smul_quotientRightRel_mk`.
-/

public section

open MulOpposite QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G] {P : Subgroup G} (N : Subgroup P) [N.Normal]

/-- The left action of `P ⧸ N` on the right cosets `N \ G`, by `[p] • N g = N p g`. -/
instance instMulActionQuotientQuotientRightRelMapSubtype :
    MulAction (P ⧸ N) (Quotient (rightRel (N.map P.subtype))) where
  smul := Quotient.map₂' (fun p g ↦ (p : G) * g) fun p p' hp g g' hg ↦ by
    rw [leftRel_apply] at hp
    obtain ⟨n, hn, hn'⟩ := mem_map.mp (rightRel_apply.mp hg)
    rw [rightRel_apply]
    refine mem_map.mpr ⟨p * (p⁻¹ * p' * n) * p⁻¹,
      ‹N.Normal›.conj_mem _ (mul_mem hp hn) p, ?_⟩
    simp only [subtype_apply] at hn'
    simp [hn', mul_assoc]
  one_smul x := Quotient.inductionOn x fun g ↦ congrArg Quotient.mk'' (one_mul g)
  mul_smul a b x := QuotientGroup.induction_on a fun p ↦ QuotientGroup.induction_on b fun q ↦
    Quotient.inductionOn x fun g ↦ congrArg Quotient.mk'' (mul_assoc (p : G) q g)

variable {N} in
/-- The left action of `P ⧸ N` on `N \ G` is left multiplication by a representative. -/
@[simp]
theorem mk_smul_quotientRightRel_mk (p : P) (g : G) :
    (p : P ⧸ N) • (Quotient.mk'' g : Quotient (rightRel (N.map P.subtype))) =
      Quotient.mk'' (p * g) :=
  (rfl)

/-- The left action of `P ⧸ N` on `N \ G` commutes with the right action of `G`. -/
instance : SMulCommClass (P ⧸ N) Gᵐᵒᵖ (Quotient (rightRel (N.map P.subtype))) where
  smul_comm a g x := QuotientGroup.induction_on a fun p ↦ Quotient.inductionOn x fun y ↦ by
    induction g using MulOpposite.rec' with
    | h g =>
      rw [op_smul_quotientRightRel_mk, mk_smul_quotientRightRel_mk, mk_smul_quotientRightRel_mk,
        op_smul_quotientRightRel_mk, mul_assoc]

end Subgroup
