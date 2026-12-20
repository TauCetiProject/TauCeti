/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.GroupTheory.GroupExtension.Quotient.Basic

/-!
# The quotient action on an abelian normal subgroup

If `N` is abelian and normal in `G`, conjugation on `N` factors through `G ⧸ N`.
`Subgroup.quotientConjugationAction` supplies this action explicitly, rather than as a global
instance. The quotient extension induces precisely this action, so its normalized sections
have factor sets with coefficients in this conjugation module.

`Subgroup.conjugationActionOf` is the action of a monoid `Γ` through a homomorphism `Γ →* G ⧸ N`.

The construction descends Mathlib's `MulAut.conjNormal` along the quotient homomorphism.
-/

public section

namespace Subgroup

open scoped IsMulCommutative

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

/-- Conjugation on an abelian normal subgroup, viewed as an action of the quotient group.
Use `letI := N.quotientConjugationAction` to install the action locally. -/
@[instance_reducible]
def quotientConjugationAction : MulDistribMulAction (G ⧸ N) N :=
  MulDistribMulAction.compHom N (QuotientGroup.lift N MulAut.conjNormal fun g hg => by
    refine MonoidHom.mem_ker.mpr ?_
    apply MulEquiv.ext
    intro n
    rw [← Subtype.coe_mk g hg, MulAut.conjNormal_val]
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [mul_comm _ n, mul_inv_cancel_right])

attribute [local instance] quotientConjugationAction

/-- A coset acts on `N` by conjugation by any representative. -/
@[simp]
theorem quotientConjugationAction_mk_smul (g : G) (n : N) :
    (g : G ⧸ N) • n = MulAut.conjNormal g n :=
  congrArg (fun f : MulAut N => f n) (QuotientGroup.lift_mk N _ g)

/-- The quotient extension induces the quotient conjugation action on its kernel. -/
theorem quotientExtension_inducesAction :
    GroupExtension.InducesAction N.quotientExtension := by
  rw [GroupExtension.inducesAction_iff]
  intro g n
  apply Subtype.ext
  have h := GroupExtension.inl_conjAct_comm N.quotientExtension (e := g) (n := n)
  simpa only [quotientExtension_inl, quotientExtension_rightHom, subtype_apply,
    QuotientGroup.mk'_apply, quotientConjugationAction_mk_smul, MulAut.conjNormal_apply] using h

/-- The action of `Γ` on an abelian normal subgroup `N` of `G` through `q : Γ →* G ⧸ N` and
conjugation. Use `letI := N.conjugationActionOf q` to install it locally. -/
@[instance_reducible]
def conjugationActionOf {Γ : Type*} [Monoid Γ] (q : Γ →* G ⧸ N) : MulDistribMulAction Γ N :=
  MulDistribMulAction.compHom N q

/-- If `g` represents `q γ`, then `γ` acts on `N` by conjugation with `g`. -/
theorem conjugationActionOf_smul {Γ : Type*} [Monoid Γ] (q : Γ →* G ⧸ N) {γ : Γ} {g : G}
    (h : q γ = g) (n : N) :
    (letI := N.conjugationActionOf q; γ • n) = MulAut.conjNormal g n := by
  rw [← quotientConjugationAction_mk_smul, ← h]
  -- The action of `γ` is the action of `q γ`, by the definition of `MulDistribMulAction.compHom`.
  rfl

/-- The pullback of the quotient extension along `q : Γ →* G ⧸ N` induces the action of `Γ` on `N`
through `q` and conjugation. -/
theorem inducesAction_pullback_quotientExtension {Γ : Type*} [Group Γ] (q : Γ →* G ⧸ N) :
    letI := N.conjugationActionOf q
    (N.quotientExtension.pullback q).InducesAction :=
  N.quotientExtension_inducesAction.pullback q

end Subgroup
