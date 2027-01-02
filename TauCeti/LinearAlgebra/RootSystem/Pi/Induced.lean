/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.WreathProduct.ChangeTransversal
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.LinearAlgebra.RootSystem.Pi.WreathProduct
import TauCeti.LinearAlgebra.RootSystem.Pi.Automorphism

/-!
# Induced actions on root pairings

Let `U` be a subgroup of finite index of a group `G`, and let `U` act on a root pairing `P` through
`μ : U →* Aut P`. The **induced action** is an action of `G` on the orthogonal sum of copies of `P`
that are indexed by `G ⧸ U`. It depends on a choice of a representative `r t` of each coset `t`.
An element `g` permutes the copies by left translation, and

`(g • x) t = μ (r t⁻¹ * g * r (g⁻¹ • t)) • x (g⁻¹ • t)`.

This is the shape of the absolute root datum of a Weil restriction `Res_{K'/K} G'`. There `G` is the
Galois group of `K`, the subgroup `U` is the Galois group of `K'`, and `G ⧸ U` is the set of
embeddings of `K'` in a separable closure of `K`. The comparison with the root datum of the group
`Res_{K'/K} G'` is `TauCeti.AbsoluteRootData.galoisAction_weilRestriction`.

The dual of the induced action is the induced action of the dual, by the same formula on coweights.

## Main definitions

* `RootPairing.inducedAction μ s`: the induced action for a left transversal `s` of `U`.

## Main results

* `RootPairing.inducedAction_smul_apply`, `RootPairing.indexEquiv_inducedAction` and
  `RootPairing.autFlip_inducedAction_smul`: the action on weights, on roots and on coweights.
* `RootPairing.Base.inducedAction_mem_basedAut_pi`: the induced action of an action that preserves
  a base preserves the base of copies.
* `RootPairing.exists_weylGroup_mul_inducedAction_eq`: actions that agree up to the Weyl group
  induce actions that agree up to the Weyl group.
* `RootPairing.ker_inducedAction`: if the weight space of `P` is nontrivial, the kernel is the
  normal core of the kernel of `μ`.
* `RootPairing.wreathPi_monomialChangeTransversal_mul_inducedAction`: the induced actions for two
  transversals are conjugate.

## References

* T. A. Springer, *Reductive groups*, §3.3.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.3.
-/

public section

open TauCeti Subgroup

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [NeZero (2 : R)] {P : RootPairing ι R M N}
  {G : Type*} [Group G] {U : Subgroup G} [Fintype (G ⧸ U)] [DecidableEq (G ⧸ U)]

/-- **The induced action** of `G` on the orthogonal sum of copies of `P` indexed by `G ⧸ U`, for an
action `μ` of the subgroup `U` on `P` and a left transversal `s` of `U`. -/
noncomputable def inducedAction (μ : U →* P.Aut) (s : U.LeftTransversal) :
    G →* (RootPairing.pi fun _ : G ⧸ U ↦ P).Aut :=
  (Equiv.wreathPi P (G ⧸ U)).comp ((WreathProduct.map μ).comp (U.monomialHom s))

variable (μ : U →* P.Aut) (s : U.LeftTransversal)

/-- The induced action is the action of the wreath product through the monomial homomorphism. -/
theorem inducedAction_apply (g : G) :
    inducedAction μ s g = Equiv.wreathPi P (G ⧸ U) (WreathProduct.map μ (U.monomialHom s g)) :=
  (rfl)

/-- The induced action on weights. -/
@[simp]
theorem inducedAction_smul_apply (g : G) (x : G ⧸ U → M) (t : G ⧸ U) :
    (inducedAction μ s g • x) t = μ ((U.monomialHom s g).left t) • x (g⁻¹ • t) := by
  rw [inducedAction_apply, Equiv.wreathPi_smul, WreathProduct.product_smul, WreathProduct.map_left,
    WreathProduct.map_right, monomialHom_right_inv]

/-- The induced action sends the root `i` of the copy `t` to a root of the copy `g • t`. -/
@[simp]
theorem indexEquiv_inducedAction (g : G) (i : Σ _ : G ⧸ U, ι) :
    (inducedAction μ s g).indexEquiv i =
      ⟨g • i.1, (μ ((U.monomialHom s g).left (g • i.1))).indexEquiv i.2⟩ := by
  simp only [inducedAction_apply, Equiv.indexEquiv_wreathPi, WreathProduct.map_left,
    WreathProduct.map_right, monomialHom_right]

/-- **The dual of the induced action is the induced action of the dual.** On coweights it is given
by the formula `RootPairing.inducedAction_smul_apply` for the dual of `μ`. -/
@[simp↓]
theorem autFlip_inducedAction_smul (g : G) (y : G ⧸ U → N) :
    Equiv.autFlip _ (inducedAction μ s g) • y = inducedAction (dualGaloisAction μ) s g • y := by
  ext t
  rw [inducedAction_apply, Equiv.autFlip_wreathPi_smul, inducedAction_smul_apply,
    WreathProduct.product_smul]
  simp only [WreathProduct.map_left, WreathProduct.map_right, monomialHom_right_inv,
    MulEquiv.coe_toMonoidHom, dualGaloisAction_apply]

variable {μ} in
/-- The action induced from an action that preserves the base `b` preserves the base of the copies
of `b`. -/
theorem Base.inducedAction_mem_basedAut_pi {b : P.Base} (hμ : ∀ u, μ u ∈ b.basedAut) (g : G) :
    inducedAction μ s g ∈ (Base.pi fun _ : G ⧸ U ↦ b).basedAut := by
  rw [inducedAction_apply, Base.wreathPi_mem_basedAut_pi_iff]
  exact fun t ↦ by simpa only [WreathProduct.map_left] using hμ _

variable {μ} in
/-- If two actions of `U` on `P` agree up to the Weyl group of `P`, then the induced actions agree
up to the Weyl group of the orthogonal sum. -/
theorem exists_weylGroup_mul_inducedAction_eq {μ' : U →* P.Aut}
    (h : ∀ u, ∃ w ∈ P.weylGroup, w * μ u = μ' u) (g : G) :
    ∃ w ∈ (RootPairing.pi fun _ : G ⧸ U ↦ P).weylGroup,
      w * inducedAction μ s g = inducedAction μ' s g := by
  choose w hw hwμ using h
  refine ⟨Equiv.piAut _ fun t ↦ w ((U.monomialHom s g).left t),
    piAut_mem_weylGroup_iff.mpr fun t ↦ hw _,
    Equiv.weightHom_injective _ (LinearEquiv.ext fun x ↦ funext fun t ↦ ?_)⟩
  simp only [Equiv.weightHom_apply_eq_smul, mul_smul, Equiv.piAut_smul, inducedAction_smul_apply,
    ← hwμ]

/-- **The kernel of the induced action.** If the weight space of `P` is nontrivial, the kernel of
the induced action is the normal core of the kernel of `μ`. -/
theorem ker_inducedAction [Nontrivial M] :
    (inducedAction μ s).ker = (μ.ker.map U.subtype).normalCore := by
  rw [inducedAction, MonoidHom.ker_comp_of_injective _ _ (Equiv.wreathPi_injective P),
    ker_map_comp_monomialHom]

/-- **Independence of the transversal.** The induced actions for two transversals are conjugate by
an automorphism that acts on each copy of `P` through `μ`. -/
theorem wreathPi_monomialChangeTransversal_mul_inducedAction (s' : U.LeftTransversal) (g : G) :
    Equiv.wreathPi P _ (WreathProduct.map μ (U.monomialChangeTransversal s s')) *
        inducedAction μ s' g =
      inducedAction μ s g *
        Equiv.wreathPi P _ (WreathProduct.map μ (U.monomialChangeTransversal s s')) := by
  simp only [inducedAction_apply, ← map_mul, monomialChangeTransversal_mul_monomialHom]

end RootPairing
