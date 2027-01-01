/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
public import TauCeti.LinearAlgebra.RootSystem.Pi.Automorphism
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# The dual of an orthogonal sum of based root pairings

The dual of an orthogonal sum `⨁ k, P k` of root pairings is the orthogonal sum of the duals. The
two are equal (`RootPairing.flip_pi`), but not by definition, so a base or an automorphism of one
is not one of the other. This file records the comparison as an equivalence of root pairings,
`RootPairing.Equiv.piFlip`, which is the identity on weights, on coweights and on indices. It
matches the bases, and it carries the dual of an action through based automorphisms of the factors
to the action given by the duals.

For based root data of reductive groups, this is the compatibility of the dual based root datum,
with its Galois action, with finite products of groups.

## Main definitions

* `RootPairing.Equiv.piFlip`: the comparison of the orthogonal sum of the duals with the dual of the
  orthogonal sum.
* `RootPairing.Base.piBasedAut`: the action of the based automorphisms of the factors on the
  orthogonal sum.
* `RootPairing.Equiv.dualPi`: the dual of a root pairing that is equivalent to an orthogonal sum, as
  the orthogonal sum of the duals.

## Main results

* `RootPairing.Base.map_piFlip_pi_flip`: the comparison matches the bases.
* `RootPairing.Base.coe_dualGaloisAction_piBasedAut_comp_pi`: the comparison is equivariant.

## References

* A. Borel, *Automorphic L-functions*, §2.
* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §6.
-/

public section
noncomputable section

namespace RootPairing

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R] [NeZero (2 : R)]
  {ι M N : κ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
  [∀ k, AddCommGroup (N k)] [∀ k, Module R (N k)]

section

variable (P : ∀ k, RootPairing (ι k) R (M k) (N k))

/-- **The dual of an orthogonal sum is the orthogonal sum of the duals**, as an equivalence which is
the identity on weights, coweights and indices. -/
def Equiv.piFlip : (RootPairing.pi fun k ↦ (P k).flip).Equiv (RootPairing.pi P).flip :=
  .ofWeightEquiv _ _ (.refl R _) (.refl _) (fun i ↦ by simp) (fun i x ↦ by simp)

@[simp]
theorem Equiv.weightEquiv_piFlip : (piFlip P).weightEquiv = .refl R (∀ k, N k) :=
  weightEquiv_ofWeightEquiv ..

@[simp]
theorem Equiv.indexEquiv_piFlip : (piFlip P).indexEquiv = .refl (Σ k, ι k) :=
  indexEquiv_ofWeightEquiv ..

@[simp]
theorem Equiv.coweightEquiv_piFlip : (piFlip P).coweightEquiv = .refl R (∀ k, M k) := by
  refine LinearEquiv.ext fun x ↦ (RootPairing.pi fun k ↦ (P k).flip).flip.toPerfPair.injective
    (LinearMap.ext fun y ↦ ?_)
  have h := (piFlip P).toLinearMap_weightEquiv y x
  simp only [weightEquiv_piFlip, LinearEquiv.refl_apply, toLinearMap_pi_apply, flip_pi] at h
  simpa using h.symm

/-- The equivalence of the dual of an orthogonal sum with the orthogonal sum of the duals
intertwines the duals of automorphisms of the factors. -/
theorem Equiv.autCongr_piFlip_piAut (f : ∀ k, (P k).Aut) :
    (piFlip P).autCongr (piAut _ fun k ↦ autFlip (P k) (f k)) =
      autFlip (RootPairing.pi P) (piAut P f) := by
  refine weightHom_injective _ (LinearEquiv.ext fun y ↦ ?_)
  have h := (piFlip P).autCongr_smul (piAut _ fun k ↦ autFlip (P k) (f k)) y
  simp only [weightEquiv_piFlip, LinearEquiv.refl_apply] at h
  rw [weightHom_apply_eq_smul, weightHom_apply_eq_smul, h, piAut_smul, autFlip_piAut_smul]

end

namespace Base

variable {P : ∀ k, RootPairing (ι k) R (M k) (N k)} (b : ∀ k, (P k).Base)

/-- The dual base of an orthogonal sum consists of the dual bases of the factors. -/
@[simp]
theorem map_piFlip_pi_flip :
    (Base.pi fun k ↦ (b k).flip).map (Equiv.piFlip P) = (Base.pi b).flip := by
  classical
  exact Base.ext (by ext i; simp)

/-- **The based automorphisms of the factors act on the orthogonal sum** by based automorphisms. -/
def piBasedAut : (∀ k, (b k).basedAut) →* (Base.pi b).basedAut :=
  ((Equiv.piAut P).comp (MonoidHom.piMap fun k ↦ (b k).basedAut.subtype)).codRestrict _
    fun f ↦ piAut_mem_basedAut_iff.2 fun k ↦ (f k).property

@[simp]
theorem coe_piBasedAut_apply (f : ∀ k, (b k).basedAut) :
    (piBasedAut b f : (RootPairing.pi P).Aut) = Equiv.piAut P fun k ↦ (f k : (P k).Aut) :=
  congrArg Subtype.val (MonoidHom.codRestrict_apply _ _ _ f)

/-- The product of the groups of based automorphisms of the factors acts faithfully on the
orthogonal sum. -/
theorem piBasedAut_injective : Function.Injective (piBasedAut b) := fun f g h ↦
  funext fun k ↦ Subtype.ext <| congrFun (Equiv.piAut_injective P <|
    (coe_piBasedAut_apply b f).symm.trans ((congrArg Subtype.val h).trans
      (coe_piBasedAut_apply b g))) k

/-- **The dual of an action on an orthogonal sum** is the sum of the duals. -/
theorem coe_dualGaloisAction_piBasedAut_comp_pi {Γ : Type*} [Monoid Γ]
    (a : ∀ k, Γ →* (b k).basedAut) (γ : Γ) :
    ((Base.pi b).dualGaloisAction ((piBasedAut b).comp (MonoidHom.pi a)) γ :
        (RootPairing.pi P).flip.Aut) =
      (Equiv.piFlip P).autCongr
        ((piBasedAut fun k ↦ (b k).flip).comp
          (MonoidHom.pi fun k ↦ (b k).dualGaloisAction (a k)) γ) := by
  simp only [dualGaloisAction_apply, coe_basedAutFlip_apply, MonoidHom.comp_apply,
    coe_piBasedAut_apply, MonoidHom.pi_apply, Equiv.autCongr_piFlip_piAut]

end Base

/-! ### Root pairings equivalent to an orthogonal sum -/

section Congr

variable {P : ∀ k, RootPairing (ι k) R (M k) (N k)} {ι' M' N' : Type*} [AddCommGroup M']
  [Module R M'] [AddCommGroup N'] [Module R N'] {Q : RootPairing ι' R M' N'}
  (g : (RootPairing.pi P).Equiv Q)

/-- **The dual of a root pairing equivalent to an orthogonal sum.** An equivalence `g` of the
orthogonal sum of the `P k` with `Q` gives an equivalence of the orthogonal sum of the duals of the
`P k` with the dual of `Q`. On weights, which are the coweights of the `P k` and of `Q`, it is the
inverse of the map of coweights of `g`. -/
def Equiv.dualPi : (RootPairing.pi fun k ↦ (P k).flip).Equiv Q.flip :=
  (Equiv.symm _ _ g.flip).comp (piFlip P)

@[simp]
theorem Equiv.weightEquiv_dualPi : g.dualPi.weightEquiv = g.coweightEquiv.symm := by
  rw [dualPi, weightEquiv_comp, weightEquiv_symm, weightEquiv_flip, weightEquiv_piFlip]
  exact LinearEquiv.refl_trans _

/-- If `g` matches the sum of the bases `b k` with the base `c`, then `g.dualPi` matches the sum of
the dual bases with the dual of `c`. -/
theorem Base.map_dualPi {b : ∀ k, (P k).Base} {c : Q.Base} (h : (Base.pi b).map g = c) :
    (Base.pi fun k ↦ (b k).flip).map g.dualPi = c.flip := by
  classical
  rw [← h, flip_map, ← map_piFlip_pi_flip]
  ext i
  simp [Equiv.dualPi]

/-- If `g` carries the action given by the actions `a k` on the factors to the action `a'`, then
`g.dualPi` carries the action given by the duals of the `a k` to the dual of `a'`. -/
theorem Base.coe_dualGaloisAction_of_dualPi {b : ∀ k, (P k).Base} {c : Q.Base} {Γ : Type*}
    [Monoid Γ] {a : ∀ k, Γ →* (b k).basedAut} {a' : Γ →* c.basedAut} {γ : Γ}
    (h : (a' γ : Q.Aut) = g.autCongr ((piBasedAut b).comp (MonoidHom.pi a) γ)) :
    (c.dualGaloisAction a' γ : Q.flip.Aut) =
      g.dualPi.autCongr ((piBasedAut fun k ↦ (b k).flip).comp
        (MonoidHom.pi fun k ↦ (b k).dualGaloisAction (a k)) γ) := by
  rw [coe_dualGaloisAction_of_autCongr _ _ g h, coe_dualGaloisAction_piBasedAut_comp_pi,
    Equiv.dualPi, Equiv.autCongr_comp, MulEquiv.trans_apply]

end Congr

end RootPairing
