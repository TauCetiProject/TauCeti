/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic
import TauCeti.GroupTheory.CrossedCocycle.FreeGroup
import TauCeti.GroupTheory.CrossedCocycle.Presented
import TauCeti.GroupTheory.PresentedGroup

/-!
# Crossed cocycles on the discrete tame group

The discrete tame group is the group with generators `τ` and `F` and the relation
`F * τ * F⁻¹ = τ ^ q`. Let `τ` act trivially on a group `H`, and let `F` act by an automorphism `θ`.
Then the crossed cocycles are the pairs `(x, y)` with `y * θ x = x ^ q * y`. If `H` is commutative,
the relation is `θ x = x ^ q`, with no condition on `y`. For the inversion on the multiplicative
group it says that `x ^ (q + 1) = 1`.

The proof uses the description of the crossed cocycles on a presented group,
`TauCeti.CrossedCocycle.presentedGroupEquiv`.

## Main declarations

* `TauCeti.CrossedCocycle.tameEquiv`: crossed cocycles on the discrete tame group.
* `TauCeti.CrossedCocycle.tameEquivOfComm`: the case of a commutative coefficient group.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*, §1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

namespace TauCeti.CrossedCocycle

open GraphOfGroups

variable {H : Type*} [Group H] {q : ℕ}

/-- The value of a crossed cocycle on the free group at the relator `F * τ * F⁻¹ * τ ^ (-q)`, for
`τ = FreeGroup.of false` with trivial action and `F = FreeGroup.of true`. -/
private theorem ofFreeGroup_baumslagSolitarRelator_eq_one_iff {α : FreeGroup Bool →* MulAut H}
    (hα : α (.of false) = 1) (x : Bool → H) :
    (ofFreeGroup x : CrossedCocycle α) (baumslagSolitarRelator (q : ℤ) 1) = 1 ↔
      x true * α (.of true) (x false) = x false ^ q * x true := by
  have hr : baumslagSolitarRelator (q : ℤ) 1 = FreeGroup.of true * FreeGroup.of false *
      (FreeGroup.of false ^ q * FreeGroup.of true)⁻¹ := by
    have h := lift_baumslagSolitarRelator (q : ℤ) 1 FreeGroup.of
    rw [FreeGroup.lift_of_eq_id, MonoidHom.id_apply, zpow_one, zpow_natCast] at h
    rw [h, mul_inv_rev, mul_assoc _ _ ((FreeGroup.of false ^ q)⁻¹)]
  rw [hr, apply_mul_inv_eq_one_iff _ (by simp [hα])]
  have hpow (k : ℕ) : (ofFreeGroup x : CrossedCocycle α) (.of false ^ k) = x false ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, apply_mul, hα, ih]
  simp [apply_mul, hpow, hα]

/-- **Crossed cocycles on the discrete tame group** `PresentedGroup {baumslagSolitarRelator q 1}`.
Let `τ = PresentedGroup.of false` be the inertia generator, `F = PresentedGroup.of true` the
Frobenius element, and `θ = α F`. The relator is `F * τ * F⁻¹ * τ ^ (-q)`. If `τ` acts trivially,
then the crossed cocycles are the pairs `(x, y)` of values at `τ` and `F` with
`y * θ x = x ^ q * y`. -/
noncomputable def tameEquiv (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H)
    (hα : α (.of false) = 1) :
    CrossedCocycle α ≃ {z : H × H // z.2 * α (.of true) z.1 = z.1 ^ q * z.2} :=
  (presentedGroupEquiv α).trans <| (Equiv.boolArrowEquivProd H).subtypeEquiv fun x ↦ by
    have hof (b : Bool) : α.comp (PresentedGroup.mk _) (.of b) = α (.of b) := by
      rw [MonoidHom.comp_apply, PresentedGroup.of_eq_mk_of]
    rw [Set.forall_mem_singleton,
      ofFreeGroup_baumslagSolitarRelator_eq_one_iff ((hof false).trans hα), hof,
      Equiv.boolArrowEquivProd_apply]

@[simp]
theorem coe_tameEquiv_apply (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H)
    (hα : α (.of false) = 1) (c : CrossedCocycle α) :
    (tameEquiv α hα c : H × H) = (c (.of false), c (.of true)) := by
  simp [tameEquiv]

@[simp]
theorem tameEquiv_symm_apply_of_false
    (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H)
    (hα : α (.of false) = 1) (z : {z : H × H // z.2 * α (.of true) z.1 = z.1 ^ q * z.2}) :
    (tameEquiv α hα).symm z (.of false) = z.val.1 :=
  (congrArg Prod.fst (coe_tameEquiv_apply α hα _)).symm.trans (by rw [Equiv.apply_symm_apply])

@[simp]
theorem tameEquiv_symm_apply_of_true
    (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H)
    (hα : α (.of false) = 1) (z : {z : H × H // z.2 * α (.of true) z.1 = z.1 ^ q * z.2}) :
    (tameEquiv α hα).symm z (.of true) = z.val.2 :=
  (congrArg Prod.snd (coe_tameEquiv_apply α hα _)).symm.trans (by rw [Equiv.apply_symm_apply])

section Comm

variable {H : Type*} [CommGroup H]
  (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H) (hα : α (.of false) = 1)

/-- **Crossed cocycles on the discrete tame group with commutative coefficients.** Let
`τ = PresentedGroup.of false` act trivially, and let `F = PresentedGroup.of true` act by `θ = α F`.
The crossed cocycles are the pairs of an element `x` with `θ x = x ^ q`, the value at `τ`, and an
arbitrary element, the value at `F`. -/
noncomputable def tameEquivOfComm : CrossedCocycle α ≃ {x : H // α (.of true) x = x ^ q} × H :=
  (tameEquiv α hα).trans <| (Equiv.subtypeEquivRight fun z ↦ by
    rw [mul_comm (z.1 ^ q), mul_right_inj]).trans Equiv.prodSubtypeFstEquivSubtypeProd

@[simp]
theorem tameEquivOfComm_apply_fst (c : CrossedCocycle α) :
    ((tameEquivOfComm α hα c).1 : H) = c (.of false) := by
  simp [tameEquivOfComm, Equiv.prodSubtypeFstEquivSubtypeProd]

@[simp]
theorem tameEquivOfComm_apply_snd (c : CrossedCocycle α) :
    (tameEquivOfComm α hα c).2 = c (.of true) := by
  simp [tameEquivOfComm, Equiv.prodSubtypeFstEquivSubtypeProd]

@[simp]
theorem tameEquivOfComm_symm_apply_of_false (z : {x : H // α (.of true) x = x ^ q} × H) :
    (tameEquivOfComm α hα).symm z (.of false) = z.1 := by
  rw [← tameEquivOfComm_apply_fst α hα, Equiv.apply_symm_apply]

@[simp]
theorem tameEquivOfComm_symm_apply_of_true (z : {x : H // α (.of true) x = x ^ q} × H) :
    (tameEquivOfComm α hα).symm z (.of true) = z.2 := by
  rw [← tameEquivOfComm_apply_snd α hα, Equiv.apply_symm_apply]

end Comm

end TauCeti.CrossedCocycle
