/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup
public import TauCeti.GroupTheory.CrossedCocycle.Inflation
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Crossed cocycles on a presented group

Let `Γ` be the group with generators indexed by `I` and a set of relators, and let `Γ` act on a
group `H`. A crossed cocycle on the free group on `I` is a family of elements of `H`, its values at
the generators. This file proves that a crossed cocycle on `Γ` is such a family with the property
that the cocycle on the free group has the value one at each relator. So the crossed cocycles on `Γ`
are the solutions of one equation in `H` for each relator. This is the statement for points of the
presentation of the scheme of crossed cocycles.

The main point is that a crossed cocycle with the value one at a set of elements that act trivially
on `H` has the value one on the normal subgroup that they generate
(`TauCeti.CrossedCocycle.forall_mem_normalClosure_iff`).

The file then treats the discrete tame group, with generators `τ` and `F` and the relation `F * τ *
F⁻¹ = τ ^ q`, where `τ` acts trivially and `F` acts by an automorphism `θ`. Here the crossed
cocycles are the pairs `(x, y)` with `y * θ x = x ^ q * y`. If `H` is commutative, the relation is
`θ x = x ^ q`, with no condition on `y`. For the inversion on the multiplicative group it says that
`x ^ (q + 1) = 1`.

## Main declarations

* `TauCeti.CrossedCocycle.presentedGroupEquiv`: crossed cocycles on a presented group.
* `TauCeti.CrossedCocycle.tameEquiv`: crossed cocycles on the discrete tame group.
* `TauCeti.CrossedCocycle.tameEquivOfComm`: the case of a commutative coefficient group.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*, §1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

namespace TauCeti.CrossedCocycle

open GraphOfGroups

section Presented

variable {H : Type*} [Group H] {I : Type*} {rels : Set (FreeGroup I)}

/-- **Crossed cocycles on a presented group.** They are the families of elements of `H` such that
the corresponding cocycle on the free group has the value one at each relator. -/
def presentedGroupEquiv (α : PresentedGroup rels →* MulAut H) :
    CrossedCocycle α ≃ {x : I → H // ∀ r ∈ rels,
      (ofFreeGroup x : CrossedCocycle (α.comp (PresentedGroup.mk rels))) r = 1} :=
  (inflateEquiv (P := Subgroup.normalClosure rels) (α := α.comp (PresentedGroup.mk rels))
    (α' := α) fun _ ↦ rfl).trans
    (freeGroupEquiv.subtypeEquiv fun c ↦ by
      rw [forall_mem_normalClosure_iff c fun r hr ↦ by
        rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, _root_.map_one],
        ofFreeGroup_freeGroupEquiv])

@[simp]
theorem coe_presentedGroupEquiv_apply (α : PresentedGroup rels →* MulAut H) (c : CrossedCocycle α)
    (i : I) : (presentedGroupEquiv α c : I → H) i = c (.of i) :=
  (freeGroupEquiv_apply _ i).trans
    ((congrArg (fun d : CrossedCocycle _ ↦ d (FreeGroup.of i)) (coe_inflateEquiv_apply _ c)).trans
      (inflate_apply _ c (FreeGroup.of i)))

@[simp]
theorem presentedGroupEquiv_symm_apply_of (α : PresentedGroup rels →* MulAut H)
    (x : {x : I → H // ∀ r ∈ rels,
      (ofFreeGroup x : CrossedCocycle (α.comp (PresentedGroup.mk rels))) r = 1}) (i : I) :
    (presentedGroupEquiv α).symm x (.of i) = x.val i := by
  rw [← coe_presentedGroupEquiv_apply, Equiv.apply_symm_apply]

end Presented

section Tame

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
  simp [apply_mul, apply_pow_of_eq_one _ hα, hα]

/-- **Crossed cocycles on the discrete tame group** `PresentedGroup {baumslagSolitarRelator q 1}`.
Let `τ = PresentedGroup.of false` be the inertia generator, `F = PresentedGroup.of true` the
Frobenius element, and `θ = α F`. The relator is `F * τ * F⁻¹ * τ ^ (-q)`. If `τ` acts trivially,
then the crossed cocycles are the pairs `(x, y)` of values at `τ` and `F` with
`y * θ x = x ^ q * y`. -/
def tameEquiv (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H)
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
    (tameEquiv α hα c : H × H) = (c (.of false), c (.of true)) :=
  Prod.ext (coe_presentedGroupEquiv_apply α c false) (coe_presentedGroupEquiv_apply α c true)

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
def tameEquivOfComm : CrossedCocycle α ≃ {x : H // α (.of true) x = x ^ q} × H :=
  (tameEquiv α hα).trans
    { toFun z := (⟨z.val.1, mul_left_cancel (z.property.trans (mul_comm _ _))⟩, z.val.2)
      invFun z := ⟨(z.1, z.2), by rw [z.1.property, mul_comm]⟩
      left_inv _ := rfl
      right_inv _ := rfl }

@[simp]
theorem tameEquivOfComm_apply_fst (c : CrossedCocycle α) :
    ((tameEquivOfComm α hα c).1 : H) = c (.of false) :=
  congrArg Prod.fst (coe_tameEquiv_apply α hα c)

@[simp]
theorem tameEquivOfComm_apply_snd (c : CrossedCocycle α) :
    (tameEquivOfComm α hα c).2 = c (.of true) :=
  congrArg Prod.snd (coe_tameEquiv_apply α hα c)

@[simp]
theorem tameEquivOfComm_symm_apply_of_false (z : {x : H // α (.of true) x = x ^ q} × H) :
    (tameEquivOfComm α hα).symm z (.of false) = z.1 := by
  rw [← tameEquivOfComm_apply_fst α hα, Equiv.apply_symm_apply]

@[simp]
theorem tameEquivOfComm_symm_apply_of_true (z : {x : H // α (.of true) x = x ^ q} × H) :
    (tameEquivOfComm α hα).symm z (.of true) = z.2 := by
  rw [← tameEquivOfComm_apply_snd α hα, Equiv.apply_symm_apply]

end Comm

end Tame

end TauCeti.CrossedCocycle
