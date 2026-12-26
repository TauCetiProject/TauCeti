/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.GroupTheory.CrossedCocycle.Cyclic
import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
import TauCeti.GroupTheory.CrossedCocycle.Presented
import TauCeti.GroupTheory.PresentedGroup

/-!
# Crossed cocycles on the discrete tame group

The discrete tame group is the group with generators `τ` and `F` and the relation
`F * τ * F⁻¹ = τ ^ q`. Let it act on a group `H`. The crossed cocycles are the pairs `(x, y)` of
values at `τ` and `F` with `y * F x = N x * τ ^ q y`, where `N x = x * τ x * ⋯ * τ ^ (q - 1) x` is
the twisted norm of length `q`. A gauge transformation is determined by its effect on these pairs.

Let `τ` act trivially, and let `F` act by an automorphism `θ`. Then the crossed cocycles are the
pairs `(x, y)` with `y * θ x = x ^ q * y`. If `H` is commutative, the relation is `θ x = x ^ q`,
with no condition on `y`. For the inversion on the multiplicative group it says that
`x ^ (q + 1) = 1`.

The proof uses the description of the crossed cocycles on a presented group,
`TauCeti.CrossedCocycle.presentedGroupEquiv`.

## Main declarations

* `TauCeti.CrossedCocycle.tameEquivTwistedNorm`: crossed cocycles on the discrete tame group, for an
  arbitrary action.
* `TauCeti.CrossedCocycle.smul_eq_iff_of_baumslagSolitarRelator`: gauge equivalence on the values at
  the two generators.
* `TauCeti.CrossedCocycle.tameEquiv`: the case where `τ` acts trivially.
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
`τ = FreeGroup.of false` and `F = FreeGroup.of true`, if the relator acts trivially. -/
private theorem ofFreeGroup_baumslagSolitarRelator_eq_one_iff {α : FreeGroup Bool →* MulAut H}
    (hα : α (baumslagSolitarRelator (q : ℤ) 1) = 1) (x : Bool → H) :
    (ofFreeGroup x : CrossedCocycle α) (baumslagSolitarRelator (q : ℤ) 1) = 1 ↔
      x true * α (.of true) (x false) =
        (α (.of false) : H →* H).twistedNorm q (x false) * (α (.of false) ^ q) (x true) := by
  have hr : baumslagSolitarRelator (q : ℤ) 1 = FreeGroup.of true * FreeGroup.of false *
      (FreeGroup.of false ^ q * FreeGroup.of true)⁻¹ := by
    have h := lift_baumslagSolitarRelator (q : ℤ) 1 FreeGroup.of
    rw [FreeGroup.lift_of_eq_id, MonoidHom.id_apply, zpow_one, zpow_natCast] at h
    rw [h, mul_inv_rev, mul_assoc _ _ ((FreeGroup.of false ^ q)⁻¹)]
  rw [hr] at hα ⊢
  rw [apply_mul_inv_eq_one_iff _ (by rwa [map_mul, map_inv, mul_inv_eq_one] at hα)]
  simp [apply_mul, apply_pow_eq_twistedNorm]

/-- **Crossed cocycles on the discrete tame group** `PresentedGroup {baumslagSolitarRelator q 1}`.
Let `τ = PresentedGroup.of false` be the inertia generator and `F = PresentedGroup.of true` the
Frobenius element, with the relation `F * τ * F⁻¹ = τ ^ q`. Both act on `H` in an arbitrary way.
The crossed cocycles are the pairs `(x, y)` of values at `τ` and `F` with
`y * α F x = N x * (α τ) ^ q y`, where `N x = x * α τ x * ⋯ * (α τ) ^ (q - 1) x` is the twisted
norm of length `q`. -/
noncomputable def tameEquivTwistedNorm
    (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H) :
    CrossedCocycle α ≃ {z : H × H // z.2 * α (.of true) z.1 =
      (α (.of false) : H →* H).twistedNorm q z.1 * (α (.of false) ^ q) z.2} :=
  presentedGroupEquiv.trans <| (Equiv.boolArrowEquivProd H).subtypeEquiv fun x ↦ by
    have hof (b : Bool) : α.comp (PresentedGroup.mk _) (.of b) = α (.of b) := by
      rw [MonoidHom.comp_apply, PresentedGroup.of_eq_mk_of]
    have hα : α.comp (PresentedGroup.mk _) (baumslagSolitarRelator (q : ℤ) 1) = 1 := by
      rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), _root_.map_one]
    rw [Set.forall_mem_singleton, ofFreeGroup_baumslagSolitarRelator_eq_one_iff hα, hof, hof,
      Equiv.boolArrowEquivProd_apply]

section General

variable {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H}

@[simp]
theorem coe_tameEquivTwistedNorm_apply (c : CrossedCocycle α) :
    (tameEquivTwistedNorm α c : H × H) = (c (.of false), c (.of true)) := by
  simp [tameEquivTwistedNorm]

@[simp]
theorem tameEquivTwistedNorm_symm_apply_of_false (z : {z : H × H // z.2 * α (.of true) z.1 =
      (α (.of false) : H →* H).twistedNorm q z.1 * (α (.of false) ^ q) z.2}) :
    (tameEquivTwistedNorm α).symm z (.of false) = z.val.1 :=
  (congrArg Prod.fst (coe_tameEquivTwistedNorm_apply _)).symm.trans (by rw [Equiv.apply_symm_apply])

@[simp]
theorem tameEquivTwistedNorm_symm_apply_of_true (z : {z : H × H // z.2 * α (.of true) z.1 =
      (α (.of false) : H →* H).twistedNorm q z.1 * (α (.of false) ^ q) z.2}) :
    (tameEquivTwistedNorm α).symm z (.of true) = z.val.2 :=
  (congrArg Prod.snd (coe_tameEquivTwistedNorm_apply _)).symm.trans (by rw [Equiv.apply_symm_apply])

/-- **Gauge equivalence on the discrete tame group.** An element `h` carries the crossed cocycle `c`
to `c'` if and only if it does so for the values at the two generators `τ = PresentedGroup.of false`
and `F = PresentedGroup.of true`. -/
theorem smul_eq_iff_of_baumslagSolitarRelator (h : H) (c c' : CrossedCocycle α) :
    h • c = c' ↔ h * c (.of false) * (α (.of false) h)⁻¹ = c' (.of false) ∧
      h * c (.of true) * (α (.of true) h)⁻¹ = c' (.of true) := by
  rw [← (tameEquivTwistedNorm α).apply_eq_iff_eq, Subtype.ext_iff, coe_tameEquivTwistedNorm_apply,
    coe_tameEquivTwistedNorm_apply, Prod.mk_inj, smul_apply, smul_apply]

end General

/-- **Crossed cocycles on the discrete tame group with trivial action of inertia.** Let
`τ = PresentedGroup.of false` be the inertia generator, `F = PresentedGroup.of true` the Frobenius
element, and `θ = α F`. If `τ` acts trivially, then the crossed cocycles are the pairs `(x, y)` of
values at `τ` and `F` with `y * θ x = x ^ q * y`. -/
noncomputable def tameEquiv {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H}
    (hα : α (.of false) = 1) :
    CrossedCocycle α ≃ {z : H × H // z.2 * α (.of true) z.1 = z.1 ^ q * z.2} :=
  (tameEquivTwistedNorm α).trans <| Equiv.subtypeEquivRight fun z ↦ by
    have hN : (α (.of false) : H →* H).twistedNorm q z.1 = z.1 ^ q := by
      rw [hα]
      exact MonoidHom.map_twistedNorm_eq_pow (MonoidHom.id H) (fun _ ↦ rfl) q z.1
    rw [hN, hα, one_pow, MulAut.one_apply]

@[simp]
theorem coe_tameEquiv_apply {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H}
    (hα : α (.of false) = 1) (c : CrossedCocycle α) :
    (tameEquiv hα c : H × H) = (c (.of false), c (.of true)) := by
  simp [tameEquiv]

@[simp]
theorem tameEquiv_symm_apply_of_false
    {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H}
    (hα : α (.of false) = 1) (z : {z : H × H // z.2 * α (.of true) z.1 = z.1 ^ q * z.2}) :
    (tameEquiv hα).symm z (.of false) = z.val.1 :=
  (congrArg Prod.fst (coe_tameEquiv_apply hα _)).symm.trans (by rw [Equiv.apply_symm_apply])

@[simp]
theorem tameEquiv_symm_apply_of_true
    {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H}
    (hα : α (.of false) = 1) (z : {z : H × H // z.2 * α (.of true) z.1 = z.1 ^ q * z.2}) :
    (tameEquiv hα).symm z (.of true) = z.val.2 :=
  (congrArg Prod.snd (coe_tameEquiv_apply hα _)).symm.trans (by rw [Equiv.apply_symm_apply])

section Comm

variable {H : Type*} [CommGroup H]
  {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H} (hα : α (.of false) = 1)

/-- **Crossed cocycles on the discrete tame group with commutative coefficients.** Let
`τ = PresentedGroup.of false` act trivially, and let `F = PresentedGroup.of true` act by `θ = α F`.
The crossed cocycles are the pairs of an element `x` with `θ x = x ^ q`, the value at `τ`, and an
arbitrary element, the value at `F`. -/
noncomputable def tameEquivOfComm : CrossedCocycle α ≃ {x : H // α (.of true) x = x ^ q} × H :=
  (tameEquiv hα).trans <| (Equiv.subtypeEquivRight fun z ↦ by
    rw [mul_comm (z.1 ^ q), mul_right_inj]).trans Equiv.prodSubtypeFstEquivSubtypeProd

@[simp]
theorem tameEquivOfComm_apply_fst (c : CrossedCocycle α) :
    ((tameEquivOfComm hα c).1 : H) = c (.of false) := by
  simp [tameEquivOfComm, Equiv.prodSubtypeFstEquivSubtypeProd]

@[simp]
theorem tameEquivOfComm_apply_snd (c : CrossedCocycle α) :
    (tameEquivOfComm hα c).2 = c (.of true) := by
  simp [tameEquivOfComm, Equiv.prodSubtypeFstEquivSubtypeProd]

@[simp]
theorem tameEquivOfComm_symm_apply_of_false (z : {x : H // α (.of true) x = x ^ q} × H) :
    (tameEquivOfComm hα).symm z (.of false) = z.1 := by
  rw [← tameEquivOfComm_apply_fst hα, Equiv.apply_symm_apply]

@[simp]
theorem tameEquivOfComm_symm_apply_of_true (z : {x : H // α (.of true) x = x ^ q} × H) :
    (tameEquivOfComm hα).symm z (.of true) = z.2 := by
  rw [← tameEquivOfComm_apply_snd hα, Equiv.apply_symm_apply]

end Comm

end TauCeti.CrossedCocycle
