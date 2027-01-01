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
the twisted norm of length `q`. Gauge equivalence on the two generators is the general statement
`TauCeti.CrossedCocycle.smul_eq_iff_forall_presentedGroup_of`.

Let `τ` act trivially, and let `F` act by an automorphism `θ`. Then the crossed cocycles are the
pairs `(x, y)` with `y * θ x = x ^ q * y`. If `H` is commutative, the relation is `θ x = x ^ q`,
with no condition on `y`. For the inversion on the multiplicative group it says that
`x ^ (q + 1) = 1`.

Fargues and Scholze use the geometric Frobenius `σ = F⁻¹` instead of the arithmetic Frobenius `F`.
The relation is then `σ⁻¹ * τ * σ = τ ^ q`. In terms of the values `x` at `τ` and `z` at `σ`, and of
the action of `σ`, the crossed cocycles are the pairs with `x * τ z = z * σ (N x)`. If `τ` acts
trivially, the condition is `x * z = z * (σ x) ^ q`.

The proof uses the description of the crossed cocycles on a presented group,
`TauCeti.CrossedCocycle.presentedGroupEquiv`.

## Main declarations

* `TauCeti.CrossedCocycle.tameEquivTwistedNorm`: crossed cocycles on the discrete tame group, for an
  arbitrary action.
* `TauCeti.CrossedCocycle.tameEquiv`: the case where `τ` acts trivially.
* `TauCeti.CrossedCocycle.tameEquivOfComm`: the case of a commutative coefficient group.
* `TauCeti.CrossedCocycle.tameEquivTwistedNormGeometric` and
  `TauCeti.CrossedCocycle.tameEquivGeometric`: the same for the values at `τ` and at the geometric
  Frobenius.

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
    {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H} :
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
    (tameEquivTwistedNorm (α := α) c : H × H) = (c (.of false), c (.of true)) := by
  simp [tameEquivTwistedNorm]

@[simp]
theorem tameEquivTwistedNorm_symm_apply_of_false (z : {z : H × H // z.2 * α (.of true) z.1 =
      (α (.of false) : H →* H).twistedNorm q z.1 * (α (.of false) ^ q) z.2}) :
    (tameEquivTwistedNorm (α := α)).symm z (.of false) = z.val.1 :=
  (congrArg Prod.fst (coe_tameEquivTwistedNorm_apply _)).symm.trans (by rw [Equiv.apply_symm_apply])

@[simp]
theorem tameEquivTwistedNorm_symm_apply_of_true (z : {z : H × H // z.2 * α (.of true) z.1 =
      (α (.of false) : H →* H).twistedNorm q z.1 * (α (.of false) ^ q) z.2}) :
    (tameEquivTwistedNorm (α := α)).symm z (.of true) = z.val.2 :=
  (congrArg Prod.snd (coe_tameEquivTwistedNorm_apply _)).symm.trans (by rw [Equiv.apply_symm_apply])

end General

/-- **Crossed cocycles on the discrete tame group with trivial action of inertia.** Let
`τ = PresentedGroup.of false` be the inertia generator, `F = PresentedGroup.of true` the Frobenius
element, and `θ = α F`. If `τ` acts trivially, then the crossed cocycles are the pairs `(x, y)` of
values at `τ` and `F` with `y * θ x = x ^ q * y`. -/
noncomputable def tameEquiv {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H}
    (hα : α (.of false) = 1) :
    CrossedCocycle α ≃ {z : H × H // z.2 * α (.of true) z.1 = z.1 ^ q * z.2} :=
  (tameEquivTwistedNorm (α := α)).trans <| Equiv.subtypeEquivRight fun z ↦ by
    have hN := (α (.of false) : H →* H).twistedNorm_eq_pow_of_apply_eq_self (δ := z.1)
      (by simp [hα]) q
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

/-! ### The geometric Frobenius -/

section GeometricFrobenius

variable {α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H}

/-- The equation of a crossed cocycle on the tame group, for the values `x` at `τ` and `y` at `F`,
is equivalent to the equation for `x` and the value `F⁻¹ y⁻¹` at `F⁻¹`. Here `t` and `θ` are the
actions of `τ` and `F`. -/
private theorem mul_apply_eq_iff_of_mul_mul_inv_eq {t θ : MulAut H} (h : θ * t * θ⁻¹ = t ^ q)
    (x y n : H) :
    y * θ x = n * (t ^ q) y ↔ x * t (θ⁻¹ y⁻¹) = θ⁻¹ y⁻¹ * θ⁻¹ n := by
  rw [← h, ← θ.injective.eq_iff (b := θ⁻¹ y⁻¹ * θ⁻¹ n)]
  simp only [map_mul, map_inv, MulAut.mul_apply, MulAut.apply_inv_self]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]

/-- **Crossed cocycles on the discrete tame group in terms of the geometric Frobenius.** Let
`σ = F⁻¹` be the inverse of the Frobenius generator `F = PresentedGroup.of true`, so that
`σ⁻¹ * τ * σ = τ ^ q` for the inertia generator `τ = PresentedGroup.of false`. The crossed cocycles
are the pairs `(x, z)` of values at `τ` and `σ` with `x * α τ z = z * α σ (N x)`, where
`N x = x * α τ x * ⋯ * (α τ) ^ (q - 1) x` is the twisted norm of length `q`. -/
noncomputable def tameEquivTwistedNormGeometric :
    CrossedCocycle α ≃ {p : H × H // p.1 * α (.of false) p.2 =
      p.2 * α (.of true)⁻¹ ((α (.of false) : H →* H).twistedNorm q p.1)} :=
  (tameEquivTwistedNorm (α := α)).trans <|
    ((Equiv.refl H).prodCongr
      ((Equiv.inv H).trans (α (.of true)).symm.toEquiv)).subtypeEquiv fun p ↦ by
    have hα : α (.of true) * α (.of false) * (α (.of true))⁻¹ = α (.of false) ^ q := by
      have h := baumslagSolitarRelator_relation (q : ℤ) 1
      rw [zpow_one, zpow_natCast] at h
      rw [← map_inv, ← map_mul, ← map_mul, h, map_pow]
    simpa [← MulAut.inv_def] using mul_apply_eq_iff_of_mul_mul_inv_eq hα p.1 p.2 _

@[simp]
theorem coe_tameEquivTwistedNormGeometric_apply (c : CrossedCocycle α) :
    (tameEquivTwistedNormGeometric c : H × H) = (c (.of false), c (.of true)⁻¹) := by
  simp [tameEquivTwistedNormGeometric, apply_inv]

@[simp]
theorem tameEquivTwistedNormGeometric_symm_apply_of_false
    (p : {p : H × H // p.1 * α (.of false) p.2 =
      p.2 * α (.of true)⁻¹ ((α (.of false) : H →* H).twistedNorm q p.1)}) :
    (tameEquivTwistedNormGeometric (α := α)).symm p (.of false) = p.val.1 := by
  simp [tameEquivTwistedNormGeometric]

/-- The value at the Frobenius generator `F` of the crossed cocycle with value `z` at `F⁻¹`. -/
@[simp]
theorem tameEquivTwistedNormGeometric_symm_apply_of_true
    (p : {p : H × H // p.1 * α (.of false) p.2 =
      p.2 * α (.of true)⁻¹ ((α (.of false) : H →* H).twistedNorm q p.1)}) :
    (tameEquivTwistedNormGeometric (α := α)).symm p (.of true) = α (.of true) p.val.2⁻¹ := by
  simp [tameEquivTwistedNormGeometric]

/-- **Crossed cocycles in terms of the geometric Frobenius, with trivial action of inertia.** Let
`σ = F⁻¹` be the inverse of the Frobenius generator `F = PresentedGroup.of true`. If
`τ = PresentedGroup.of false` acts trivially, then the crossed cocycles are the pairs `(x, z)` of
values at `τ` and `σ` with `x * z = z * (α σ x) ^ q`. -/
noncomputable def tameEquivGeometric (hα : α (.of false) = 1) :
    CrossedCocycle α ≃ {p : H × H // p.1 * p.2 = p.2 * α (.of true)⁻¹ p.1 ^ q} :=
  (tameEquivTwistedNormGeometric (α := α)).trans <| Equiv.subtypeEquivRight fun p ↦ by
    have hN := (α (.of false) : H →* H).twistedNorm_eq_pow_of_apply_eq_self (δ := p.1)
      (by simp [hα]) q
    rw [hN, hα, MulAut.one_apply, map_pow]

@[simp]
theorem coe_tameEquivGeometric_apply (hα : α (.of false) = 1) (c : CrossedCocycle α) :
    (tameEquivGeometric hα c : H × H) = (c (.of false), c (.of true)⁻¹) :=
  coe_tameEquivTwistedNormGeometric_apply c

@[simp]
theorem tameEquivGeometric_symm_apply_of_false (hα : α (.of false) = 1)
    (p : {p : H × H // p.1 * p.2 = p.2 * α (.of true)⁻¹ p.1 ^ q}) :
    (tameEquivGeometric hα).symm p (.of false) = p.val.1 := by
  simp [tameEquivGeometric]

@[simp]
theorem tameEquivGeometric_symm_apply_of_true (hα : α (.of false) = 1)
    (p : {p : H × H // p.1 * p.2 = p.2 * α (.of true)⁻¹ p.1 ^ q}) :
    (tameEquivGeometric hα).symm p (.of true) = α (.of true) p.val.2⁻¹ := by
  simp [tameEquivGeometric]

end GeometricFrobenius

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
