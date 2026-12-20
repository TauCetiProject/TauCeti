/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup
public import TauCeti.GroupTheory.CrossedCocycle.Inflation
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic

/-!
# Crossed cocycles on a presented group

Let `Γ` be the group with generators indexed by `I` and a set of relators, and let `Γ` act on a
group `H`. A crossed cocycle on the free group on `I` is a family of elements of `H`, its values at
the generators. This file proves that a crossed cocycle on `Γ` is such a family with the property
that the cocycle on the free group has the value one at each relator. So the crossed cocycles on `Γ`
are the solutions of one equation in `H` for each relator. This is the statement for points of the
presentation of the scheme of crossed cocycles.

The main point is that a crossed cocycle with the value one at a set of elements that act trivially
on `H` has the value one on the normal subgroup that they generate.

The file then treats the tame group with the relation `F * τ * F⁻¹ = τ ^ q`, where `τ` acts
trivially and `F` acts by an automorphism `θ`. Here the crossed cocycles are the pairs `(x, y)` with
`y * θ x = x ^ q * y`. If `H` is commutative, the relation is `θ x = x ^ q`, with no condition on
`y`. For the inversion on the multiplicative group it says that `x ^ (q + 1) = 1`.

## Main declarations

* `TauCeti.CrossedCocycle.forall_mem_normalClosure_iff`: a cocycle is trivial on a normal closure if
  it is trivial on the generating set.
* `TauCeti.CrossedCocycle.presentedGroupEquiv`: crossed cocycles on a presented group.
* `TauCeti.CrossedCocycle.tameEquiv`: crossed cocycles on the tame group.
* `TauCeti.CrossedCocycle.tameEquivOfComm`: the case of a commutative coefficient group.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*, §1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

namespace TauCeti.CrossedCocycle

open GraphOfGroups

section Closure

variable {Γ H : Type*} [Group Γ] [Group H] {α : Γ →* MulAut H} (c : CrossedCocycle α)

/-- The elements that act trivially and at which the cocycle has the value one. -/
private def trivialSubgroup : Subgroup Γ where
  carrier := {γ | α γ = 1 ∧ c γ = 1}
  one_mem' := ⟨_root_.map_one α, c.apply_one⟩
  mul_mem' {γ δ} hγ hδ := ⟨by rw [_root_.map_mul, hγ.1, hδ.1, one_mul],
    by rw [c.apply_mul, hγ.1, hγ.2, hδ.2, _root_.map_one, one_mul]⟩
  inv_mem' {γ} hγ := by
    have h := c.apply_mul γ γ⁻¹
    rw [mul_inv_cancel, c.apply_one, hγ.1, hγ.2, one_mul, MulAut.one_apply] at h
    exact ⟨by rw [_root_.map_inv, hγ.1, inv_one], h.symm⟩

private instance : (trivialSubgroup c).Normal where
  conj_mem γ hγ δ := by
    refine ⟨by rw [_root_.map_mul, _root_.map_mul, hγ.1, mul_one, ← _root_.map_mul,
      mul_inv_cancel, _root_.map_one], ?_⟩
    rw [c.apply_mul, c.apply_mul, hγ.2, _root_.map_one, mul_one, _root_.map_mul, hγ.1,
      mul_one, ← c.apply_mul, mul_inv_cancel, c.apply_one]

/-- **A crossed cocycle is trivial on a normal closure** if the generating set acts trivially and
the cocycle has the value one at each element of the generating set. -/
theorem forall_mem_normalClosure_iff {s : Set Γ} (hs : ∀ r ∈ s, α r = 1) :
    (∀ γ ∈ Subgroup.normalClosure s, c γ = 1) ↔ ∀ r ∈ s, c r = 1 := by
  refine ⟨fun h r hr ↦ h r (Subgroup.subset_normalClosure hr), fun h γ hγ ↦ ?_⟩
  have hle : Subgroup.normalClosure s ≤ trivialSubgroup c :=
    Subgroup.normalClosure_le_normal fun r hr ↦ ⟨hs r hr, h r hr⟩
  exact (hle hγ).2

/-- Two elements with the same action have the same value exactly when their quotient has the value
one. -/
theorem apply_mul_inv_eq_one_iff {γ δ : Γ} (h : α γ = α δ) : c (γ * δ⁻¹) = 1 ↔ c γ = c δ := by
  have hδ := c.apply_mul δ δ⁻¹
  rw [mul_inv_cancel, c.apply_one] at hδ
  rw [c.apply_mul, h, ← inv_eq_of_mul_eq_one_right hδ.symm, mul_inv_eq_one]

/-- The value of a cocycle at a power of an element that acts trivially. -/
theorem apply_pow_of_eq_one {γ : Γ} (h : α γ = 1) (k : ℕ) : c (γ ^ k) = c γ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, c.apply_one]
  | succ k ih => rw [pow_succ, pow_succ, c.apply_mul, _root_.map_pow α, h, one_pow,
      MulAut.one_apply, ih]

end Closure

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

/-- **Crossed cocycles on the tame group.** If the inertia generator `τ` acts trivially and the
Frobenius element `F` acts by `θ`, then the crossed cocycles are the pairs `(x, y)` of values at `τ`
and `F` with `y * θ x = x ^ q * y`. -/
def tameEquiv (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H)
    (hα : α (.of false) = 1) :
    CrossedCocycle α ≃ {z : H × H // z.2 * α (.of true) z.1 = z.1 ^ q * z.2} :=
  (presentedGroupEquiv α).trans <| (Equiv.boolArrowEquivProd H).subtypeEquiv fun x ↦ by
    let d : CrossedCocycle (α.comp (PresentedGroup.mk {baumslagSolitarRelator (q : ℤ) 1})) :=
      ofFreeGroup x
    have hτ : (α.comp (PresentedGroup.mk _)) (FreeGroup.of false) = 1 := hα
    have hr : baumslagSolitarRelator (q : ℤ) 1 = FreeGroup.of true * FreeGroup.of false *
        (FreeGroup.of false ^ q * FreeGroup.of true)⁻¹ := by
      have h := lift_baumslagSolitarRelator (q : ℤ) 1 FreeGroup.of
      rw [FreeGroup.lift_of_eq_id, MonoidHom.id_apply, zpow_one, zpow_natCast] at h
      rw [h, mul_inv_rev, mul_assoc _ _ ((FreeGroup.of false ^ q)⁻¹)]
    rw [Set.forall_mem_singleton]
    change d _ = 1 ↔ x true * α (.of true) (x false) = x false ^ q * x true
    rw [congrArg d hr, d.apply_mul_inv_eq_one_iff (by
      rw [_root_.map_mul, _root_.map_mul, _root_.map_pow, hτ, one_pow, one_mul, mul_one]),
      d.apply_mul, d.apply_mul, d.apply_pow_of_eq_one hτ, _root_.map_pow, hτ, one_pow,
      MulAut.one_apply, ofFreeGroup_of, ofFreeGroup_of]
    exact Iff.rfl

@[simp]
theorem coe_tameEquiv_apply (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H)
    (hα : α (.of false) = 1) (c : CrossedCocycle α) :
    (tameEquiv α hα c : H × H) = (c (.of false), c (.of true)) :=
  Prod.ext (coe_presentedGroupEquiv_apply α c false) (coe_presentedGroupEquiv_apply α c true)

/-- **Crossed cocycles on the tame group with commutative coefficients.** They are the pairs of an
element `x` with `θ x = x ^ q`, the value at `τ`, and an arbitrary element, the value at `F`. -/
def tameEquivOfComm {H : Type*} [CommGroup H]
    (α : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* MulAut H)
    (hα : α (.of false) = 1) :
    CrossedCocycle α ≃ {x : H // α (.of true) x = x ^ q} × H :=
  (tameEquiv α hα).trans
    { toFun z := (⟨z.val.1, mul_left_cancel (z.property.trans (mul_comm _ _))⟩, z.val.2)
      invFun z := ⟨(z.1, z.2), by rw [z.1.property, mul_comm]⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end Tame

end TauCeti.CrossedCocycle
