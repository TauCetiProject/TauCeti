/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.GroupTheory.SemidirectProduct

/-!
# Fixed points of the second factor on a semidirect product

For a product action `φ : P × E →* MulAut Γ`, the second factor acts on `Γ ⋊ P` through its
action on `Γ`, fixing the `P`-coordinate (`MonoidHom.secondFactorAction`). This file decomposes
the `E`-fixed subgroup `MonoidHom.fixedSecondFactorSubgroup` of `Γ ⋊ P`: an element is fixed
exactly when its `Γ`-coordinate lies in `MonoidHom.fixedSecondSubgroup`, and the fixed subgroup
is the semidirect product of that subgroup by all of `P` (`MonoidHom.fixedSecondFactorMulEquiv`).
Together with `MonoidHom.fixedFirstOfSecondMulEquiv`, which identifies the successive fixed points
of `E` and then `P` on `Γ` with the joint fixed points of `P × E`, this is the mixed-prime
decomposition in the argument of Glauberman.

## Main definitions

* `MonoidHom.fixedSecondFactorSubgroup`: the `E`-fixed subgroup of `Γ ⋊ P`.

## Main results

* `MonoidHom.mem_fixedSecondFactorSubgroup`: an element of `Γ ⋊ P` is fixed by `E` exactly when
  its `Γ`-coordinate is.
* `MonoidHom.fixedSecondFactorMulEquiv`: the `E`-fixed subgroup of `Γ ⋊ P` is the semidirect
  product of the `E`-fixed subgroup of `Γ` by `P`, with its coordinate laws.

## References

* G. Glauberman, [*Correspondences of characters for relatively prime operator groups*]
  [glauberman1968], Canadian Journal of Mathematics 20 (1968), proof of Theorem 4(b),
  pp. 1478–1479.

[glauberman1968]: https://doi.org/10.4153/CJM-1968-148-X
-/

public section

namespace MonoidHom

variable {Γ P E : Type*} [Group Γ] [Group P] [Monoid E] (φ : P × E →* MulAut Γ)

/-- The subgroup of the semidirect product `Γ ⋊ P` fixed by the second factor through
`MonoidHom.secondFactorAction`. -/
def fixedSecondFactorSubgroup : Subgroup (Γ ⋊[φ.comp (inl P E)] P) :=
  @FixedPoints.subgroup E _ _ _ (MulDistribMulAction.compHom _ φ.secondFactorAction)

/-- `MonoidHom.fixedSecondFactorSubgroup` is the fixed-point subgroup of the action of `E`
through `MonoidHom.secondFactorAction`. -/
theorem fixedSecondFactorSubgroup_def :
    φ.fixedSecondFactorSubgroup =
      @FixedPoints.subgroup E _ _ _ (MulDistribMulAction.compHom _ φ.secondFactorAction) := by
  rfl

/-- An element of the semidirect product is fixed by the second factor exactly when its
`Γ`-coordinate is. -/
@[simp]
theorem mem_fixedSecondFactorSubgroup (x : Γ ⋊[φ.comp (inl P E)] P) :
    x ∈ φ.fixedSecondFactorSubgroup ↔ x.left ∈ φ.fixedSecondSubgroup := by
  let := MulDistribMulAction.compHom (Γ ⋊[φ.comp (inl P E)] P) φ.secondFactorAction
  rw [fixedSecondFactorSubgroup_def, FixedPoints.mem_subgroup]
  simp only [mem_fixedSecondSubgroup, MulAction.compHom_smul_def, MulAut.smul_def,
    SemidirectProduct.ext_iff, secondFactorAction_apply_left, secondFactorAction_apply_right,
    and_true]

/-- The second factor fixes every element of `MonoidHom.fixedSecondFactorSubgroup`. -/
@[simp]
theorem secondFactorAction_apply_coe_fixedSecondFactorSubgroup (x : φ.fixedSecondFactorSubgroup)
    (e : E) : φ.secondFactorAction e (x : Γ ⋊[φ.comp (inl P E)] P) = x := by
  ext
  · rw [secondFactorAction_apply_left]
    exact (φ.mem_fixedSecondSubgroup _).1 ((φ.mem_fixedSecondFactorSubgroup _).1 x.property) e
  · simp

/-- The fixed points of the second factor in the semidirect product form a semidirect product
of the fixed subgroup of the original group by the whole first factor. -/
def fixedSecondFactorMulEquiv :
    (φ.fixedSecondSubgroup ⋊[φ.firstFactorActionOnFixed] P) ≃*
      φ.fixedSecondFactorSubgroup :=
  { (SemidirectProduct.map φ.fixedSecondSubgroup.subtype (MonoidHom.id P) fun p ↦ by
        ext x
        simp).codRestrict φ.fixedSecondFactorSubgroup fun x ↦
      (φ.mem_fixedSecondFactorSubgroup _).2 (by simp) with
    invFun x := ⟨⟨(x : Γ ⋊[φ.comp (inl P E)] P).left,
      (φ.mem_fixedSecondFactorSubgroup _).1 x.property⟩,
      (x : Γ ⋊[φ.comp (inl P E)] P).right⟩
    left_inv x := by ext <;> simp
    right_inv x := by ext <;> simp }

/-- `MonoidHom.fixedSecondFactorMulEquiv` keeps the `Γ`-coordinate. -/
@[simp]
theorem fixedSecondFactorMulEquiv_apply_left
    (x : φ.fixedSecondSubgroup ⋊[φ.firstFactorActionOnFixed] P) :
    (φ.fixedSecondFactorMulEquiv x : Γ ⋊[φ.comp (inl P E)] P).left = x.left := by
  simp [fixedSecondFactorMulEquiv]

/-- `MonoidHom.fixedSecondFactorMulEquiv` keeps the `P`-coordinate. -/
@[simp]
theorem fixedSecondFactorMulEquiv_apply_right
    (x : φ.fixedSecondSubgroup ⋊[φ.firstFactorActionOnFixed] P) :
    (φ.fixedSecondFactorMulEquiv x : Γ ⋊[φ.comp (inl P E)] P).right = x.right := by
  simp [fixedSecondFactorMulEquiv]

/-- The inverse of `MonoidHom.fixedSecondFactorMulEquiv` keeps the `Γ`-coordinate. -/
@[simp]
theorem coe_fixedSecondFactorMulEquiv_symm_apply_left
    (x : φ.fixedSecondFactorSubgroup) :
    ((φ.fixedSecondFactorMulEquiv.symm x).left : Γ) = (x : Γ ⋊[φ.comp (inl P E)] P).left := by
  rfl

/-- The inverse of `MonoidHom.fixedSecondFactorMulEquiv` keeps the `P`-coordinate. -/
@[simp]
theorem fixedSecondFactorMulEquiv_symm_apply_right
    (x : φ.fixedSecondFactorSubgroup) :
    (φ.fixedSecondFactorMulEquiv.symm x).right = (x : Γ ⋊[φ.comp (inl P E)] P).right := by
  rfl

end MonoidHom
