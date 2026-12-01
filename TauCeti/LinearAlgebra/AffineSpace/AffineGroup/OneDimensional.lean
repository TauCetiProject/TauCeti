/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.SemidirectProduct

/-!
# The affine group of a commutative ring

For a commutative ring `F`, the one-dimensional affine group `TauCeti.AffineGroup F`, the
semidirect product of the additive group of `F` by its group of units, is the group `F ≃ᵃ[F] F`
of affine automorphisms of `F` as a module over itself: the linear automorphisms of that module
are the multiplications by units. The isomorphism sends `(b, a)` to the affine map
`x ↦ b + a * x`, so it carries the action of `TauCeti.AffineGroup F` on `F` to evaluation.
It is the composite of `TauCeti.affineEquivSemidirectProductMulEquiv F (0 : F)`, the decomposition
of `F ≃ᵃ[F] F` into translations and linear automorphisms, with the identification of the units of
`F` with the linear automorphisms of `F`.

## Main definitions

* `TauCeti.AffineGroup.mulEquivAffineEquiv`: the isomorphism from `TauCeti.AffineGroup F` to
  `F ≃ᵃ[F] F`, with `TauCeti.AffineGroup.mulEquivAffineEquiv_apply` saying that it intertwines
  the two actions on `F`. Its inverse sends `f` to the pair `(f 0, f.linear 1)`
  (`TauCeti.AffineGroup.toAdd_mulEquivAffineEquiv_symm_left`,
  `TauCeti.AffineGroup.coe_mulEquivAffineEquiv_symm_right`).
-/

public section

namespace TauCeti.AffineGroup

variable (F : Type*) [CommRing F]

/-- The one-dimensional affine group of a commutative ring `F` is the group of affine
automorphisms of `F` as a module over itself. The element `(b, a)` corresponds to the affine map
`x ↦ b + a * x`. -/
def mulEquivAffineEquiv : AffineGroup F ≃* (F ≃ᵃ[F] F) :=
  (SemidirectProduct.congr (MulEquiv.refl (Multiplicative F))
    ((Units.mapEquiv ((RingEquiv.toOpposite F).trans
      (RingEquiv.moduleEndSelf F)).toMulEquiv).trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv F F))
    fun u ↦ MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (by simp [mul_comm])).trans
    (affineEquivSemidirectProductMulEquiv F (0 : F)).symm

variable {F}

/-- The isomorphism `TauCeti.AffineGroup.mulEquivAffineEquiv` carries the action of the
one-dimensional affine group on `F` to evaluation: the affine automorphism of `g` sends `x` to
`g • x`. -/
@[simp]
theorem mulEquivAffineEquiv_apply (g : AffineGroup F) (x : F) :
    mulEquivAffineEquiv F g x = g • x := by
  simp [mulEquivAffineEquiv, AffineGroup.smul_def, mul_comm]

/-- The translation part of the element of the one-dimensional affine group corresponding to an
affine automorphism `f` is `f 0`. -/
@[simp]
theorem toAdd_mulEquivAffineEquiv_symm_left (f : F ≃ᵃ[F] F) :
    ((mulEquivAffineEquiv F).symm f).left.toAdd = f 0 := by
  simp [mulEquivAffineEquiv]

/-- The linear part of the element of the one-dimensional affine group corresponding to an affine
automorphism `f` is the unit `f.linear 1`. -/
@[simp]
theorem coe_mulEquivAffineEquiv_symm_right (f : F ≃ᵃ[F] F) :
    (((mulEquivAffineEquiv F).symm f).right : F) = f.linear 1 := by
  have h := mulEquivAffineEquiv_apply ((mulEquivAffineEquiv F).symm f) 1
  rw [MulEquiv.apply_symm_apply, f.apply_eq_linear_add, AffineGroup.smul_def,
    toAdd_mulEquivAffineEquiv_symm_left, mul_one, add_comm] at h
  exact (add_left_cancel h).symm

end TauCeti.AffineGroup
