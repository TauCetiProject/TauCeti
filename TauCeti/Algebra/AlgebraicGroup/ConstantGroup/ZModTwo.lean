/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
import TauCeti.Algebra.Algebra.Prod

/-!
# Points of the constant group `ℤ/2ℤ`

Let `R` be a commutative ring and `A` a commutative `R`-algebra. A point of the constant group
`ℤ/2ℤ` with values in `A` is an algebra map `(ℤ/2ℤ → R) → A`. It is determined by the image `e` of
the indicator function `δ` of the nontrivial element, an idempotent of `A`, and every idempotent
arises: the point attached to `e` sends a function `f` to `f(0) (1 - e) + f(1) e`. So the points
of `ℤ/2ℤ` with values in `A` are the idempotents of `A`
(`TauCeti.ConstantGroup.zmodTwoPointsEquiv`). Under this identification the convolution product
of points is the exclusive or `(e, e') ↦ e + e' - 2 e e'` of idempotents, their symmetric
difference in the Boolean algebra of idempotents of `A`, and the identity point is the
idempotent `0`.

Constant groups are attached to groups written multiplicatively, so `ℤ/2ℤ` appears as
`Multiplicative (ZMod 2)`, with nontrivial element `Multiplicative.ofAdd 1`.

## Main definitions

* `TauCeti.ConstantGroup.zmodTwoPointsEquiv`: the points of `ℤ/2ℤ` with values in `A` are the
  idempotents of `A`.

## Main results

* `TauCeti.ConstantGroup.zmodTwo_point_ext`: a point of `ℤ/2ℤ` is determined by its value on `δ`.
* `TauCeti.ConstantGroup.coe_zmodTwoPointsEquiv_mul`: the product of two points is the exclusive
  or of their idempotents.
* `TauCeti.ConstantGroup.coe_zmodTwoPointsEquiv_one`: the identity point is the idempotent `0`.
* `TauCeti.ConstantGroup.zmodTwo_point_eq_one_iff`: a point is the identity exactly when its value
  on `δ` is `0`.
* `TauCeti.ConstantGroup.zmodTwo_point_mul_comm`: the points of `ℤ/2ℤ` commute.

## Implementation notes

Mathlib makes the idempotents `{e : A // IsIdempotentElem e}` of a commutative ring a Boolean
algebra, but gives them no group structure for the symmetric difference. So the identification is
an `Equiv` onto that subtype, together with the formulas for the product and the identity point,
rather than a `MulEquiv`. The point attached to an idempotent is the algebra map of
`AlgHom.prodEquivIsIdempotentElem` out of `R × R`, after the values at the two elements.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, (C.2.2) on p. 313: the constant group
  `(ℤ/2ℤ)_S` is the target of the Dickson invariant.
-/

public section

open WithConv

namespace TauCeti.ConstantGroup

universe u w

/-- The nontrivial element of `ℤ/2ℤ`, written multiplicatively. -/
local notation "τ" => Multiplicative.ofAdd (1 : ZMod 2)

variable (R : Type u) [CommRing R] {A : Type w} [CommRing A] [Algebra R A]

private theorem eq_one_or_eq_tau (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = τ := by
  revert x
  decide

private theorem one_ne_tau : (1 : Multiplicative (ZMod 2)) ≠ τ := by
  decide

/-- The indicator function of the identity of `ℤ/2ℤ` is `1 - δ`. -/
private theorem delta_one :
    delta R (Multiplicative (ZMod 2)) 1 = 1 - delta R (Multiplicative (ZMod 2)) τ := by
  apply (functionAlgEquiv R (Multiplicative (ZMod 2))).injective
  funext x
  rcases eq_one_or_eq_tau x with rfl | rfl <;> simp [one_ne_tau, one_ne_tau.symm]

/-- The point of `ℤ/2ℤ` with values in `A` attached to an idempotent `e`: a function `f` goes to
`(f(1), f(0)) ∈ R × R`, and then to `f(1) e + f(0) (1 - e)` by the algebra map of `e` out of
`R × R` (`AlgHom.prodEquivIsIdempotentElem`). -/
private noncomputable def idempotentPoint (e : {e : A // IsIdempotentElem e}) :
    WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A) :=
  toConv (((AlgHom.prodEquivIsIdempotentElem A).symm e).comp
    ((eval R (Multiplicative (ZMod 2)) τ).prod (eval R (Multiplicative (ZMod 2)) 1)))

private theorem idempotentPoint_delta (e : {e : A // IsIdempotentElem e}) :
    (idempotentPoint R e).ofConv (delta R (Multiplicative (ZMod 2)) τ) = e := by
  simp [idempotentPoint]

/-- **A point of `ℤ/2ℤ` is determined by its value on `δ`**, the indicator function of the
nontrivial element. -/
theorem zmodTwo_point_ext
    {p p' : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)}
    (h : p.ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1)) =
      p'.ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1))) : p = p' := by
  set F := functionAlgEquiv R (Multiplicative (ZMod 2))
  have hf (f : coordinateRing R (Multiplicative (ZMod 2))) :
      f = F f 1 • 1 + (F f τ - F f 1) • delta R (Multiplicative (ZMod 2)) τ := by
    apply F.injective
    funext x
    rcases eq_one_or_eq_tau x with rfl | rfl <;> simp [F, one_ne_tau]
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun f ↦ ?_
  rw [hf f]
  simp only [map_add, map_smul, _root_.map_one, h]

/-- **The points of `ℤ/2ℤ` are the idempotents.** For a commutative `R`-algebra `A`, sending a
point `p` of the constant group `ℤ/2ℤ` with values in `A` to its value `p(δ)` on the indicator
function `δ` of the nontrivial element is a bijection onto the idempotents of `A`. The point
attached to an idempotent `e` sends a function `f` to `f(0) (1 - e) + f(1) e`. -/
noncomputable def zmodTwoPointsEquiv :
    WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A) ≃
      {e : A // IsIdempotentElem e} where
  toFun p := ⟨p.ofConv (delta R (Multiplicative (ZMod 2)) τ),
    (isIdempotentElem_delta R (Multiplicative (ZMod 2)) τ).map p.ofConv⟩
  invFun := idempotentPoint R
  left_inv _ := zmodTwo_point_ext R (idempotentPoint_delta R _)
  right_inv e := Subtype.ext (idempotentPoint_delta R e)

/-- The idempotent of a point `p` of `ℤ/2ℤ` is its value `p(δ)` on the indicator function of the
nontrivial element. -/
@[simp]
theorem coe_zmodTwoPointsEquiv_apply
    (p : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    (zmodTwoPointsEquiv R p : A) = p.ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1)) := by
  rw [zmodTwoPointsEquiv, Equiv.coe_fn_mk]

/-- The point of `ℤ/2ℤ` attached to an idempotent `e` takes the value `e` on the indicator function
of the nontrivial element. -/
@[simp]
theorem zmodTwoPointsEquiv_symm_apply_delta (e : {e : A // IsIdempotentElem e}) :
    ((zmodTwoPointsEquiv R).symm e).ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1)) = e := by
  rw [← coe_zmodTwoPointsEquiv_apply, Equiv.apply_symm_apply]

/-- **The product of points of `ℤ/2ℤ` is the exclusive or of their idempotents**: the idempotent
of `p p'` is `e + e' - 2 e e'`, for `e` and `e'` the idempotents of `p` and `p'`. -/
theorem coe_zmodTwoPointsEquiv_mul
    (p p' : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    (zmodTwoPointsEquiv R (p * p') : A) =
      (zmodTwoPointsEquiv R p : A) + (zmodTwoPointsEquiv R p' : A) -
        2 * (zmodTwoPointsEquiv R p : A) * (zmodTwoPointsEquiv R p' : A) := by
  simp only [coe_zmodTwoPointsEquiv_apply]
  rw [AlgHom.convMul_apply, comul_delta, map_sum,
    Fintype.sum_eq_add 1 τ one_ne_tau fun x hx ↦ ((eq_one_or_eq_tau x).elim hx.1 hx.2).elim]
  simp only [Algebra.TensorProduct.lift_tmul, inv_one, one_mul, inv_mul_cancel, delta_one,
    map_sub, _root_.map_one]
  ring

/-- **The identity point of `ℤ/2ℤ` is the idempotent `0`.** -/
theorem coe_zmodTwoPointsEquiv_one :
    (zmodTwoPointsEquiv R (1 : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
      A) = 0 := by
  simp

/-- **A point of `ℤ/2ℤ` is the identity exactly when its value on `δ` is `0`**, for `δ` the
indicator function of the nontrivial element. -/
theorem zmodTwo_point_eq_one_iff
    (p : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    p = 1 ↔ p.ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1)) = 0 := by
  rw [← (zmodTwoPointsEquiv R).injective.eq_iff, ← Subtype.coe_inj, coe_zmodTwoPointsEquiv_one,
    coe_zmodTwoPointsEquiv_apply]

/-- **The points of `ℤ/2ℤ` commute**: the exclusive or of idempotents is symmetric. -/
theorem zmodTwo_point_mul_comm
    (p p' : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    p * p' = p' * p := by
  refine (zmodTwoPointsEquiv R).injective (Subtype.ext ?_)
  rw [coe_zmodTwoPointsEquiv_mul, coe_zmodTwoPointsEquiv_mul]
  ring

end TauCeti.ConstantGroup
