/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.DualNumber.Iterated

/-!
# The bracket of tangent vectors is a commutator of points

Let `G` be the affine group with commutative coordinate Hopf algebra `H` over `R`, and let `x` and
`y` be tangent vectors at the identity with values in a commutative `R`-algebra `B`. To first
order the points `1 + ε x` and `1 + ε y` commute, so the bracket `⁅x, y⁆` is not visible in
`G(B[ε])`. It appears for two independent infinitesimals: if `s` and `t` are elements of square
zero in a commutative algebra `C` over `B`, then in the group `G(C)`

```text
(1 + s x) (1 + t y) (1 + s x)⁻¹ (1 + t y)⁻¹ = 1 + s t ⁅x, y⁆.
```

The points `1 + s x`, `1 + t y` and `1 + s t ⁅x, y⁆` are the images of dual-number points
`Derivation.dualNumberPoint` under homomorphisms `B[ε] → C` that agree on `B` and send `ε` to `s`,
`t` and `s t`. The universal case is `C = B[ε][ε]`, with `s = ε₁ = inl ε` and `t = ε₂ = ε`. There
the point `1 + ε₁ ε₂ z` determines `z`, so the commutator characterizes the bracket: this is the
description of the Lie algebra of `G` by its functor of points. No hypothesis on `R`, `B` or `C`
beyond commutativity is needed; in particular `2` may be zero.

## Main results

* `Derivation.commutatorElement_mapValue_dualNumberPoint`: the displayed formula.
* `Derivation.commutatorElement_dualNumberPoint`: the formula in `G(B[ε][ε])`.
* `Derivation.eq_lie_iff_commutatorElement_dualNumberPoint`: the commutator in `G(B[ε][ε])`
  characterizes the bracket.
* `Derivation.commute_dualNumberPoint_iff_lie_eq_zero`: the points `1 + ε₁ x` and `1 + ε₂ y`
  commute exactly when `⁅x, y⁆ = 0`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
* M. Demazure, P. Gabriel, *Groupes algébriques* (1970), Chapter II, §4.
-/

public section

open TauCeti WithConv TrivSqZeroExt DualNumber
open scoped commutatorElement

namespace Derivation

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]

/-- The commutator formula in an associative algebra, without inverses. -/
private theorem one_add_smul_mul_one_add_smul {C A : Type*} [CommRing C] [Ring A] [Algebra C A]
    {s t : C} (hs : s * s = 0) (ht : t * t = 0) (X Y : A) :
    (1 + s • X) * (1 + t • Y) =
      (1 + (s * t) • (X * Y - Y * X)) * ((1 + t • Y) * (1 + s • X)) := by
  have h₁ : s * t * s = 0 := by rw [mul_right_comm, hs, zero_mul]
  have h₂ : s * t * t = 0 := by rw [mul_assoc, ht, mul_zero]
  have h₃ : s * t * (t * s) = 0 := by rw [← mul_assoc, h₂, zero_mul]
  have h : (s * t) • (X * Y) = (s * t) • (X * Y - Y * X) + (t * s) • (Y * X) := by
    rw [smul_sub, mul_comm t s, sub_add_cancel]
  -- The products of `(s * t) • (X * Y - Y * X)` with the terms divisible by `s` or `t` vanish.
  simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, h₁, h₂, h₃, zero_smul]
  rw [h]
  abel

/-- **The bracket is a commutator of points.** Let `χ`, `ψ` and `ω` be homomorphisms from `B[ε]`
to a commutative algebra `C` that agree on `B`, with `ω ε = χ ε * ψ ε`. Then the commutator in
`G(C)` of the points `1 + s x` and `1 + t y`, for `s = χ ε` and `t = ψ ε`, is the point
`1 + s t ⁅x, y⁆`. -/
theorem commutatorElement_mapValue_dualNumberPoint {C : Type*} [CommRing C] [Algebra R C]
    {χ ψ ω : B[ε] →ₐ[R] C}
    (hψ : ψ.comp (inlAlgHom R B B) = χ.comp (inlAlgHom R B B))
    (hω : ω.comp (inlAlgHom R B B) = χ.comp (inlAlgHom R B B)) (hε : ω ε = χ ε * ψ ε)
    (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    ⁅AlgHom.mapValue χ x.dualNumberPoint, AlgHom.mapValue ψ y.dualNumberPoint⁆ =
      AlgHom.mapValue ω ⁅x, y⁆.dualNumberPoint := by
  have hsq (φ : B[ε] →ₐ[R] C) : φ ε * φ ε = 0 := by rw [← map_mul, eps_mul_eps, map_zero]
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
  -- Compare the two products in the convolution algebra of linear maps `H → C`.
  refine ofConv_injective (AlgHom.toLinearMap_injective (toConv_injective ?_))
  simp only [AlgHom.toLinearMap_convMul, toConv_toLinearMap_mapValue_dualNumberPoint, hψ, hω, hε]
  rw [one_add_smul_mul_one_add_smul (hsq χ) (hsq ψ), ← map_mul, ← map_mul, ← map_sub,
    coe_bracket, toConv_sub, toConv_ofConv, toConv_ofConv]

/-- **The bracket in second-order dual numbers.** In `G(B[ε][ε])` the commutator of `1 + ε₁ x` and
`1 + ε₂ y` is `1 + ε₁ ε₂ ⁅x, y⁆`, where `ε₁ = inl ε` and `ε₂ = ε`. -/
theorem commutatorElement_dualNumberPoint
    (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    ⁅AlgHom.mapValue (inlAlgHom R B[ε] B[ε]) x.dualNumberPoint,
        AlgHom.mapValue (inlAlgHom R B B).dualNumberMap y.dualNumberPoint⁆ =
      AlgHom.mapValue (epsMulEpsAlgHom R B) ⁅x, y⁆.dualNumberPoint :=
  commutatorElement_mapValue_dualNumberPoint ((inlAlgHom R B B).dualNumberMap_comp_inlAlgHom)
    (epsMulEpsAlgHom_comp_inlAlgHom R B) (by simp) x y

/-- **The commutator characterizes the bracket**: `z = ⁅x, y⁆` exactly when `1 + ε₁ ε₂ z` is the
commutator of `1 + ε₁ x` and `1 + ε₂ y` in `G(B[ε][ε])`. -/
theorem eq_lie_iff_commutatorElement_dualNumberPoint
    {x y z : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    z = ⁅x, y⁆ ↔
      AlgHom.mapValue (epsMulEpsAlgHom R B) z.dualNumberPoint =
        ⁅AlgHom.mapValue (inlAlgHom R B[ε] B[ε]) x.dualNumberPoint,
          AlgHom.mapValue (inlAlgHom R B B).dualNumberMap y.dualNumberPoint⁆ := by
  rw [commutatorElement_dualNumberPoint,
    (AlgHom.mapValue_injective (epsMulEpsAlgHom_injective R B)).eq_iff,
    dualNumberPoint_injective.eq_iff]

/-- The points `1 + ε₁ x` and `1 + ε₂ y` of `G(B[ε][ε])` commute exactly when `⁅x, y⁆ = 0`. -/
theorem commute_dualNumberPoint_iff_lie_eq_zero
    {x y : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    Commute (AlgHom.mapValue (inlAlgHom R B[ε] B[ε]) x.dualNumberPoint)
        (AlgHom.mapValue (inlAlgHom R B B).dualNumberMap y.dualNumberPoint) ↔ ⁅x, y⁆ = 0 := by
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_dualNumberPoint,
    ← map_one (AlgHom.mapValue (epsMulEpsAlgHom R B)), ← dualNumberPoint_zero,
    (AlgHom.mapValue_injective (epsMulEpsAlgHom_injective R B)).eq_iff,
    dualNumberPoint_injective.eq_iff]

end Derivation
