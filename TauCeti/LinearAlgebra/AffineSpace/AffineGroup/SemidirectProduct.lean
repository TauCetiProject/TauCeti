/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.GroupTheory.SemidirectProduct.Action
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# The affine group as a semidirect product

For an affine space `P` over a module `V` over a ring `K`, each point `a` of `P` identifies the
group `P ≃ᵃ[K] P` of affine automorphisms of `P` with the semidirect product of the additive group
of `V` by the group `V ≃ₗ[K] V` of linear automorphisms, acting on `V` by evaluation. The
coordinates of an affine automorphism `g` are the displacement `g a -ᵥ a` of the base point and
the linear part of `g`, and the pair `(v, e)` is the affine map `x ↦ v +ᵥ (e (x -ᵥ a) +ᵥ a)`, so
that `(v, e) (w, f) = (v + e w, e f)`. When `P` is the module `V` itself and `a = 0`, the
coordinates are `(g 0, g.linear)` and the pair `(v, e)` is the map `x ↦ v + e x`.

The additive group of `V` enters through `Multiplicative V`, and the homomorphism to
`MulAut (Multiplicative V)` required by Mathlib's `SemidirectProduct` is
`MulDistribMulAction.toMulAut`, for the action of `V ≃ₗ[K] V` on `Multiplicative V` transported
from its action on `V`.

Under this isomorphism the action of `P ≃ᵃ[K] P` on `P` by evaluation is the action of a
semidirect product on its normal factor (Dixon and Mortimer, §7.2), read through the bijection
`v ↦ v +ᵥ a` from `V` to `P`: the translations are the normal factor, acting regularly, and the
stabilizer of `a` is the other factor.

The construction follows `AffineIsometryEquiv.semidirectProductMulEquiv`, the decomposition of the
group of affine isometries of a normed space into translations and linear isometries, which has the
same coordinates for the base point `0`.

## Main definitions

* `TauCeti.affineEquivSemidirectProductMulEquiv`: the isomorphism from `P ≃ᵃ[K] P` to the
  semidirect product of `Multiplicative V` by `V ≃ₗ[K] V` determined by a base point.

## Main results

* `TauCeti.affineEquivSemidirectProductMulEquiv_constVAdd`,
  `TauCeti.affineEquivSemidirectProductMulEquiv_ofLinearEquiv`,
  `TauCeti.affineEquivSemidirectProductMulEquiv_zero_toAffineEquiv`: translations and affine
  automorphisms fixing the base point correspond to the two factors.
* `TauCeti.toAdd_affineEquivSemidirectProductMulEquiv_smul_vadd`: the isomorphism carries
  evaluation to the action of the semidirect product on its normal factor.
* `TauCeti.natCard_affineEquiv`: `Nat.card (P ≃ᵃ[K] P) = Nat.card V * Nat.card (V ≃ₗ[K] V)`.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

open AffineEquiv

namespace TauCeti

section Torsor

variable (K : Type*) {V P : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- A point `a` of an affine space `P` over `V` identifies the group of affine automorphisms of
`P` with the semidirect product of the additive group of `V` by the group of linear automorphisms
of `V`. The coordinates of `g` are `(g a -ᵥ a, g.linear)`. This is the analogue of
`AffineIsometryEquiv.semidirectProductMulEquiv`. -/
def affineEquivSemidirectProductMulEquiv (a : P) :
    (P ≃ᵃ[K] P) ≃*
      Multiplicative V ⋊[MulDistribMulAction.toMulAut (V ≃ₗ[K] V) (Multiplicative V)]
        (V ≃ₗ[K] V) where
  toFun g := ⟨Multiplicative.ofAdd (g a -ᵥ a), g.linear⟩
  invFun p := constVAdd K P p.left.toAdd * ofLinearEquiv p.right a a
  left_inv g := AffineEquiv.ext fun x ↦ by
    simpa [vadd_vadd, add_comm] using (g.apply_eq_linear_vsub_vadd a x).symm
  -- `toAdd_vadd` would rewrite `v.toAdd +ᵥ a` to the action `v • a` of `Multiplicative V`.
  right_inv p := SemidirectProduct.ext (by simp [-toAdd_vadd]) (by
    simpa only [linearHom_apply, linear_constVAdd, linear_ofLinearEquiv, ← LinearEquiv.one_eq_refl,
      one_mul] using map_mul linearHom (constVAdd K P p.left.toAdd) (ofLinearEquiv p.right a a))
  map_mul' g h := SemidirectProduct.ext (Multiplicative.toAdd.injective (by
    simpa [vadd_vsub_assoc, add_comm] using
      congrArg (· -ᵥ a) (g.apply_eq_linear_vsub_vadd a (h a)))) (by
    simpa only [SemidirectProduct.mul_right, linearHom_apply] using map_mul linearHom g h)

variable {K}

/-- The translation coordinate of an affine automorphism is the displacement of the base
point. -/
@[simp]
theorem affineEquivSemidirectProductMulEquiv_left (a : P) (g : P ≃ᵃ[K] P) :
    (affineEquivSemidirectProductMulEquiv K a g).left = Multiplicative.ofAdd (g a -ᵥ a) := (rfl)

/-- The linear coordinate of an affine automorphism is its linear part. -/
@[simp]
theorem affineEquivSemidirectProductMulEquiv_right (a : P) (g : P ≃ᵃ[K] P) :
    (affineEquivSemidirectProductMulEquiv K a g).right = g.linear := (rfl)

/-- The affine automorphism with coordinates `(v, e)` at the base point `a` is the translation by
`v` composed with the affine automorphism with linear part `e` fixing `a`; it sends `x` to
`v +ᵥ (e (x -ᵥ a) +ᵥ a)`. -/
@[simp]
theorem affineEquivSemidirectProductMulEquiv_symm_apply (a : P)
    (p : Multiplicative V ⋊[MulDistribMulAction.toMulAut (V ≃ₗ[K] V) (Multiplicative V)]
      (V ≃ₗ[K] V)) :
    (affineEquivSemidirectProductMulEquiv K a).symm p =
      constVAdd K P p.left.toAdd * ofLinearEquiv p.right a a := (rfl)

/-- The translation by `v` has coordinates `(v, 1)`. -/
@[simp]
theorem affineEquivSemidirectProductMulEquiv_constVAdd (a : P) (v : V) :
    affineEquivSemidirectProductMulEquiv K a (constVAdd K P v) =
      SemidirectProduct.inl (Multiplicative.ofAdd v) :=
  SemidirectProduct.ext (by simp) (by simp [LinearEquiv.one_eq_refl])

/-- The affine automorphism with linear part `e` fixing the base point `a` has coordinates
`(0, e)`. -/
@[simp]
theorem affineEquivSemidirectProductMulEquiv_ofLinearEquiv (a : P) (e : V ≃ₗ[K] V) :
    affineEquivSemidirectProductMulEquiv K a (ofLinearEquiv e a a) = SemidirectProduct.inr e :=
  SemidirectProduct.ext (by simp) (by simp)

/-- For a module `V` with base point `0`, a linear automorphism `e` has coordinates `(0, e)`. -/
@[simp]
theorem affineEquivSemidirectProductMulEquiv_zero_toAffineEquiv {V : Type*} [AddCommGroup V]
    [Module K V] (e : V ≃ₗ[K] V) :
    affineEquivSemidirectProductMulEquiv K (0 : V) e.toAffineEquiv = SemidirectProduct.inr e := by
  rw [← ofLinearEquiv_zero_zero, affineEquivSemidirectProductMulEquiv_ofLinearEquiv]

open scoped SemidirectProduct.AffineAction in
/-- The isomorphism `TauCeti.affineEquivSemidirectProductMulEquiv K a` carries the action of
`P ≃ᵃ[K] P` on `P` by evaluation to the action of the semidirect product on its normal factor
`Multiplicative V` (the scoped instance of `SemidirectProduct.AffineAction`), read through the
bijection `v ↦ v +ᵥ a` from `V` to `P`. -/
theorem toAdd_affineEquivSemidirectProductMulEquiv_smul_vadd (a : P) (g : P ≃ᵃ[K] P)
    (x : Multiplicative V) :
    (affineEquivSemidirectProductMulEquiv K a g • x).toAdd +ᵥ a = g • (x.toAdd +ᵥ a) := by
  rw [smul_def, g.apply_eq_linear_vsub_vadd a]
  -- `toAdd_vadd` would rewrite `x.toAdd +ᵥ a` to the action `x • a` of `Multiplicative V`.
  simp [-toAdd_vadd, SemidirectProduct.smul_def, add_comm (g a -ᵥ a), add_vadd]

variable (K P) in
/-- The group of affine automorphisms of an affine space `P` over `V` has
`Nat.card V * Nat.card (V ≃ₗ[K] V)` elements. No finiteness is assumed: if `V` is infinite both
sides are `0`. -/
theorem natCard_affineEquiv : Nat.card (P ≃ᵃ[K] P) = Nat.card V * Nat.card (V ≃ₗ[K] V) := by
  obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
  rw [Nat.card_congr (affineEquivSemidirectProductMulEquiv K a).toEquiv, SemidirectProduct.card,
    Nat.card_congr Multiplicative.toAdd]

end Torsor

end TauCeti
