/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Prod
public import TauCeti.Analysis.StarAlgebra.GNS.Basic
import Mathlib.Algebra.Star.Prod
import Mathlib.Analysis.Complex.Order

/-!
# The complex product algebra with swapped involution

On a separate copy `S` of `ℂ × ℂ`, conjugation followed by swapping the coordinates
defines a star operation without changing the native product star. The GNS lemma
`StarPositiveFunctional.apply_star_mul_self_eq_zero_iff` yields
    `positiveFunctional_toLinearMap_eq_zero`: the swapped involution has no nonzero positive
functionals (Rieffel, C*-algebras lecture notes, p. 10).
-/

public section

noncomputable section

open scoped ComplexOrder

namespace TauCeti.SwappedStarExample

/-- A copy of the coordinatewise complex product algebra for the swapped involution. -/
def S : Type := ℂ × ℂ
deriving CommRing, Algebra ℂ

/-- The coordinate identification of `S` with the native product, as complex algebras. -/
def prodEquiv : S ≃ₐ[ℂ] ℂ × ℂ := AlgEquiv.refl

instance : StarRing S where
  star x := prodEquiv.symm (Prod.swap (Star.star (prodEquiv x)))
  star_involutive x := by
    have h :
        prodEquiv.symm (Prod.swap (Star.star (prodEquiv
          (prodEquiv.symm (Prod.swap (Star.star (prodEquiv x))))))) = x := by
      apply prodEquiv.injective
      ext <;> simp
    exact h
  star_mul x y := by
    apply prodEquiv.injective
    ext <;> simp [mul_comm]
  star_add x y := by
    apply prodEquiv.injective
    ext <;> simp

/-- The coordinates of the star on `S` are the swapped conjugate coordinates. -/
@[simp] theorem prodEquiv_star (x : S) :
    prodEquiv (Star.star x) = (Star.star (prodEquiv x).2, Star.star (prodEquiv x).1) := by
  have h : prodEquiv (prodEquiv.symm (Prod.swap (Star.star (prodEquiv x)))) =
      (Star.star (prodEquiv x).2, Star.star (prodEquiv x).1) := by
    exact prodEquiv.apply_symm_apply _
  exact h

instance : StarModule ℂ S where
  star_smul r x := by
    apply prodEquiv.injective
    ext <;> simp

/-- Every complex-linear functional nonnegative on the star-squares of `S` is zero.
The square of `(1, -1)` with the swapped involution is `-1`, so positivity forces
the value at `1` to vanish. -/
theorem positiveFunctional_toLinearMap_eq_zero (φ : StarPositiveFunctional S) :
    φ.toLinearMap = 0 := by
  let h := prodEquiv.symm (1, -1)
  have hh : Star.star h * h = -1 := by
    apply prodEquiv.injective
    ext <;> simp [h]
  have hnonneg : 0 ≤ φ 1 := by
    simpa only [star_one, mul_one, StarPositiveFunctional.toLinearMap_apply] using φ.square_nonneg 1
  have hneg : 0 ≤ -φ 1 := by
    simpa only [hh, map_neg, StarPositiveFunctional.toLinearMap_apply] using φ.square_nonneg h
  have hone : φ 1 = 0 := le_antisymm (nonpos_of_neg_nonneg hneg) hnonneg
  have hsq : φ (Star.star (1 : S) * 1) = 0 := by
    simpa only [star_one, mul_one] using hone
  ext x
  have hx : φ (Star.star (Star.star x) * 1) = 0 :=
    (φ.apply_star_mul_self_eq_zero_iff 1).mp hsq (Star.star x)
  simpa only [star_star, mul_one, StarPositiveFunctional.toLinearMap_apply,
    LinearMap.zero_apply] using hx

end TauCeti.SwappedStarExample
