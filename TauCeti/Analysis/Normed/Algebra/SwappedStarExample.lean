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
defines a star operation without changing the native product star.
`positiveFunctional_apply_eq_zero` says that every positive functional for this involution
vanishes, by `StarPositiveFunctional.apply_eq_zero_of_star_mul_self_eq_neg_one`
(Rieffel, C*-algebras lecture notes, p. 10).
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

instance : Star S where
  star x := prodEquiv.symm (Prod.swap (Star.star (prodEquiv x)))

/-- The coordinates of the star on `S` are the swapped conjugate coordinates. -/
@[simp]
theorem prodEquiv_star (x : S) :
    prodEquiv (Star.star x) = (Star.star (prodEquiv x).2, Star.star (prodEquiv x).1) := by
  -- Unfold only the star on `S`; the product star is handled by its projection lemmas.
  rw [show Star.star x = prodEquiv.symm (Prod.swap (Star.star (prodEquiv x))) from rfl,
    prodEquiv.apply_symm_apply]
  exact Prod.ext (Prod.snd_star _) (Prod.fst_star _)

instance : StarRing S where
  star_involutive x := by
    apply prodEquiv.injective
    ext <;> simp
  star_mul x y := by
    apply prodEquiv.injective
    ext <;> simp [mul_comm]
  star_add x y := by
    apply prodEquiv.injective
    ext <;> simp

instance : StarModule ℂ S where
  star_smul r x := by
    apply prodEquiv.injective
    ext <;> simp

/-- Every complex-linear functional on `S` that is nonnegative on star-squares vanishes
at every element. -/
@[simp]
theorem positiveFunctional_apply_eq_zero (φ : StarPositiveFunctional S) (x : S) : φ x = 0 := by
  let h := prodEquiv.symm (1, -1)
  have hh : Star.star h * h = -1 := by
    apply prodEquiv.injective
    ext <;> simp [h]
  exact φ.apply_eq_zero_of_star_mul_self_eq_neg_one hh x

end TauCeti.SwappedStarExample
