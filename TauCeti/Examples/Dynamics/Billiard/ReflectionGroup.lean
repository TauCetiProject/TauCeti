/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ReflectionGroup
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.Circle.Torsion

/-!
# Checks for reflection groups

The side directions of a table are written `exp(kθ)` for integers `k`; the squares of their
quotients are then the powers of `exp(2θ)`, which generate the rotation subgroup
(`TauCeti.Billiard.rotationSubgroup_reflectionGroup_exp`).

* **Unit square** (directions `1` and `i = exp(π/2)`): the reflection group `{±1, ±conj}` has
  order `4`, `N = 2` (`natCard_reflectionGroup_square`).
* **Equilateral triangle** (directions `1`, `exp(π/3)`, `exp(2π/3)`): order `6`, `N = 3`
  (`natCard_reflectionGroup_equilateral`).
* **A triangle with an angle `π/√2`** (two sides of directions `1` and `exp(π/√2)`): the
  reflection group is infinite (`infinite_reflectionGroup_pi_div_sqrt_two`), since the rotation
  by `exp(√2 π)` has infinite order.

The order formula computes the order of the reflection group from the turning angles of the
sides of a polygon (`TauCeti.Billiard.natCard_reflectionGroup_range`):

* **Right triangle with angles `π/2`, `π/8`, `3π/8`**: the sides turn by `π/2`, `7π/8` and `5π/8`,
  of denominators `2, 8, 8`, so `N = 8` and the group has order `16`
  (`natCard_reflectionGroup_rightTriangle`).
* **L-shaped hexagon**: the sides turn by `π/2` five times and by `-π/2` once, so `N = 2` and the
  group has order `4` (`natCard_reflectionGroup_lShape`).
* **Square with a square hole rotated by `θ ∉ πℚ`**: the side directions up to sign, one per pair
  of opposite sides, generate an infinite group (`infinite_reflectionGroup_squareWithHole`), by the
  angle criterion in its direction form `TauCeti.Billiard.finite_reflectionGroup_iff`. Informally,
  every interior angle of this table is `π/2` or `3π/2`, so the interior-angle criterion holds for
  simple polygons only.
-/

open Real Set

public noncomputable section

namespace TauCeti.Examples.ReflectionGroup

open TauCeti.Billiard TauCeti.Complex

/-- The directions `1` and `i` of the sides of the unit square. -/
def squareDirections : Set Circle :=
  (fun k : ℤ => Circle.exp (k * (π / 2))) '' {0, 1}

/-- **Unit square**: the reflection group has order `4`. -/
theorem natCard_reflectionGroup_square : Nat.card (reflectionGroup squareDirections) = 4 := by
  have h : orderOf (Circle.exp (2 * (π / 2))) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · exact (Circle.exp_pow_eq_one_iff two_ne_zero).2 ⟨1, by push_cast; ring⟩
    · rw [mul_div_cancel₀ _ two_ne_zero]; exact Circle.exp_pi_ne_one
  rw [squareDirections, natCard_reflectionGroup_exp _ (by simp) (by simp), h]

/-- The directions `1`, `exp(π/3)`, `exp(2π/3)` of the sides of an equilateral triangle. -/
def equilateralDirections : Set Circle :=
  (fun k : ℤ => Circle.exp (k * (π / 3))) '' {0, 1, 2}

/-- **Equilateral triangle**: the reflection group has order `6`. -/
theorem natCard_reflectionGroup_equilateral :
    Nat.card (reflectionGroup equilateralDirections) = 6 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : orderOf (Circle.exp (2 * (π / 3))) = 3 := by
    refine orderOf_eq_prime ?_ ?_
    · exact (Circle.exp_pow_eq_one_iff three_ne_zero).2 ⟨1, by push_cast; ring⟩
    · rw [Ne, Circle.exp_eq_one]
      rintro ⟨n, hn⟩
      have : (3 * n : ℝ) = 1 := by nlinarith [pi_pos]
      have : 3 * n = 1 := by exact_mod_cast this
      omega
  rw [equilateralDirections, natCard_reflectionGroup_exp _ (by simp) (by simp), h]

/-- The directions `1` and `exp(π/√2)` of two sides of a triangle with an angle `π/√2`. -/
def irrationalDirections : Set Circle :=
  (fun k : ℤ => Circle.exp (k * (π / √2))) '' {0, 1}

/-- **A triangle with an angle `π/√2`**: the reflection group is infinite. -/
theorem infinite_reflectionGroup_pi_div_sqrt_two :
    Infinite (reflectionGroup irrationalDirections) := by
  rw [← not_finite_iff_infinite, irrationalDirections,
    finite_iff_finite_rotationSubgroup,
    rotationSubgroup_reflectionGroup_exp _ (by simp) (by simp)]
  intro hfin
  rw [show 2 * (π / √2) = 2 * π * (√2)⁻¹ by ring] at hfin
  exact Circle.isOfFinOrder_exp_two_pi_mul_iff.1 (finite_zpowers.1 hfin)
    (irrational_inv_iff.2 irrational_sqrt_two)

/-! ### The angle criterion -/

/-- The directions of the successive sides of the right triangle with angles `π/2`, `π/8` and
`3π/8`, traversed counterclockwise: they turn by `π/2`, `7π/8` and `5π/8`, the supplements of the
angles. -/
def rightTriangleDirections : Fin 3 → Circle :=
  ![Circle.exp 0, Circle.exp (π / 2), Circle.exp (11 * π / 8)]

/-- **Right triangle with angles `π/2`, `π/8`, `3π/8`**: the turning angles `π/2`, `7π/8`, `5π/8`
have denominators `2, 8, 8`, so `N = 8` and the reflection group has order `16`. -/
theorem natCard_reflectionGroup_rightTriangle :
    Nat.card (reflectionGroup (range rightTriangleDirections)) = 16 := by
  rw [natCard_reflectionGroup_range rightTriangleDirections ![1 / 2, 7 / 8, 5 / 8] fun i => ?_]
  · decide +kernel
  · fin_cases i <;>
      simp only [rightTriangleDirections, finRotate_apply, Fin.isValue, Fin.reduceAdd,
        Fin.reduceFinMk, Matrix.cons_val, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] <;>
      rw [← Circle.exp_neg, ← Circle.exp_add, Circle.exp_eq_exp]
    exacts [⟨0, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩, ⟨-1, by push_cast; ring⟩]

/-- The directions of the successive sides of the L-shaped hexagon with vertices `0`, `2`, `2 + i`,
`1 + i`, `1 + 2i`, `2i`: east, north, west, north, west, south. -/
def lShapeDirections : Fin 6 → Circle :=
  ![Circle.exp 0, Circle.exp (π / 2), Circle.exp π, Circle.exp (π / 2), Circle.exp π,
    Circle.exp (3 * π / 2)]

/-- **L-shaped hexagon**: the sides turn by `π/2` five times and by `-π/2` once, all of
denominator `2`, so `N = 2` and the reflection group has order `4`. -/
theorem natCard_reflectionGroup_lShape :
    Nat.card (reflectionGroup (range lShapeDirections)) = 4 := by
  rw [natCard_reflectionGroup_range lShapeDirections
    ![1 / 2, 1 / 2, -1 / 2, 1 / 2, 1 / 2, 1 / 2] fun i => ?_]
  · decide +kernel
  · fin_cases i <;>
      simp only [lShapeDirections, finRotate_apply, Fin.isValue, Fin.reduceAdd, Fin.reduceFinMk,
        Matrix.cons_val, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] <;>
      rw [← Circle.exp_neg, ← Circle.exp_add, Circle.exp_eq_exp]
    exacts [⟨0, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩,
      ⟨0, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩, ⟨-1, by push_cast; ring⟩]

/-- The directions of the sides of the square with a square hole rotated by `θ`, up to sign: one
per pair of opposite sides. The reflection in a line only depends on its direction up to sign, so
these generate the same reflection group as all eight side directions. -/
def squareWithHoleDirections (θ : ℝ) : Set Circle :=
  {Circle.exp 0, Circle.exp (π / 2), Circle.exp θ, Circle.exp (θ + π / 2)}

/-- **The interior-angle criterion needs simple polygons.** For an angle `θ` that is not a rational
multiple of `π`, the side directions up to sign of a square with a square hole rotated by `θ`
generate an infinite group: the sides of the hole make the angle `θ` with those of the outer square.
Informally, every interior angle of that table is `π/2` or `3π/2`, so for tables with holes the
interior angles do not decide finiteness. -/
theorem infinite_reflectionGroup_squareWithHole {θ : ℝ} (hθ : ∀ q : ℚ, θ ≠ q * π) :
    Infinite (reflectionGroup (squareWithHoleDirections θ)) := by
  rw [← not_finite_iff_infinite, finite_reflectionGroup_iff (by simp [squareWithHoleDirections])]
  intro h
  have := h (Circle.exp θ) (by simp [squareWithHoleDirections]) (Circle.exp 0)
    (by simp [squareWithHoleDirections])
  rw [Circle.exp_zero, inv_one, mul_one, Circle.isOfFinOrder_exp_iff] at this
  obtain ⟨q, hq⟩ := this
  exact hθ q hq

end TauCeti.Examples.ReflectionGroup
