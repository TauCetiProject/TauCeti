/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The golden ratio in `ℚ(√5)`

This file defines the golden ratio `φ = (1 + √5) / 2` as an element of the quadratic algebra
`QuadraticAlgebra ℚ 5 0`, a model of the field `ℚ(√5)`, and proves its quadratic equation. The
Galois conjugation of `ℚ(√5)` is the operation `star`; it sends `φ` to `1 - φ`.

The real number of this name is `Real.goldenRatio` in Mathlib.

## Main definitions

* `TauCeti.QuadraticAlgebra.goldenRatioSqrtFive`: the golden ratio in `QuadraticAlgebra ℚ 5 0`.

## Main results

* `TauCeti.QuadraticAlgebra.goldenRatioSqrtFive_sq`: `φ² = φ + 1`.
* `TauCeti.QuadraticAlgebra.star_goldenRatioSqrtFive`: the conjugate of `φ` is `1 - φ`.
-/

public section

namespace TauCeti.QuadraticAlgebra

/-- The golden ratio `φ = (1 + √5) / 2` in `ℚ(√5)`. -/
def goldenRatioSqrtFive : QuadraticAlgebra ℚ 5 0 := ⟨1 / 2, 1 / 2⟩

/-- The rational part of the golden ratio is `1 / 2`. -/
@[simp]
theorem re_goldenRatioSqrtFive : goldenRatioSqrtFive.re = 1 / 2 := (rfl)

/-- The coefficient of `√5` in the golden ratio is `1 / 2`. -/
@[simp]
theorem im_goldenRatioSqrtFive : goldenRatioSqrtFive.im = 1 / 2 := (rfl)

/-- The golden ratio satisfies `φ² = φ + 1`. -/
theorem goldenRatioSqrtFive_sq : goldenRatioSqrtFive ^ 2 = goldenRatioSqrtFive + 1 := by
  ext <;> norm_num [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The inverse of the golden ratio is `φ - 1`. -/
theorem goldenRatioSqrtFive_mul_sub_one : goldenRatioSqrtFive * (goldenRatioSqrtFive - 1) = 1 := by
  linear_combination goldenRatioSqrtFive_sq

/-- The Galois conjugate of the golden ratio is `1 - φ`. -/
@[simp]
theorem star_goldenRatioSqrtFive : star goldenRatioSqrtFive = 1 - goldenRatioSqrtFive := by
  ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The two roots `φ - 1` and `-φ` of `x² + x = 1` in `ℚ(√5)` are different. -/
theorem goldenRatioSqrtFive_sub_one_ne_neg : goldenRatioSqrtFive - 1 ≠ -goldenRatioSqrtFive :=
  fun h ↦ by
    have := congrArg QuadraticAlgebra.im h
    norm_num [QuadraticAlgebra.im_one] at this

end TauCeti.QuadraticAlgebra
