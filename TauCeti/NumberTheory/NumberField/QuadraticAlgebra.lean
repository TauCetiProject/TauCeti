/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.Algebra.Order.Ring.Square
import Mathlib.Data.Rat.Lemmas

/-!
# Quadratic algebras as number fields

A quadratic algebra over a number field whose defining polynomial has no root in the base field
is a number field. The nonsquare hypothesis for an integer parameter transfers to its rational
cast, and holds automatically for a negative integer parameter by the ordered-ring instance
`TauCeti.instFactNotIsSquareNegNatCast`, which this file re-exports.
-/

public section

namespace Rat

/-- A nonsquare integer remains nonsquare in the rationals. -/
instance instFactNotIsSquareIntCast (D : ℤ) [Fact (¬ IsSquare D)] :
    Fact (¬ IsSquare (D : ℚ)) := ⟨Rat.isSquare_intCast_iff.not.mpr Fact.out⟩

end Rat

namespace QuadraticAlgebra

/-- A quadratic algebra over a number field `K` whose defining polynomial has no root in `K` is a
number field. -/
instance instNumberField {K : Type*} [Field K] [NumberField K] {a b : K}
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] : NumberField (QuadraticAlgebra K a b) :=
  NumberField.of_module_finite K _

end QuadraticAlgebra
