/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Norms of the values of a multiplicative character

On a monoid with finitely many units, every value of a multiplicative character at a unit has
finite order, so it has norm one in a normed ring whose norm is multiplicative. This is the
multiplicative analogue of Mathlib's `AddChar.norm_apply`, and it generalizes
`DirichletCharacter.unit_norm_eq_one`.

## Main results

* `MulChar.norm_apply_of_isUnit`: `‖χ a‖ = 1` for a unit `a`.
-/

public section

namespace MulChar

/-- On a monoid with finitely many units, the values of a multiplicative character at the units
have norm one. -/
theorem norm_apply_of_isUnit {M R : Type*} [CommMonoid M] [Finite Mˣ] [NormedCommRing R]
    [NormMulClass R] [NormOneClass R] (χ : MulChar M R) {a : M} (ha : IsUnit a) :
    ‖χ a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  exact (χ.toMonoidHom.isOfFinOrder
    (Units.isOfFinOrder_val.mpr (isOfFinOrder_of_finite u))).norm_eq_one

end MulChar
