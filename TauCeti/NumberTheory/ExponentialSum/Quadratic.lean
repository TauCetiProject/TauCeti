/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar

/-!
# Quadratic exponential sums

For an additive character `ψ` of a finite semiring `F` with values in a semiring `R`, the quadratic
exponential sum is `S(a) = ∑_x ψ(a x²)` (`TauCeti.quadraticExpSum`).

## Main results

* `TauCeti.quadraticExpSum`: the sum `S(a) = ∑_x ψ(a x²)`, with the defining formula
  `TauCeti.quadraticExpSum_def`.
* `TauCeti.quadraticExpSum_one`: `S(1) = ∑_x ψ(x²)`.
* `TauCeti.quadraticExpSum_zero`: `S(0) = q`, with `q` the number of elements of `F`.

For a finite field of odd characteristic, the module
`TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum` compares `S(a)` with the Gauss sum
of the quadratic character.
-/

public section

open Finset

namespace TauCeti

variable {F R : Type*} [Semiring F] [Fintype F] [Semiring R]

/-- The quadratic exponential sum `S(a) = ∑_x ψ(a x²)` of an additive character `ψ` of a finite
semiring `F`. -/
def quadraticExpSum (ψ : AddChar F R) (a : F) : R :=
  ∑ x, ψ (a * x ^ 2)

/-- The defining formula of `TauCeti.quadraticExpSum`. -/
theorem quadraticExpSum_def (ψ : AddChar F R) (a : F) :
    quadraticExpSum ψ a = ∑ x, ψ (a * x ^ 2) :=
  (rfl)

/-- `S(1) = ∑_x ψ(x²)`. -/
theorem quadraticExpSum_one (ψ : AddChar F R) : quadraticExpSum ψ 1 = ∑ x, ψ (x ^ 2) := by
  simp only [quadraticExpSum_def, one_mul]

/-- `S(0) = q`, the number of elements of `F`. -/
@[simp]
theorem quadraticExpSum_zero (ψ : AddChar F R) : quadraticExpSum ψ 0 = Fintype.card F := by
  simp [quadraticExpSum_def]

end TauCeti
