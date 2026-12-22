/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Unique division from a homomorphism of a characteristic-zero division semiring

Any module over a semiring receiving a ring homomorphism from a characteristic-zero division
semiring has unique division (`HasUniqueDiv.of_ringHom`).

## Main results

* `HasUniqueDiv.of_ringHom`: a module over a semiring `R` with a ring homomorphism `k →+* R` from
  a characteristic-zero division semiring `k` has unique division.
-/

public section

/-- If a characteristic-zero division semiring maps into a semiring `R` acting on an additive
commutative monoid `M`, then `M` has unique division. -/
lemma HasUniqueDiv.of_ringHom {k R M : Type*} [DivisionSemiring k] [CharZero k] [Semiring R]
    [AddCommMonoid M] [Module R M] (ρ : k →+* R) : HasUniqueDiv M := by
  let := Module.compHom M ρ
  exact .of_isTorsionFree k M
