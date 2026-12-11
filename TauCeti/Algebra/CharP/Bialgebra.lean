/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
# The exponential characteristic of a bialgebra

The structure map `R → A` of a bialgebra `A` over a commutative semiring `R` is injective, because
the counit is a retraction of it (`Bialgebra.algebraMap_injective`). Hence `A` has the same
exponential characteristic as `R`. This applies in particular to the tensor square `A ⊗[R] A`,
the target of the comultiplication, which is again a bialgebra over `R`.

## Main results

* `TauCeti.expChar_of_bialgebra`: a bialgebra over a semiring of exponential characteristic `p`
  has exponential characteristic `p`.
-/

public section

namespace TauCeti

/-- A bialgebra `A` over a commutative semiring `R` of exponential characteristic `p` has
exponential characteristic `p`, because its structure map `R → A` is injective. -/
theorem expChar_of_bialgebra (R : Type*) {A : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] (p : ℕ) [ExpChar R p] : ExpChar A p :=
  expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) A) p

end TauCeti
