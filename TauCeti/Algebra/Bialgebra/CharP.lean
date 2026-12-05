/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The characteristic of a bialgebra

The structure map `R → A` of an `R`-bialgebra `A` is split by the counit, hence injective
(`Bialgebra.algebraMap_injective`). So a bialgebra over a base of characteristic `p` has
characteristic `p` as well. Applied to the tensor square of a bialgebra, which is again a
bialgebra, this says that the freshman's dream holds there, which is how Frobenius maps of
coordinate bialgebras are shown to respect comultiplication.

## Main declarations

* `TauCeti.Bialgebra.charP`: a bialgebra over a base of characteristic `p` has characteristic `p`.
-/

public section

namespace TauCeti.Bialgebra

variable (R : Type*) (A : Type*) [CommSemiring R] [Semiring A] [_root_.Bialgebra R A]

/-- A bialgebra over a base of characteristic `p` has characteristic `p`: its structure map is
injective, being split by the counit.

This is not an instance: the base ring `R` does not occur in the goal `CharP A p`. -/
theorem charP (p : ℕ) [CharP R p] : CharP A p :=
  charP_of_injective_algebraMap (_root_.Bialgebra.algebraMap_injective (R := R) A) p

end TauCeti.Bialgebra
