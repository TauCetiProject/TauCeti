/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.CharP.Algebra

/-!
# Characteristic of a monoid algebra

The coefficient embedding preserves and reflects vanishing of natural numbers, even when
the multiplication on the indices is only unital.
-/

public section

namespace MonoidAlgebra

/-- A monoid algebra has the characteristic of its coefficient semiring. -/
instance {R G : Type*} [Semiring R] [MulOneClass G] {p : ℕ} [CharP R p] :
    CharP (MonoidAlgebra R G) p :=
  charP_of_injective_ringHom (f := singleOneRingHom) single_right_injective p

end MonoidAlgebra
