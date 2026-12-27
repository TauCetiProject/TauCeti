/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Boolean rings

This file records that `2 = 0` in a Boolean ring, `BooleanRing.two_eq_zero`. A Boolean ring need
not have characteristic two, since the zero ring is Boolean, so this does not follow from a
`CharP` instance.
-/

public section

namespace BooleanRing

variable {R : Type*} [BooleanRing R]

-- For the use of `scoped` rather than `simp`, see library note [Simp lemmas with weak keys]
/-- `2 = 0` in a Boolean ring. -/
@[scoped simp]
theorem two_eq_zero : (2 : R) = 0 :=
  one_add_one_eq_two.symm.trans (add_self 1)

end BooleanRing
