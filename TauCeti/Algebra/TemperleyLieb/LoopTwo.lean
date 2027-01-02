/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.JonesDelta

/-!
# The Jones loop value at a square root of `-1`

The Jones loop value is `2` at a square root of `-1`
(`TauCeti.TemperleyLieb.two_eq_jonesDelta_of_sq_eq_neg_one`). So the Temperley–Lieb category at loop
value `2` has a Kauffman braiding for each square root of `-1`.
-/

public section

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R]

/-- The Jones loop value at `s` is `2` if `s ^ 2 = -1`. -/
theorem two_eq_jonesDelta_of_sq_eq_neg_one {s : Rˣ} (hs : (s : R) ^ 2 = -1) :
    (2 : R) = jonesDelta s := by
  rw [← mul_one s]
  exact eq_jonesDelta_mul_of_add_eq_zero hs jonesDelta_one.symm (add_neg_cancel 2)

end TauCeti.TemperleyLieb
