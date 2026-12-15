/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.AdicCompletion

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic

/-!
# Coefficient change on adic completions of polynomial rings

Over `𝔽_2` the polynomial `X - 1` is `X + 1`, so reduction modulo two maps the `(X - 1)`-adic
completion of `ℤ[X]` to the `(X + 1)`-adic completion of `𝔽_2[X]`. This map sends `X - 1` to
`X + 1` and kills `2`.
-/

public section

open Polynomial

namespace TauCeti.Examples

/-- Reduction modulo two from the `(X - 1)`-adic completion of `ℤ[X]` to the `(X + 1)`-adic
completion of `𝔽_2[X]` sends `X - 1` to `X + 1`. -/
example : adicCompletionMap (Int.castRingHom (ZMod 2)) (f := X - 1) (f' := X + 1)
    (dvd_of_eq (by simp [CharTwo.sub_eq_add])) (AdicCompletion.of _ _ (X - 1)) =
      AdicCompletion.of _ _ (X + 1) := by
  rw [adicCompletionMap_of, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    CharTwo.sub_eq_add]

/-- The same map kills `2`. -/
example : adicCompletionMap (Int.castRingHom (ZMod 2)) (f := X - 1) (f' := X + 1)
    (dvd_of_eq (by simp [CharTwo.sub_eq_add])) (AdicCompletion.of _ _ 2) = 0 := by
  simp [CharTwo.two_eq_zero]

end TauCeti.Examples
