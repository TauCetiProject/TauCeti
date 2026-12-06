/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Polynomial evaluation along injective ring homomorphisms

An injective ring homomorphism preserves and reflects polynomial annihilation.

## Main results

* `Polynomial.eval₂_comp_eq_zero_iff_of_injective`: if `f : S →+* S'` is injective, then
  `p.eval₂ (f.comp c) (f x) = 0 ↔ p.eval₂ c x = 0`.
-/

public section

namespace Polynomial

/-- An injective ring homomorphism preserves and reflects annihilation by a polynomial. -/
theorem eval₂_comp_eq_zero_iff_of_injective {R S S' : Type*} [Semiring R] [Semiring S]
    [Semiring S'] {f : S →+* S'} (hf : Function.Injective f) (c : R →+* S) (x : S) (p : R[X]) :
    p.eval₂ (f.comp c) (f x) = 0 ↔ p.eval₂ c x = 0 := by
  rw [← hom_eval₂ p c f x, map_eq_zero_iff f hf]

end Polynomial
