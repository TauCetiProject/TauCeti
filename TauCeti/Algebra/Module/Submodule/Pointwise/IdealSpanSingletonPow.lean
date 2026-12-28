/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Powers of a principal ideal acting on a submodule

The `n`-th power of the principal ideal `(r)` acts on a submodule `N` as the scalar `r ^ n`:
`(r) ^ n • N = r ^ n • N` (`Submodule.ideal_span_singleton_pow_smul`). This is Mathlib's
`Submodule.ideal_span_singleton_smul` for the ideal `(r) ^ n = (r ^ n)`. It rewrites the levels
`(r) ^ n • ⊤` of the `(r)`-adic filtration as `r ^ n • ⊤`.

## Main results

* `Submodule.ideal_span_singleton_pow_smul`: `(r) ^ n • N = r ^ n • N`.
-/

public section

open Pointwise

namespace Submodule

/-- The `n`-th power of the principal ideal `(r)` acts on a submodule as the scalar `r ^ n`. -/
theorem ideal_span_singleton_pow_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (r : R) (n : ℕ) (N : Submodule R M) :
    (Ideal.span {r} ^ n : Ideal R) • N = r ^ n • N := by
  rw [Ideal.span_singleton_pow, ideal_span_singleton_smul]

end Submodule
