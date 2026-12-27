/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# A nonzero polynomial is nonzero almost everywhere

A nonzero polynomial in one variable over an integral domain has finitely many roots, so it does not
vanish at almost every point, for a measure without atoms. The points may be the values of an
injective function, for instance the real numbers as points of `ℂ`. The analogue for several
variables is `MvPolynomial.measure_pi_setOfPred_eval_eq_zero`.

## Main statements

* `Polynomial.ae_eval_ne_zero`: if `p ≠ 0` and `e` is injective, then `p.eval (e t) ≠ 0` for almost
  every `t`.
-/

public section

open MeasureTheory

namespace Polynomial

/-- A nonzero polynomial does not vanish at `e t` for almost every `t`, if `e` is injective and the
measure has no atoms. -/
theorem ae_eval_ne_zero {α R : Type*} [CommRing R] [IsDomain R] {_ : MeasurableSpace α}
    {μ : Measure α} [NullSingletonClass μ] {p : R[X]} (hp : p ≠ 0) {e : α → R}
    (he : Function.Injective e) : ∀ᵐ t ∂μ, p.eval (e t) ≠ 0 := by
  simpa [IsRoot.def] using
    ((finite_setOfPred_isRoot hp).preimage he.injOn).countable.ae_notMem μ

end Polynomial
