/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# Integer polynomials evaluated modulo `m`

An integer polynomial `f` evaluated at a point `c` of `(ℤ/m)^σ` vanishes exactly when `m` divides
the integer value of `f` at the canonical representatives `(c i).val` of the coordinates. This is
`MvPolynomial.aeval_intCast_eq_intCast_eval` followed by `ZMod.intCast_zmod_eq_zero_iff_dvd`; it
turns a count of residue tuples at which `f` vanishes modulo `m` into a divisibility condition on
integral lifts.

This sits apart from `TauCeti.Algebra.MvPolynomial.Eval` so that the many importers of that file
do not also import `ZMod`.

## Main results

* `MvPolynomial.aeval_eq_zero_iff_dvd_eval_val`: `f(c) = 0` in `ZMod m` if and only if `m` divides
  `f((c i).val)` in `ℤ`.
-/

public section

namespace MvPolynomial

/-- An integer polynomial vanishes at a point `c` of `(ℤ/m)^σ` exactly when `m` divides its value
at the canonical integral representatives `(c i).val` of the coordinates. -/
theorem aeval_eq_zero_iff_dvd_eval_val {σ : Type*} {m : ℕ} [NeZero m] (c : σ → ZMod m)
    (f : MvPolynomial σ ℤ) :
    aeval c f = 0 ↔ (m : ℤ) ∣ eval (fun i ↦ ((c i).val : ℤ)) f := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← aeval_intCast_eq_intCast_eval]
  simp

end MvPolynomial
