/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Polynomial.Irreducible.Basic

/-!
# Irreducibility from a single complex root outside the open unit disc

The strict and equality forms of Perron's criterion share an integral factorization argument.
For the map `Int.castRingHom ℂ`, splitting is automatic and each divisor of a nonzero integer
has complex norm at least one. Thus the general root-count criterion applies to monic integer
polynomials with nonzero constant coefficient.

## References

* V. V. Prasolov, *Polynomials* (Russian edition, 2003), Chapter 2, §7.2, Theorem 7.2(a),
  integral-factor argument, pp. 68–69.
-/

public section

namespace Polynomial

/-- A monic integer polynomial with nonzero constant coefficient is irreducible if precisely
one complex root lies outside the open unit disc, counted with multiplicity.

The root-count hypothesis already implies positive degree. In particular, this applies to
degree-one polynomials, and counts repeated roots with their full multiplicity. -/
theorem Monic.irreducible_of_card_filter_complex_roots_one_le_norm_eq_one
    {f : ℤ[X]} (hf : f.Monic) (hzero : f.coeff 0 ≠ 0)
    (hcount : ((f.map (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 ≤ ‖z‖).card = 1) :
    Irreducible f :=
  hf.irreducible_of_card_filter_roots_map_one_le_norm_eq_one (IsAlgClosed.splits _)
    (fun a ha ↦ by
      rw [eq_intCast, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (ne_zero_of_dvd_ne_zero hzero ha))
    hcount

end Polynomial
