/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Coeff.IntervalSignVariations
public import TauCeti.Algebra.Polynomial.RealClosed.RuleOfSigns

/-! # Descartes' rule of signs on an interval over a real closed field

Over every ordered field the Descartes bound `Polynomial.intervalSignVariations f a b`, the number
`V_{a,b}(f)` of sign variations of `(y + 1) ^ n f((b y + a) / (y + 1))`, `n = natDegree f`, is at
least the number of roots of `f` in `(a, b)`, counted with multiplicity
(`Polynomial.countP_roots_Ioo_le_intervalSignVariations`). Over a real closed field the difference
is even (`Polynomial.exists_intervalSignVariations_eq_countP_add_two_mul`): for `a ≤ b` the
positive roots of the transformed polynomial correspond to the roots of `f` in `(a, b)`, and
Descartes' rule of signs over a real closed field,
`Polynomial.exists_signVariations_eq_countP_pos_add_two_mul`, applies to it. In particular
`V_{a,b}(f) = 1` isolates exactly one root of `f` in `(a, b)`, which is simple; this is what
makes `V_{a,b}` usable for root isolation by bisection.

Over `ℚ` the parity fails: `X ^ 2 - 2` on `[0, 2]` has `V_{0,2} = 1` and no rational root.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][BPR2006],
  Proposition 10.32.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Descartes' rule of signs on an interval.** Over a real closed field and for `a ≤ b`, the
Descartes bound `V_{a,b}(f)` is the number of roots of `f` in `(a, b)`, counted with multiplicity,
plus a nonnegative even number. -/
theorem exists_intervalSignVariations_eq_countP_add_two_mul (f : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ k : ℕ, intervalSignVariations f a b = f.roots.countP (fun x => a < x ∧ x < b) + 2 * k := by
  rw [intervalSignVariations_def, ← countP_pos_roots_homogSubst f hab]
  exact exists_signVariations_eq_countP_pos_add_two_mul _

/-- Over a real closed field and for `a ≤ b`, a polynomial with Descartes bound `V_{a,b}(f) = 1`
has exactly one root in `(a, b)`, counted with multiplicity; in particular that root is simple. -/
theorem countP_roots_Ioo_eq_one_of_intervalSignVariations_eq_one {f : R[X]} {a b : R}
    (hab : a ≤ b) (hf : intervalSignVariations f a b = 1) :
    f.roots.countP (fun x => a < x ∧ x < b) = 1 := by
  obtain ⟨k, hk⟩ := exists_intervalSignVariations_eq_countP_add_two_mul f hab
  omega

end Polynomial
