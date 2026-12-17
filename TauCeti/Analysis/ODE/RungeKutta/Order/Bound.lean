/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import TauCeti.Analysis.Polynomial.Integral
import TauCeti.NumericalAnalysis.CollocationMoment

/-!
# The order bound for Runge–Kutta methods

An `s`-stage Runge–Kutta method that satisfies the tree conditions through `p` has `p ≤ 2 s`.
The trees of height at most one give the quadrature conditions `B(p)` for the weights `b` and the
nodes `A 𝟙`, so the statement is the degree bound for quadrature rules: if an `s`-point rule
integrates every polynomial of degree less than `p` exactly over `[0, 1]`, then `p ≤ 2 s`, since
the rule vanishes on `x ^ ν ∏ i, (x - c i)` and not all of these polynomials with `ν ≤ s` have
integral zero. The nodes need not be distinct and the weights need not be positive.

## Main results

* `TauCeti.ButcherTableau.SimplifyingB.le_two_mul`: the quadrature conditions `B(p)` of an
  `s`-stage tableau imply `p ≤ 2 s`.
* `TauCeti.ButcherTableau.le_two_mul_of_treeConditions`: the tree conditions through `p` of an
  `s`-stage tableau imply `p ≤ 2 s`.

## References

* J. C. Butcher, *B-Series: Algebraic Analysis of Numerical Methods*, Springer, 2021,
  Section 5.6, p. 202.
-/

public section

open Polynomial Finset

namespace TauCeti

namespace ButcherTableau

variable {s p : ℕ}

/-- **The degree bound for the quadrature rule of a tableau.** If the weights `b` and the nodes
`c` of an `s`-stage tableau satisfy the quadrature conditions `B(p)`, then `p ≤ 2 s`. -/
theorem SimplifyingB.le_two_mul {T : ButcherTableau s} (hB : T.SimplifyingB p) : p ≤ 2 * s := by
  by_contra! hp
  -- For `ν ≤ s` the rule integrates `x ^ ν ∏ i, (x - c i)` exactly, so this integral vanishes.
  refine absurd (collocationMoment_order_le T.c (κ := s + 1) fun ν hν ↦ ?_).1 (by simp)
  have hdeg : (X ^ ν * Lagrange.nodal univ T.c).degree < (p : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow, Lagrange.degree_nodal, card_fin]
    exact_mod_cast (by omega : ν + s < p)
  have hexact := sum_mul_eval_eq_integral_eval (a := 0) (b := 1) (μ := MeasureTheory.volume)
    (s := univ) (w := T.b) (v := T.c) (fun q hq ↦ by simpa using simplifyingB_iff.1 hB q hq) hdeg
  rw [sum_eq_zero fun i hi ↦ by simp [Lagrange.eval_nodal_at_node hi]] at hexact
  simpa [collocationMoment_def, Lagrange.eval_nodal] using hexact.symm

/-- **The order bound.** If an `s`-stage tableau satisfies the tree conditions through `p`, then
`p ≤ 2 s`. No relation between the nodes `c` and the row sums of `A` is assumed. -/
theorem le_two_mul_of_treeConditions (T : ButcherTableau s) (hp : T.TreeConditions p) :
    p ≤ 2 * s := by
  -- The tree conditions do not depend on `c`, so the nodes may be replaced by the row sums of `A`.
  let T' : ButcherTableau s := { T with c := fun i ↦ ∑ j, T.A i j }
  have hp' : T'.TreeConditions p := (treeConditions_congr (T := T) (T' := T') rfl rfl).1 hp
  exact (hp'.simplifyingB fun _ ↦ rfl).le_two_mul

end ButcherTableau

end TauCeti
