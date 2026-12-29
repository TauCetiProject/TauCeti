/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import TauCeti.NumericalAnalysis.CollocationMoment

/-!
# The order bound for Runge–Kutta methods

An `s`-stage Runge–Kutta method that satisfies the tree conditions through `p` has `p ≤ 2 s`.
The trees of height at most one give the quadrature conditions `B(p)` for the weights `b` and the
nodes `A 𝟙`, so the statement follows from the degree bound `TauCeti.quadrature_order_le` for
quadrature rules: if an `s`-point rule integrates every polynomial of degree less than `p` exactly
over `[0, 1]`, then `p ≤ 2 s`. The nodes need not be distinct and the weights need not be
positive.

An explicit tableau obeys the sharper bound `p ≤ s`. The tall tree with `k + 1` vertices has the
condition `bᵀ A ^ k 𝟙 = 1 / (k + 1)!`, and the matrix `A` of an explicit tableau with `s` stages
is nilpotent, `A ^ s = 0`, so the condition fails for `k = s`.

## Main results

* `TauCeti.ButcherTableau.SimplifyingB.le_two_mul`: the quadrature conditions `B(p)` of an
  `s`-stage tableau imply `p ≤ 2 s`.
* `TauCeti.ButcherTableau.le_two_mul_of_treeConditions`: the tree conditions through `p` of an
  `s`-stage tableau imply `p ≤ 2 s`.
* `TauCeti.ButcherTableau.le_of_treeConditions_of_isExplicit`: the tree conditions through `p` of
  an explicit `s`-stage tableau imply `p ≤ s`.

## References

* J. C. Butcher, *B-Series: Algebraic Analysis of Numerical Methods*, Springer, 2021,
  Section 5.6, p. 202.
* J. C. Butcher, *Runge–Kutta methods*, Scholarpedia **2**(9):3147, 2007, section Explicit
  Runge–Kutta methods, for the bound `p ≤ s` of explicit methods.
-/

public section

namespace TauCeti

namespace ButcherTableau

variable {s p : ℕ}

/-- **The degree bound for the quadrature rule of a tableau.** If the weights `b` and the nodes
`c` of an `s`-stage tableau satisfy the quadrature conditions `B(p)`, then `p ≤ 2 s`. -/
theorem SimplifyingB.le_two_mul {T : ButcherTableau s} (hB : T.SimplifyingB p) : p ≤ 2 * s :=
  quadrature_order_le (simplifyingB_iff.1 hB)

/-- **The order bound.** If an `s`-stage tableau satisfies the tree conditions through `p`, then
`p ≤ 2 s`. No relation between the nodes `c` and the row sums of `A` is assumed. -/
theorem le_two_mul_of_treeConditions (T : ButcherTableau s) (hp : T.TreeConditions p) :
    p ≤ 2 * s := by
  -- The tree conditions do not depend on `c`, so the nodes may be replaced by the row sums of `A`.
  let T' : ButcherTableau s := { T with c := fun i ↦ ∑ j, T.A i j }
  have hp' : T'.TreeConditions p := (treeConditions_congr (T := T) (T' := T') rfl rfl).1 hp
  exact (hp'.simplifyingB fun _ ↦ rfl).le_two_mul

/-- **The order bound for explicit tableaux.** If an explicit `s`-stage tableau satisfies the tree
conditions through `p`, then `p ≤ s`: the condition `bᵀ A ^ s 𝟙 = 1 / (s + 1)!` of the tall tree
with `s + 1` vertices fails, since `A ^ s = 0`. -/
theorem le_of_treeConditions_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit)
    (hp : T.TreeConditions p) : p ≤ s := by
  by_contra! hsp
  have h := hp.dotProduct_pow_mulVec_one hsp
  rw [hT.pow_eq_zero, Matrix.zero_mulVec, dotProduct_zero, eq_comm] at h
  exact one_div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (s + 1))) h

end ButcherTableau

end TauCeti
