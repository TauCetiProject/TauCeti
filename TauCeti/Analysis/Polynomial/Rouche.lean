/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Rouché's theorem for polynomials

Rouché's theorem `TauCeti.rouche_add` compares the zeros of two holomorphic functions on a disc,
counted by their analytic orders. For polynomial functions the analytic order at a point is the
root multiplicity, so the count over a set is the number of roots of the polynomial in that set,
with multiplicity (`Polynomial.finsum_mem_analyticOrderNatAt_eval`). This file records the
resulting form of Rouché's theorem for complex polynomials, which locates roots by comparing a
polynomial with a dominant term on a circle.

## Main results

* `Polynomial.card_filter_roots_add_eq_of_norm_lt`: if `‖q z‖ < ‖p z‖` on the circle of radius
  `R` about `c`, then `p + q` and `p` have the same number of roots in the open disc `ball c R`,
  counted with multiplicity.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 4.
-/

public section

open Metric

namespace Polynomial

open scoped Classical in
/-- **Rouché's theorem for complex polynomials.** If `‖q z‖ < ‖p z‖` at every point of the circle
of radius `R` about `c`, then `p + q` and `p` have the same number of roots in the open disc
`ball c R`, counted with multiplicity. -/
theorem card_filter_roots_add_eq_of_norm_lt {p q : ℂ[X]} {c : ℂ} {R : ℝ}
    (h : ∀ z ∈ sphere c R, ‖q.eval z‖ < ‖p.eval z‖) :
    ((p + q).roots.filter (· ∈ ball c R)).card = (p.roots.filter (· ∈ ball c R)).card := by
  have hp : AnalyticOnNhd ℂ (fun z ↦ p.eval z) (closedBall c R) :=
    fun z _ ↦ AnalyticOnNhd.eval_polynomial p z (Set.mem_univ z)
  have hq : AnalyticOnNhd ℂ (fun z ↦ q.eval z) (closedBall c R) :=
    fun z _ ↦ AnalyticOnNhd.eval_polynomial q z (Set.mem_univ z)
  have key := TauCeti.rouche_add hp hq h
  simp_rw [← eval_add] at key
  rw [finsum_mem_analyticOrderNatAt_eval, finsum_mem_analyticOrderNatAt_eval] at key
  exact key.symm

end Polynomial
