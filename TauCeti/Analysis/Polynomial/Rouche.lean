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
root multiplicity (`Polynomial.analyticOrderAt_eval`), so the count over a set is the number of
roots of the polynomial in that set, with multiplicity. This file records that translation and
the resulting form of Rouché's theorem for complex polynomials, which locates roots by comparing
a polynomial with a dominant term on a circle.

## Main results

* `Polynomial.analyticOrderNatAt_eval`: the analytic order of a polynomial function at a point,
  as a natural number, is the root multiplicity there; this includes the zero polynomial, whose
  order `⊤` is sent to `0`.
* `Polynomial.finsum_mem_analyticOrderNatAt_eval`: summed over a set, these orders give the number
  of roots in the set, counted with multiplicity.
* `Polynomial.card_filter_roots_add_eq_of_norm_lt`: if `‖q z‖ < ‖p z‖` on the circle of radius
  `R` about `c`, then `p + q` and `p` have the same number of roots in the open disc `ball c R`,
  counted with multiplicity.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 4.
-/

public section

open Metric

namespace Polynomial

/-- The analytic order of a polynomial function at a point, as a natural number, is the
multiplicity of the point as a root. For the zero polynomial both sides are `0`. -/
@[simp]
theorem analyticOrderNatAt_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] (p : 𝕜[X]) (a : 𝕜) :
    analyticOrderNatAt (fun t ↦ p.eval t) a = p.rootMultiplicity a := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [eval_zero, rootMultiplicity_zero, analyticOrderNatAt]
    rw [← Pi.zero_def, analyticOrderAt_zero, ENat.toNat_top]
  · rw [analyticOrderNatAt, analyticOrderAt_eval hp, ENat.toNat_natCast]

/-- The analytic orders of a polynomial function, summed over a set, count the roots of the
polynomial in that set with multiplicity. For the zero polynomial both sides are `0`. -/
theorem finsum_mem_analyticOrderNatAt_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] (p : 𝕜[X])
    (s : Set 𝕜) [DecidablePred (· ∈ s)] :
    ∑ᶠ z ∈ s, analyticOrderNatAt (fun t ↦ p.eval t) z = (p.roots.filter (· ∈ s)).card := by
  classical
  simp_rw [analyticOrderNatAt_eval, ← count_roots]
  rw [finsum_mem_eq_sum_of_subset (t := (p.roots.filter (· ∈ s)).toFinset)]
  · rw [← Multiset.toFinset_sum_count_eq]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Multiset.count_filter_of_pos (Multiset.of_mem_filter (Multiset.mem_toFinset.1 hz))]
  · rintro z ⟨hzs, hz⟩
    simpa [Multiset.mem_filter, hzs] using Multiset.count_ne_zero.1 hz
  · intro z hz
    exact Multiset.of_mem_filter (Multiset.mem_toFinset.1 hz)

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
