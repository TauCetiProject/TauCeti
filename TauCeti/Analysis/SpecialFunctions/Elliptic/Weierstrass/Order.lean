/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Meromorphic.Polynomial

/-!
# The orders of `℘'` and of polynomials in `℘`

Mathlib shows that the Weierstrass function `℘` has a pole of order `2` at every lattice point
(`PeriodPair.order_weierstrassP`). As `℘'` is the derivative of `℘`
(`PeriodPair.deriv_weierstrassP`), `meromorphicOrderAt_deriv_eq_sub_one` gives `℘'` a pole of
order `3` there. So `℘'`, meromorphic on the connected plane, has finite order at every point, and
has no zeros on a punctured neighbourhood of any point.

A nonzero polynomial `p` in `℘` has order `-2 deg p` at every lattice point, and it is analytic off
the lattice. So the elliptic function `p(℘)` has order `2 deg p`.

## Main results

* `PeriodPair.tendsto_sub_sq_mul_weierstrassP`: `(z - l₀)² ℘(z) → 1` at every lattice point `l₀`.
* `PeriodPair.meromorphicOrderAt_derivWeierstrassP`: `℘'` has order `-3` at every lattice point.
* `PeriodPair.eventually_derivWeierstrassP_ne_zero`: `℘'` has no zeros on a punctured
  neighbourhood of any point.
* `PeriodPair.meromorphicOrderAt_eval_weierstrassP`: a nonzero polynomial `p` in `℘` has order
  `-2 deg p` at every lattice point.
* `PeriodPair.ellipticOrder_eval_weierstrassP`: the elliptic function `p(℘)` has order `2 deg p`.
-/

public section

open Filter Polynomial Set
open scoped Topology

namespace PeriodPair

variable (L : PeriodPair) {l₀ : ℂ}

/-- At every lattice point `l₀`, `℘` has a double pole with leading coefficient `1`. The product
`(z - l₀)² ℘(z)` tends to `1` as `z → l₀`, `z ≠ l₀`. -/
theorem tendsto_sub_sq_mul_weierstrassP (hl₀ : l₀ ∈ L.lattice) :
    Tendsto (fun z ↦ (z - l₀) ^ 2 * L.weierstrassP z) (𝓝[≠] l₀) (𝓝 1) := by
  have hc : ContinuousAt
      (fun z ↦ (z - l₀) ^ 2 * L.weierstrassPExcept l₀ z + 1 - (z - l₀) ^ 2 / l₀ ^ 2) l₀ := by
    have := (L.analyticAt_weierstrassPExcept l₀).continuousAt
    fun_prop
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {l₀}ᶜ))
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add,
    zero_div, sub_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  exact (L.ite_eq_one_sub_sq_mul_weierstrassP l₀ hl₀ z).symm.trans (ite_eq_right hz)

/-- The derivative `℘'` of the Weierstrass function has a pole of order `3` at every lattice
point. -/
theorem meromorphicOrderAt_derivWeierstrassP (hl₀ : l₀ ∈ L.lattice) :
    meromorphicOrderAt ℘'[L] l₀ = -3 := by
  rw [← L.deriv_weierstrassP, meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num)
    ((L.order_weierstrassP l₀ hl₀).trans (by decide))]
  decide

/-- `℘'` has no zeros in a punctured neighbourhood of any point: it is meromorphic on the
connected plane and not locally zero at `0`, where it has a pole. -/
theorem eventually_derivWeierstrassP_ne_zero (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, ℘'[L] z ≠ 0 := by
  have hm : MeromorphicOn ℘'[L] Set.univ := meromorphicOn_univ.2 L.meromorphic_derivWeierstrassP
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z₀ trivial)).1 <|
    hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0)
      (Set.mem_univ z₀) ?_
  rw [L.meromorphicOrderAt_derivWeierstrassP (zero_mem _)]
  decide

/-- A nonzero polynomial `p` in `℘` has order `-2 deg p` at every lattice point; this is a pole when
`p` is not constant. -/
theorem meromorphicOrderAt_eval_weierstrassP {P : ℂ[X]} (hP : P ≠ 0) {l : ℂ}
    (hl : l ∈ L.lattice) :
    meromorphicOrderAt (fun z ↦ P.eval (L.weierstrassP z)) l =
      ((-2 * P.natDegree : ℤ) : WithTop ℤ) :=
  TauCeti.meromorphicOrderAt_polynomial_eval (by rw [L.order_weierstrassP l hl]; norm_cast)
    (by norm_num) hP

/-- The order of the elliptic function `p(℘)` is `2 deg p`. If `p` is not constant, the poles of
`p(℘)` are the lattice points, each of order `2 deg p`; if `p` is constant, there are none. -/
@[simp]
theorem ellipticOrder_eval_weierstrassP (P : ℂ[X]) :
    L.ellipticOrder (fun z ↦ P.eval (L.weierstrassP z)) = 2 * P.natDegree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp [ellipticOrder_const]
  have hmo : MeromorphicOn (fun z ↦ P.eval (L.weierstrassP z)) univ :=
    meromorphicOn_univ.2 (L.isEllipticFunction_weierstrassP.polynomial_eval P).meromorphic
  rw [ellipticOrder_def, finsum_mem_def, finsum_eq_single _ 0 fun z hz ↦ ?_]
  · rw [indicator_of_mem (L.self_mem_periodParallelogram 0),
      MeromorphicOn.divisor_apply hmo (mem_univ 0),
      L.meromorphicOrderAt_eval_weierstrassP hP (zero_mem _), WithTop.untop₀_coe]
    omega
  by_cases hzP : z ∈ L.periodParallelogram 0
  · rw [indicator_of_mem hzP, Int.toNat_eq_zero, neg_nonpos,
      MeromorphicOn.divisor_apply hmo (mem_univ z)]
    have hzl : z ∉ L.lattice := fun h ↦ hz <| L.eq_of_mem_periodParallelogram_of_sub_mem_lattice
      hzP (L.self_mem_periodParallelogram 0) (by rwa [sub_zero])
    exact WithTop.untop₀_nonneg.2 ((AnalyticOnNhd.eval_polynomial P _ (mem_univ _)).comp
      (L.analyticOnNhd_weierstrassP z hzl)).meromorphicOrderAt_nonneg
  · rw [indicator_of_notMem hzP]

end PeriodPair
