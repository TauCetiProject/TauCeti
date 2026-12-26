/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.BoxIntegral.Oriented.Calculus
import TauCeti.Analysis.BoxIntegral.Oriented.Measurable
import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Incompleteness of the Alexiewicz norm

The Alexiewicz norm of a Henstock–Kurzweil integrable function `f` on `[0, 1]` is
`sup_{x ∈ [0, 1]} |∫₀ˣ f|`, the uniform norm of its indefinite integral. We show that the space of
integrable functions is not complete for this norm: there are integrable functions `fₙ` whose
indefinite integrals converge uniformly on `[0, 1]` to a function `G` that is the indefinite
integral of no function.

The limit `G` is the Cantor function. By the Weierstrass approximation theorem it is a uniform
limit on `[0, 1]` of polynomials `pₙ - pₙ(0)`, which are the indefinite integrals of the
derivatives `pₙ'`. If `G` were the indefinite integral of some `g`, then `g` would agree almost
everywhere with the derivative of `G`, which vanishes almost everywhere, so `G 1` would be the
integral of `0`, contradicting `G 1 = 1`.

## Main results

* `TauCeti.BoxIntegral.exists_tendstoUniformlyOn_not_henstockPrimitive`: a sequence of indefinite
  Henstock–Kurzweil integrals on `[0, 1]` converging uniformly on `[0, 1]` to a function that is
  the indefinite integral of no function.

## References

* A. Alexiewicz, *Linear functionals on Denjoy-integrable functions*, Colloq. Math. 1 (1948),
  289–293.
-/

public section

open Set Filter Topology Polynomial MeasureTheory

namespace TauCeti.BoxIntegral

/-- **The Alexiewicz norm is not complete.** There are functions `fₙ` with Henstock–Kurzweil
integrals `Fₙ x` on `[0, x]` for every `x ∈ [0, 1]`, such that `Fₙ` converges uniformly on
`[0, 1]` to a function `G` which is not the indefinite integral on `[0, 1]` of any function. -/
theorem exists_tendstoUniformlyOn_not_henstockPrimitive :
    ∃ (f F : ℕ → ℝ → ℝ) (G : ℝ → ℝ),
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, HasHenstockIntervalIntegral (f n) 0 x (F n x)) ∧
        TendstoUniformlyOn F G atTop (Icc 0 1) ∧
          ¬ ∃ g : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) 1, HasHenstockIntervalIntegral g 0 x (G x) := by
  choose p hp using fun n : ℕ ↦ exists_polynomial_near_of_continuousOn 0 1 cantorFunction
    continuous_cantorFunction.continuousOn (1 / (n + 1)) Nat.one_div_pos_of_nat
  -- the polynomials `pₙ` converge uniformly to the Cantor function on `[0, 1]`
  have hU : TendstoUniformlyOn (fun n x ↦ (p n).eval x) cantorFunction atTop (Icc 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    rw [Real.dist_eq, abs_sub_comm]
    refine (hp n x hx).trans_le (hN.le.trans' ?_)
    gcongr
  refine ⟨fun n x ↦ (p n).derivative.eval x, fun n x ↦ (p n).eval x - (p n).eval 0,
    cantorFunction, fun n x _ ↦ ?_, ?_, ?_⟩
  · exact hasHenstockIntervalIntegral_of_hasDerivAt_off_countable countable_empty
      (p n).continuous.continuousOn fun y _ ↦ Polynomial.hasDerivAt (p n) y
  · have h0 :=
      (hU.tendsto_at (left_mem_Icc.2 zero_le_one)).tendstoUniformlyOn_const (Icc (0 : ℝ) 1)
    simpa only [cantorFunction_zero, sub_zero] using hU.fun_sub h0
  · rintro ⟨g, hg⟩
    have h1 := hasHenstockIntervalIntegral_of_ae_hasDerivAt_henstockPrimitive (g := 0) hg
      (ae_hasDerivAt_cantorFunction.mono fun x hx _ ↦ hx) (right_mem_Icc.2 zero_le_one)
    rw [cantorFunction_one] at h1
    exact one_ne_zero (h1.unique (hasHenstockIntervalIntegral_zero 0 1))

end TauCeti.BoxIntegral
