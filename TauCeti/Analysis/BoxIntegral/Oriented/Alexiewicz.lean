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
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Incompleteness of the Alexiewicz norm

The Alexiewicz norm of a Henstock–Kurzweil integrable function `f` on `[0, 1]` is
`sup_{x ∈ [0, 1]} |∫₀ˣ f|`, the uniform norm of its indefinite integral. We show that the space of
integrable functions modulo almost-everywhere equality is incomplete for this norm. There are
integrable functions `fₙ` whose indefinite integrals converge uniformly on `[0, 1]` to a function
`G` that is the indefinite integral of no function.

The limit `G` is the Cantor function. By the Weierstrass approximation theorem it is a uniform
limit on `[0, 1]` of polynomials `pₙ - pₙ(0)`, which are the indefinite integrals of the
derivatives `pₙ'`. If `G` were the indefinite integral of some `g`, then `g` would agree almost
everywhere with the derivative of `G`, which vanishes almost everywhere, so `G 1` would be the
integral of `0`, contradicting `G 1 = 1`.

## Main results

* `ContinuousOn.exists_tendstoUniformlyOn_henstockPrimitive` gives uniform approximation
  by Henstock–Kurzweil primitives for continuous functions on `[a, b]` vanishing at `a`.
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

/-- Every continuous function on `[a, b]` vanishing at `a` is a uniform limit of indefinite
Henstock–Kurzweil integrals based at `a`. -/
theorem _root_.ContinuousOn.exists_tendstoUniformlyOn_henstockPrimitive {a b : ℝ} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc a b)) (ha : G a = 0) :
    ∃ f F : ℕ → ℝ → ℝ,
      (∀ n, ∀ x ∈ Icc a b, HasHenstockIntervalIntegral (f n) a x (F n x)) ∧
        TendstoUniformlyOn F G atTop (Icc a b) := by
  choose p hp using fun n : ℕ ↦ exists_polynomial_near_of_continuousOn a b G hG
    (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hU : TendstoUniformlyOn (fun n x ↦ (p n).eval x) G atTop (Icc a b) := by
    refine tendstoUniformlyOn_of_dist_le tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n x hx ↦ ?_)
    simpa only [Real.dist_eq] using (hp n x hx).le
  refine ⟨fun n x ↦ (p n).derivative.eval x, fun n x ↦ (p n).eval x - (p n).eval a,
    fun n x _ ↦ ?_, ?_⟩
  · exact hasHenstockIntervalIntegral_of_hasDerivAt_off_countable countable_empty
      (p n).continuous.continuousOn fun y _ ↦ Polynomial.hasDerivAt (p n) y
  · by_cases hab : a ≤ b
    · have h0 := (hU.tendsto_at (left_mem_Icc.2 hab)).tendstoUniformlyOn_const (Icc a b)
      simpa only [ha, sub_zero] using hU.fun_sub h0
    · simp [Icc_eq_empty_of_lt (not_le.mp hab)]

/-- **The Alexiewicz norm is not complete.** There are functions `fₙ` with Henstock–Kurzweil
integrals `Fₙ x` on `[0, x]` for every `x ∈ [0, 1]`, such that `Fₙ` converges uniformly on
`[0, 1]` to a function `G` which is not the indefinite integral on `[0, 1]` of any function. -/
theorem exists_tendstoUniformlyOn_not_henstockPrimitive :
    ∃ (f F : ℕ → ℝ → ℝ) (G : ℝ → ℝ),
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, HasHenstockIntervalIntegral (f n) 0 x (F n x)) ∧
        TendstoUniformlyOn F G atTop (Icc 0 1) ∧
          ¬ ∃ g : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) 1, HasHenstockIntervalIntegral g 0 x (G x) := by
  obtain ⟨f, F, hF, hU⟩ :=
    continuous_cantorFunction.continuousOn.exists_tendstoUniformlyOn_henstockPrimitive
      (a := 0) (b := 1) cantorFunction_zero
  refine ⟨f, F, cantorFunction, hF, hU, ?_⟩
  rintro ⟨g, hg⟩
  have h1 := hasHenstockIntervalIntegral_of_ae_hasDerivAt_henstockPrimitive (g := 0) hg
    (ae_hasDerivAt_cantorFunction.mono fun x hx _ ↦ hx) (right_mem_Icc.2 zero_le_one)
  rw [cantorFunction_one] at h1
  exact one_ne_zero (h1.unique (hasHenstockIntervalIntegral_zero 0 1))

end TauCeti.BoxIntegral
