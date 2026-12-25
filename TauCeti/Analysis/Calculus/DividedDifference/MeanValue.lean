/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DividedDifference.Basic
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.Order.Fin.Clamp
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Spline.BSpline.Integral
import TauCeti.Analysis.Spline.BSpline.PeanoKernel

/-!
# The mean value theorem for divided differences

On nondecreasing real nodes `x₀ ≤ ⋯ ≤ xₙ`, the divided difference of a function of class `C^n`
near `[x₀, xₙ]` is a value of its normalized derivative: `[x₀, …, xₙ] f = f⁽ⁿ⁾(ξ) / n!` for some
`ξ ∈ [x₀, xₙ]`. The nodes may repeat.

## Main results

* `TauCeti.exists_dividedDifference_eq_iteratedDeriv`: the mean value theorem for divided
  differences on nondecreasing nodes.

## Implementation notes

If `x₀ = xₙ` the nodes are all equal and the divided difference is `f⁽ⁿ⁾(x₀) / n!` by
definition. Otherwise the Peano-kernel form `Monotone.dividedDifference_eq_integral_bSpline`
writes the divided difference as the integral of `f⁽ⁿ⁾` against the B-spline with knots
`x₀, …, xₙ`, divided by `(n - 1)! (xₙ - x₀)`. The B-spline is nonnegative with integral
`(xₙ - x₀) / n` (`Monotone.integral_bSpline`), so the first mean value theorem for integrals
(`exists_eq_const_mul_setIntegral_of_nonneg`) gives `ξ`. This route needs neither Rolle's
theorem with multiplicities nor the continuity of divided differences in the nodes.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 4,
  property (e) and (7.4), p. 120.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 2.51, (2.93), p. 47.
-/

public section

open Set MeasureTheory

namespace TauCeti

/-- **The mean value theorem for divided differences.** If the nodes `x₀ ≤ ⋯ ≤ xₙ` are
nondecreasing and `f` is of class `C^n` on an open set containing `[x₀, xₙ]`, then
`[x₀, …, xₙ] f = f⁽ⁿ⁾(ξ) / n!` for some `ξ ∈ [x₀, xₙ]`. -/
theorem exists_dividedDifference_eq_iteratedDeriv (f : ℝ → ℝ) (n : ℕ) {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {U : Set ℝ} (hU : IsOpen U) (hxU : Icc (x 0) (x (Fin.last n)) ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ ξ ∈ Icc (x 0) (x (Fin.last n)),
      dividedDifference f n x = iteratedDeriv n f ξ / n.factorial := by
  rcases (hx (Fin.zero_le (Fin.last n))).eq_or_lt with heq | hlt
  · exact ⟨x 0, left_mem_Icc.2 heq.le, dividedDifference_of_last_eq f heq.symm⟩
  rcases n with _ | m
  · rw [Fin.last_zero] at hlt
    exact (lt_irrefl _ hlt).elim
  -- Extend the nodes to a knot sequence that is constant from the index `m + 1` on.
  set t : ℕ → ℝ := fun j => x (Fin.clamp j (m + 1)) with ht_def
  have ht : Monotone t := hx.comp Fin.clamp_monotone
  have htx : (fun j : Fin (m + 2) => t (0 + j)) = x := by
    funext j
    simp only [ht_def, zero_add]
    exact congrArg x (Fin.ext (by simp [Nat.min_eq_left (Nat.lt_succ_iff.1 j.is_lt)]))
  have ht0 : t 0 = x 0 := congrArg x (Fin.ext (by simp))
  have htl : t (0 + m + 1) = x (Fin.last (m + 1)) :=
    congrArg x (Fin.clamp_eq_last _ _ (by omega))
  set a := x 0
  set b := x (Fin.last (m + 1))
  have hpeano := ht.dividedDifference_eq_integral_bSpline m 0 (by rwa [ht0, htl]) f hU
    (by rwa [ht0, htl]) hf
  rw [htx, ht0, htl] at hpeano
  -- The first mean value theorem for the integral against the nonnegative B-spline.
  have hcont : ContinuousOn (iteratedDeriv (m + 1) f) (Icc a b) :=
    ((hf.of_le (by simp)).iteratedDeriv_of_isOpen (m := 0) hU).continuousOn.mono hxU
  have hint : IntegrableOn (bSpline t m 0) (Icc a b) := (integrable_bSpline t m 0).integrableOn
  obtain ⟨ξ, hξ, hmean⟩ := exists_eq_const_mul_setIntegral_of_nonneg (isConnected_Icc hlt.le)
    measurableSet_Icc hcont hint (hint.continuousOn_mul hcont isCompact_Icc)
    (fun y _ => bSpline_nonneg ht m 0 y)
  refine ⟨ξ, hξ, ?_⟩
  have hmass : ∫ y in Icc a b, bSpline t m 0 y = (b - a) / (m + 1) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      bSpline_eq_zero_of_notMem ht m 0 fun hy' => by
        rw [ht0, htl] at hy'
        exact hy (Ico_subset_Icc_self hy'),
      ht.integral_bSpline, htl, ht0]
  rw [hpeano, intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc, hmean,
    hmass, Nat.factorial_succ]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hlt.ne'
  push_cast
  field_simp

end TauCeti
