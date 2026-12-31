/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.DividedDifference.Leibniz
import TauCeti.Analysis.Spline.BSpline.DividedDifference
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.TruncatedPower
import TauCeti.Order.Fin.Basic

/-!
# Integral of a B-spline

For nondecreasing knots, `Monotone.integral_bSpline` gives the integral of a normalized
B-spline as the length of its knot span divided by its order.
These masses give the weights for comparing spline norms with coefficient norms.

For arbitrary knots and any measure finite on compact sets, `TauCeti.memLp_bSpline` gives
membership in every `Lᵖ`, in particular integrability (`TauCeti.integrable_bSpline`).

We use `TauCeti.bSpline_eq_dividedDifference` to write the spline as a difference of two
divided differences of truncated powers. Integrating in the breakpoint gives divided differences
of a shifted monomial. The final divided difference is one by
`Monotone.dividedDifference_sub_pow_eq_one`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5, p. 146.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- For nondecreasing knots the integral of a normalized B-spline is its knot span
divided by its order, including when the span is zero. -/
@[simp↓] theorem _root_.Monotone.integral_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) :
    (∫ x, bSpline t k i x) = (t (i + k + 1) - t i) / (k + 1) := by
  have h (j : ℕ) (hj : i ≤ j) (hj' : j ≤ i + 1) :=
    integrableOn_and_integral_dividedDifference_truncatedPower (le_refl k)
      (τ := fun l => t (j + l))
      (a := t i) (b := t (i + k + 1)) (fun l => ⟨ht (by omega), ht (by omega)⟩)
  obtain ⟨hit, het⟩ := h (i + 1) (Nat.le_succ i) le_rfl
  obtain ⟨hii, hei⟩ := h i le_rfl (Nat.le_succ i)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => bSpline_eq_zero_of_notMem ht k i hx)]
  simp_rw [bSpline_eq_dividedDifference ht, fun_ite_eq_truncatedPower,
    sub_mul_dividedDifference_succ_comp_add _ ht]
  rw [integral_sub hit.integrable hii.integrable, het, hei, ← sub_div,
    ← sub_mul_dividedDifference_succ_comp_add _ ht]
  rw [(ht.comp_add_val i (k + 2)).dividedDifference_sub_pow_eq_one (t i), mul_one]

/-- For arbitrary knots, a B-spline belongs to every `Lᵖ` for any measure finite on compact sets. -/
theorem memLp_bSpline (t : ℕ → ℝ) (k i : ℕ) (p : ENNReal) {μ : Measure ℝ}
    [IsFiniteMeasureOnCompacts μ] : MemLp (bSpline t k i) p μ := by
  -- The linear weights in the recurrence can be absorbed into a continuous multiplier.
  suffices ∀ f : ℝ → ℝ, Continuous f → MemLp (fun x => f x * bSpline t k i x) p μ by
    simpa only [one_mul] using this (fun _ => 1) continuous_const
  induction k generalizing i with
  | zero =>
    intro f hf
    have he : (fun x => f x * bSpline t 0 i x) = (Ico (t i) (t (i + 1))).indicator f := by
      ext x
      simp [indicator_apply, mul_ite]
    rw [he, memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet]
    exact hf.memLp_restrict_of_isBounded (Metric.isBounded_Ico _ _) p
  | succ k ih =>
    intro f hf
    simp_rw [bSpline_succ, mul_add, ← mul_assoc]
    exact (ih i _ (by fun_prop)).add (ih (i + 1) _ (by fun_prop))

/-- A B-spline is integrable for any measure finite on compact sets.
The knots need not be ordered for integrability. -/
@[fun_prop]
theorem integrable_bSpline (t : ℕ → ℝ) (k i : ℕ) {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    Integrable (bSpline t k i) μ :=
  memLp_one_iff_integrable.mp (memLp_bSpline t k i 1)

end TauCeti
