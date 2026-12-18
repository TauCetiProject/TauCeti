/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.DividedDifference.Leibniz
import TauCeti.Analysis.Spline.BSpline.DividedDifference
import TauCeti.MeasureTheory.Integral.TruncatedPower
import TauCeti.Order.Fin.Basic

/-!
# Integral of a B-spline

For nondecreasing knots, `Monotone.integral_bSpline` gives the integral of a normalized
B-spline as the length of its knot span divided by its order.
These masses give the weights for comparing spline norms with coefficient norms.

For arbitrary knots, `TauCeti.integrable_bSpline` gives integrability for any measure
finite on compact sets.

We use `TauCeti.bSpline_eq_dividedDifference` to write the spline as a difference of two
divided differences of truncated powers. Integrating in the breakpoint gives divided differences
of a shifted monomial, to which `TauCeti.dividedDifference_polynomial` applies.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5, p. 146.
-/

public section

open MeasureTheory Set Polynomial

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
  have hp := dividedDifference_polynomial ((X - C (t i)) ^ (k + 1)) (k + 1)
    (by simp) (ht.comp_add_val i (k + 2))
  have hc := ((monic_X_sub_C (t i)).pow (k + 1)).coeff_natDegree
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hc
  simp only [eval_pow, eval_sub, eval_X, eval_C, hc] at hp
  rw [hp, mul_one]

/-- A B-spline is integrable for any measure finite on compact sets.
The knots need not be ordered for integrability. -/
@[fun_prop]
theorem integrable_bSpline (t : ℕ → ℝ) (k i : ℕ) {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    Integrable (bSpline t k i) μ := by
  -- The linear weights in the recurrence can be absorbed into a continuous multiplier.
  suffices ∀ f : ℝ → ℝ, Continuous f → Integrable (fun x => f x * bSpline t k i x) μ by
    simpa only [one_mul] using this (fun _ => 1) continuous_const
  induction k generalizing i with
  | zero =>
    intro f hf
    have hi : IntegrableOn f (Ico (t i) (t (i + 1))) μ :=
      hf.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have he : (fun x => f x * bSpline t 0 i x) = (Ico (t i) (t (i + 1))).indicator f := by
      ext x
      simp [indicator_apply, mul_ite]
    rwa [he, integrable_indicator_iff measurableSet_Ico]
  | succ k ih =>
    intro f hf
    simp_rw [bSpline_succ, mul_add, ← mul_assoc]
    exact (ih i _ (by fun_prop)).fun_add (ih (i + 1) _ (by fun_prop))

end TauCeti
