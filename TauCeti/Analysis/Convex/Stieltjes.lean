/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Integral.Lebesgue.MeasureIoc

/-!
# The Stieltjes measure of a convex function of one real variable

The right derivative `D x = derivWithin φ (Ioi x) x` of a convex function `φ : ℝ → ℝ` is
nondecreasing and right-continuous, so it is a Stieltjes function
(`ConvexOn.rightDerivStieltjes`). Its measure `m` is the second derivative of `φ` in the sense of
distributions, and `φ` is recovered from `m` by Taylor's formula with integral remainder: for every
base point `a`,
`φ x = φ a + D a (x - a) + ∫_{(a, ∞)} (x - t)⁺ dm(t) + ∫_{(-∞, a]} (t - x)⁺ dm(t)`.
This writes a convex function as an affine function plus a nonnegative mixture of the hinge
functions `x ↦ (x - t)⁺` and `x ↦ (t - x)⁺`. Integrating it against a law turns comparisons of
convex expectations into comparisons of hinge expectations, which is how the convex order is
characterised by stop-loss transforms.

## Main results

* `ConvexOn.rightDerivStieltjes`: the right derivative of a convex `φ : ℝ → ℝ` as a Stieltjes
  function.
* `ConvexOn.integral_rightDerivStieltjes`: the fundamental theorem of calculus
  `∫ s in a..b, D s = φ b - φ a`.
* `ConvexOn.ofReal_sub_eq_lintegral_rightDerivStieltjes`: Taylor's formula above, for the gap
  between `φ` and its tangent line at `a`, as an identity of lower integrals.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, proof of Theorem 3.A.1.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §24.
-/

public section

open MeasureTheory Set

namespace ConvexOn

variable {φ : ℝ → ℝ}

/-- The right derivative `x ↦ derivWithin φ (Ioi x) x` of a convex function `φ : ℝ → ℝ`, as a
Stieltjes function. Its measure is the second derivative of `φ` in the sense of distributions. -/
noncomputable def rightDerivStieltjes (hφ : ConvexOn ℝ univ φ) : StieltjesFunction ℝ where
  toFun x := derivWithin φ (Ioi x) x
  mono' := fun _ _ hxy ↦ hφ.monotoneOn_rightDeriv (by simp) (by simp) hxy
  right_continuous' _ := hφ.continuousWithinAt_rightDeriv (by simp)

@[simp]
theorem rightDerivStieltjes_apply (hφ : ConvexOn ℝ univ φ) (x : ℝ) :
    hφ.rightDerivStieltjes x = derivWithin φ (Ioi x) x :=
  (rfl)

/-- The fundamental theorem of calculus for a convex function on the whole line, with the right
derivative as derivative. -/
theorem integral_rightDerivStieltjes (hφ : ConvexOn ℝ univ φ) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, hφ.rightDerivStieltjes s = φ b - φ a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    ((hφ.continuousOn isOpen_univ).mono (subset_univ _))
    (fun _ _ ↦ hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
    hφ.rightDerivStieltjes.mono.intervalIntegrable

/-- To the right of `a`, the gap between `φ` and its tangent line at `a` is the integral of the
increase of the right derivative. -/
private theorem sub_eq_integral_of_le (hφ : ConvexOn ℝ univ φ) {a x : ℝ} (hax : a ≤ x) :
    φ x - (φ a + derivWithin φ (Ioi a) a * (x - a)) =
      ∫ s in Ioc a x, (hφ.rightDerivStieltjes s - hφ.rightDerivStieltjes a) := by
  rw [← intervalIntegral.integral_of_le hax, intervalIntegral.integral_sub
    hφ.rightDerivStieltjes.mono.intervalIntegrable intervalIntegrable_const,
    integral_rightDerivStieltjes hφ hax, intervalIntegral.integral_const, smul_eq_mul,
    rightDerivStieltjes_apply]
  ring

/-- To the left of `a`, the gap between `φ` and its tangent line at `a` is the integral of the
decrease of the right derivative. -/
private theorem sub_eq_integral_of_ge (hφ : ConvexOn ℝ univ φ) {a x : ℝ} (hxa : x ≤ a) :
    φ x - (φ a + derivWithin φ (Ioi a) a * (x - a)) =
      ∫ s in Ioc x a, (hφ.rightDerivStieltjes a - hφ.rightDerivStieltjes s) := by
  rw [← intervalIntegral.integral_of_le hxa, intervalIntegral.integral_sub
    intervalIntegrable_const hφ.rightDerivStieltjes.mono.intervalIntegrable,
    integral_rightDerivStieltjes hφ hxa, intervalIntegral.integral_const, smul_eq_mul,
    rightDerivStieltjes_apply]
  ring

/-- **Taylor's formula for a convex function.** The gap between a convex `φ : ℝ → ℝ` and its
tangent line at `a`, whose slope is the right derivative, is the integral of the hinge
`t ↦ (x - t)⁺` over `(a, ∞)` plus that of `t ↦ (t - x)⁺` over `(-∞, a]`, both against the
Stieltjes measure of the right derivative. -/
theorem ofReal_sub_eq_lintegral_rightDerivStieltjes (hφ : ConvexOn ℝ univ φ) (a x : ℝ) :
    ENNReal.ofReal (φ x - (φ a + derivWithin φ (Ioi a) a * (x - a))) =
      ∫⁻ t in Ioi a, ENNReal.ofReal (x - t) ∂hφ.rightDerivStieltjes.measure +
        ∫⁻ t in Iic a, ENNReal.ofReal (t - x) ∂hφ.rightDerivStieltjes.measure := by
  have hmono := hφ.rightDerivStieltjes.mono
  rcases le_total a x with hax | hxa
  · have hzero : ∫⁻ t in Iic a, ENNReal.ofReal (t - x) ∂hφ.rightDerivStieltjes.measure = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic fun t (ht : t ≤ a) ↦
        ENNReal.ofReal_of_nonpos (sub_nonpos.2 (ht.trans hax)), lintegral_zero]
    have hint : IntegrableOn (fun s ↦ hφ.rightDerivStieltjes s - hφ.rightDerivStieltjes a)
        (Ioc a x) := (hmono.intervalIntegrable (a := a) (b := x)).1.sub integrableOn_const
    rw [hzero, add_zero, ← setLIntegral_measure_Ioc_left, sub_eq_integral_of_le hφ hax,
      ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
        fun s hs ↦ sub_nonneg.2 (hmono hs.1.le))]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (hφ.rightDerivStieltjes.measure_Ioc a s).symm
  · have hzero : ∫⁻ t in Ioi a, ENNReal.ofReal (x - t) ∂hφ.rightDerivStieltjes.measure = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : a < t) ↦
        ENNReal.ofReal_of_nonpos (sub_nonpos.2 (hxa.trans ht.le)), lintegral_zero]
    have hint : IntegrableOn (fun s ↦ hφ.rightDerivStieltjes a - hφ.rightDerivStieltjes s)
        (Ioc x a) :=
      IntegrableOn.sub integrableOn_const (hmono.intervalIntegrable (a := x) (b := a)).1
    rw [hzero, zero_add, ← setLIntegral_measure_Ioc_right, sub_eq_integral_of_ge hφ hxa,
      ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
        fun s hs ↦ sub_nonneg.2 (hmono hs.2))]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (hφ.rightDerivStieltjes.measure_Ioc s a).symm

end ConvexOn
