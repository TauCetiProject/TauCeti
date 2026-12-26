/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral

/-!
# Analyticity and the reflection formula of `(1 - exp (-a)) / a`

The series `oneSubExpNegDivSelf 𝕂 a = ∑ n, (n + 1)!⁻¹ • (-a)ⁿ` has infinite radius of convergence in
every complete normed algebra, so it is analytic, and in particular smooth, in `a`. Over the real
numbers it satisfies the reflection formula `exp a * φ a = φ (-a)`, `φ a = (1 - exp (-a)) / a`,
which does not need `a` to be invertible.

## Main results

* `analyticAt_oneSubExpNegDivSelf`, `contDiff_oneSubExpNegDivSelf`: analyticity and smoothness.
* `exp_mul_oneSubExpNegDivSelf`: the reflection formula.
-/

public section

open Filter NormedSpace
open scoped Topology ContDiff

noncomputable section

section Analytic

variable {𝕂 A : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
  [NormedRing A] [NormedAlgebra 𝕂 A]

/-- The series defining `oneSubExpNegDivSelf` has infinite radius of convergence. -/
private theorem radius_ofScalars_inv_factorial_succ :
    (FormalMultilinearSeries.ofScalars A fun n ↦ ((n + 1).factorial⁻¹ : 𝕂)).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto A _
    (.of_forall fun n ↦ inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) ?_
  have h : Tendsto (fun n : ℕ ↦ ‖((n + 2 : ℕ) : 𝕂)⁻¹‖) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕂)).comp (tendsto_add_atTop_nat 2)).norm
  refine h.congr fun n ↦ ?_
  have h0 : ((n + 1).factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← norm_div, Nat.succ_eq_add_one, Nat.factorial_succ (n + 1), Nat.cast_mul, mul_inv,
    mul_div_cancel_right₀ _ (inv_ne_zero h0)]

variable [CompleteSpace A]

/-- The function `(1 - exp (-a)) / a` is analytic at every point of a complete normed algebra. -/
theorem analyticAt_oneSubExpNegDivSelf (a : A) :
    AnalyticAt 𝕂 (oneSubExpNegDivSelf 𝕂 : A → A) a := by
  have h := (FormalMultilinearSeries.ofScalars A fun n ↦ ((n + 1).factorial⁻¹ : 𝕂))
    |>.hasFPowerSeriesOnBall (by simp [radius_ofScalars_inv_factorial_succ])
  rw [radius_ofScalars_inv_factorial_succ] at h
  refine ((h.analyticAt_of_mem (y := -a) (by simp)).comp analyticAt_id.neg).congr
    (.of_forall fun b ↦ ?_)
  rw [oneSubExpNegDivSelf_eq_tsum]
  exact FormalMultilinearSeries.ofScalars_sum_eq _ _

/-- The function `(1 - exp (-a)) / a` is smooth on a complete normed algebra. -/
@[fun_prop]
theorem contDiff_oneSubExpNegDivSelf {n : ℕ∞ω} :
    ContDiff 𝕂 n (oneSubExpNegDivSelf 𝕂 : A → A) :=
  contDiff_iff_contDiffAt.2 fun a ↦ (analyticAt_oneSubExpNegDivSelf a).contDiffAt

end Analytic

section Reflection

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **Reflection formula.** For `φ a = (1 - exp (-a)) / a`, with the singularity at `a = 0` removed,
`exp a * φ a = φ (-a)`. -/
theorem exp_mul_oneSubExpNegDivSelf (a : A) :
    exp a * oneSubExpNegDivSelf ℝ a = oneSubExpNegDivSelf ℝ (-a) := by
  let : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  -- `exp a * ∫₀¹ exp (-t a) dt = ∫₀¹ exp ((1 - t) a) dt = ∫₀¹ exp (t a) dt`.
  have hint : IntervalIntegrable (fun t : ℝ ↦ exp (t • -a)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [oneSubExpNegDivSelf_eq_integral_exp, oneSubExpNegDivSelf_eq_integral_exp, neg_neg]
  refine ((ContinuousLinearMap.mul ℝ A (exp a)).intervalIntegral_comp_comm hint).symm.trans ?_
  have h (t : ℝ) : exp a * exp (t • -a) = exp ((1 - t) • a) := by
    rw [← exp_add_of_commute (((Commute.refl a).neg_right).smul_right t)]
    congr 1
    module
  simp only [ContinuousLinearMap.mul_apply', h]
  simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun t : ℝ ↦ exp (t • a)) 1

end Reflection
