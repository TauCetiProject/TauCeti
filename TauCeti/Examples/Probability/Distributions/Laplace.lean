/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Laplace.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Analytic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Sharp radius for the standard Laplace characteristic function

The characteristic function of the standard Laplace law extends to the open unit disc
as `1 / (1 + z²)`. Its absolute exponential moment at rate `a < 1` is `1 / (1 - a)`.
Failure of integrability at the endpoint rules out *any* holomorphic extension to a
larger disc, even one only required to agree on a real neighborhood of zero.
-/

public section

open Filter MeasureTheory Metric TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.Laplace

/-- The absolute exponential moment has value `1 / (1 - a)` below the critical rate. -/
theorem integral_exp_mul_abs {a : ℝ} (ha : a < 1) :
    ∫ x, Real.exp (a * |x|) ∂laplaceMeasure 0 1 = 1 / (1 - a) := by
  have h (x : ℝ) : laplacePDFReal 0 1 x * Real.exp (a * |x|) =
      2⁻¹ * Real.exp (-((1 - a) * |x|)) := by
    rw [laplacePDFReal_of_pos one_pos, mul_one, sub_zero, div_one, mul_assoc, ← Real.exp_add]
    ring_nf
  rw [integral_laplaceMeasure_eq]
  simp only [smul_eq_mul, h, integral_const_mul, integral_exp_neg_mul_abs (sub_pos.mpr ha)]
  ring

/-- The absolute exponential moment of the standard Laplace law is finite exactly at
rates strictly below one. -/
theorem integrable_exp_mul_abs_iff {a : ℝ} :
    Integrable (fun x ↦ Real.exp (a * |x|)) (laplaceMeasure 0 1) ↔ a < 1 := by
  constructor
  · intro h
    by_contra! ha
    have hi : Integrable (fun x ↦ Real.exp (a * x)) (laplaceMeasure 0 1) := by
      refine integrable_exp_of_ae_le_add (by fun_prop) h 0 (ae_of_all _ fun x ↦ ?_)
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (le_abs_self x) (zero_le_one.trans ha)
    have ht := (integrable_exp_mul_laplaceMeasure_iff one_pos 0 a).mp hi
    exact ha.not_gt (by simpa using ht.2)
  · intro ha
    apply Integrable.of_integral_ne_zero
    rw [integral_exp_mul_abs ha]
    exact one_div_ne_zero (sub_ne_zero.mpr ha.ne')

/-- The unit disc is the largest disc about zero to which the characteristic function of
the standard Laplace law extends holomorphically. -/
theorem isGreatest_charFun_extension_radius :
    IsGreatest {R : ℝ | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 R) ∧
      charFun (laplaceMeasure 0 1) =ᶠ[𝓝 0] fun t : ℝ ↦ f t} 1 := by
  constructor
  · refine ⟨fun z ↦ 1 / (1 + z ^ 2), ?_, .of_forall fun t ↦ ?_⟩
    · refine (differentiableOn_const _).div (by fun_prop) fun z hz ↦ ?_
      have h : ‖-(z ^ 2)‖ < 1 := by
        rw [norm_neg, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) two_ne_zero
      simpa using (isUnit_one_sub_of_norm_lt_one h).ne_zero
    · simp [charFun_laplaceMeasure one_pos]
  · rintro R ⟨f, hf, hφ⟩
    by_contra! hR
    exact lt_irrefl (1 : ℝ) (integrable_exp_mul_abs_iff.mp
      (integrable_exp_mul_abs_of_charFun_eventuallyEq hφ hf hR))

end TauCeti.Examples.Laplace
