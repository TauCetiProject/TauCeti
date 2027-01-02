/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Convergence of integrals of complex exponentials minus one

For a complex parameter `z`, `TauCeti.MeasureTheory.tendsto_integral_cexp_mul_sub_one` gives
continuity of `f ↦ ∫ x, (exp (z * f x) - 1) ∂μ` under almost-everywhere convergence dominated
by an essentially bounded integrable function. This allows simple approximation in the
Poisson exponential formula even when the support of `f` has infinite measure.
-/

public section

open MeasureTheory Filter Complex
open scoped Topology

namespace TauCeti.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If `s i` converge almost everywhere to `f` and are dominated in absolute value by an
essentially bounded integrable function `g`, then the integrals of `exp (z * s i) - 1`
converge to the integral of `exp (z * f) - 1`. -/
theorem tendsto_integral_cexp_mul_sub_one {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f g : X → ℝ} {s : ι → X → ℝ} {C : ℝ} (hs : ∀ i, AEStronglyMeasurable (s i) μ)
    (hg : Integrable g μ) (hsg : ∀ i, ∀ᵐ x ∂μ, |s i x| ≤ g x) (hC : ∀ᵐ x ∂μ, g x ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ s i x) l (𝓝 (f x))) (z : ℂ) :
    Tendsto (fun i ↦ ∫ x, (cexp (z * s i x) - 1) ∂μ) l
      (𝓝 (∫ x, (cexp (z * f x) - 1) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖z‖ * g x * Real.exp (‖z‖ * C)) (.of_forall fun i ↦ ?_)
    (.of_forall fun i ↦ ?_) ((hg.const_mul _).mul_const _) ?_
  · exact (by fun_prop : Continuous fun y : ℝ ↦ cexp (z * y) - 1).comp_aestronglyMeasurable (hs i)
  · filter_upwards [hsg i, hC] with x hx hCx
    rw [Complex.exp_eq_exp_ℂ]
    refine (TauCeti.norm_exp_sub_one_le _).trans ((le_abs_self _).trans
      (abs_exp_sub_one_le_mul_exp ?_ ?_))
    · rw [abs_norm, norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg z)
    · rw [abs_norm, norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hx.trans hCx) (norm_nonneg z)
  · filter_upwards [hlim] with x hx
    exact ((((continuous_ofReal.tendsto _).const_mul z).cexp).sub_const 1).comp hx

end TauCeti.MeasureTheory
