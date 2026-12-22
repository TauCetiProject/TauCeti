/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Absolute continuity and the complex exponential

Complex exponentiation preserves absolute continuity of complex-valued paths on real
intervals. In particular, complex exponentials of real parameter lines can serve as
integrating factors in the fundamental theorem for absolutely continuous paths.
-/

public section

open scoped ContDiff

/-- The complex exponential of an absolutely continuous complex-valued path is absolutely
continuous on the same interval. -/
theorem AbsolutelyContinuousOnInterval.cexp {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ Complex.exp (f x)) a b := by
  have he (z : ℂ) : ContDiffAt ℝ 1 Complex.exp z := by
    have hc : ContDiffAt ℂ 1 Complex.exp z := Complex.contDiff_exp.contDiffAt
    exact hc.restrict_scalars ℝ
  exact hf.comp_of_contDiffAt (φ := Complex.exp) fun z _ ↦ he z

/-- A complex exponential on a real parameter line is absolutely continuous on each interval. -/
theorem Complex.absolutelyContinuousOnInterval_exp_mul_ofReal (c : ℂ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Complex.exp (c * r)) a b := by
  have h : ContDiff ℝ 1 (fun r : ℝ ↦ Complex.exp (c * r)) := by
    have hof : ContDiff ℝ 1 (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  exact h.contDiffOn.absolutelyContinuousOnInterval
