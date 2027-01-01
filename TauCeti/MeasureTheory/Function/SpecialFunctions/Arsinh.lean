/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Measurability and integrability of the inverse hyperbolic sine

`Real.arsinh` is Borel measurable. Over a finite measure, `exp (arsinh f) = f + √(1 + f²)` and
`exp (-arsinh f) = -f + √(1 + f²)` are in `Lᵖ` if `f` is.

## Main results

* `Measurable.arsinh`: `arsinh ∘ f` is measurable if `f` is.
* `MeasureTheory.MemLp.exp_arsinh`, `MeasureTheory.MemLp.exp_neg_arsinh`: over a finite measure,
  `exp (arsinh f)` and `exp (-arsinh f)` are in `Lᵖ` if `f` is.
-/

public section

open MeasureTheory Real TauCeti
open scoped ENNReal

/-- The inverse hyperbolic sine is Borel measurable. -/
theorem Real.measurable_arsinh : Measurable arsinh :=
  continuous_arsinh.measurable

variable {α : Type*} {m : MeasurableSpace α} {f : α → ℝ}

/-- The inverse hyperbolic sine of a measurable function is measurable. -/
@[fun_prop]
protected theorem Measurable.arsinh (hf : Measurable f) : Measurable fun x ↦ arsinh (f x) :=
  measurable_arsinh.comp hf

namespace MeasureTheory.MemLp

variable {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞}

/-- Over a finite measure, `exp (arsinh f) = f + √(1 + f²)` is in `Lᵖ` if `f` is. -/
theorem exp_arsinh (hf : MemLp f p μ) : MemLp (fun x ↦ exp (arsinh (f x))) p μ := by
  simp only [Real.exp_arsinh]
  exact hf.add (by simpa using lipschitzWith_sqrt_one_add_norm_sq.comp_memLp_of_isFiniteMeasure hf)

/-- Over a finite measure, `exp (-arsinh f) = -f + √(1 + f²)` is in `Lᵖ` if `f` is. -/
theorem exp_neg_arsinh (hf : MemLp f p μ) : MemLp (fun x ↦ exp (-arsinh (f x))) p μ := by
  simpa only [Pi.neg_apply, arsinh_neg] using hf.neg.exp_arsinh

end MeasureTheory.MemLp
