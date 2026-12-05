/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Modulation preserves `Lᵖ` on `ℝ`

The function `x ↦ e^{iax}` on `ℝ` is continuous and unimodular, so multiplying by it preserves
membership in `Lᵖ` for every measure and every exponent
(`MeasureTheory.MemLp.cexp_I_mul_ofReal_mul`).
-/

public section

open Complex

namespace MeasureTheory

/-- Multiplying by the unimodular function `e^{iax}` on `ℝ` preserves membership in `Lᵖ`. -/
theorem MemLp.cexp_I_mul_ofReal_mul {p : ENNReal} {μ : Measure ℝ}
    {f : ℝ → ℂ} (hf : MemLp f p μ) (a : ℝ) : MemLp (fun x : ℝ ↦ cexp (I * a * x) * f x) p μ :=
  hf.mono ((by fun_prop : Continuous (fun x : ℝ ↦ cexp (I * a * x))).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (.of_forall fun x ↦ by
      simp [mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal])

end MeasureTheory
