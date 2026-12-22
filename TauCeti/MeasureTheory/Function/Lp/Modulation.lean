/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Modulation preserves `Lᵖ` on `ℝ`

The function `x ↦ e^{iax}` on `ℝ` is continuous and unimodular, so multiplying by it preserves
membership in `Lᵖ` for every measure and every exponent
(`MeasureTheory.MemLp.cexp_I_mul_ofReal_mul`). Combined with translation, which preserves `Lᵖ`
for a right-invariant measure, this shows that the Schrödinger operators
`f ↦ (u ↦ e^{i(z + yu)} f(u + x))` of the real Heisenberg group preserve `Lᵖ`
(`MeasureTheory.MemLp.cexp_ofReal_mul_I_mul_comp_add_right`).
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

/-- For a right-invariant measure on `ℝ`, the Schrödinger operator
`f ↦ (u ↦ e^{i(z + yu)} f(u + x))`, a translation followed by a modulation, preserves membership
in `Lᵖ`. -/
theorem MemLp.cexp_ofReal_mul_I_mul_comp_add_right {p : ENNReal} {μ : Measure ℝ}
    [μ.IsAddRightInvariant] {f : ℝ → ℂ} (hf : MemLp f p μ) (x y z : ℝ) :
    MemLp (fun u : ℝ ↦ cexp (↑(z + y * u) * I) * f (u + x)) p μ := by
  have heq : (fun u : ℝ ↦ cexp (↑(z + y * u) * I) * f (u + x)) =
      fun u : ℝ ↦ cexp (z * I) * (cexp (I * y * u) * f (u + x)) := by
    funext u
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [heq]
  exact ((hf.comp_measurePreserving (measurePreserving_add_right μ x)).cexp_I_mul_ofReal_mul
    y).const_mul _

end MeasureTheory
