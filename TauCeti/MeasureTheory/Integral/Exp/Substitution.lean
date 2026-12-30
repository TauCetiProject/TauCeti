/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Exp.Image

/-!
# The substitution `r = e^{−t}` in an integral over a half-line

Mathlib's `integral_comp_exp_Ioi` is the substitution `y = e^x` on `(a, ∞)`. The decreasing
substitution `r = e^{−t}` maps `(a, ∞)` onto the bounded interval `(0, e^{−a})`; for `a = 0` it
turns an integral over `(0, 1)` into one over `(0, ∞)`.

## Main results

* `TauCeti.integral_comp_exp_neg_Ioi`: `∫_{(a, ∞)} e^{−t} g(e^{−t}) dt = ∫_{(0, e^{−a})} g`.
* `TauCeti.integrableOn_comp_exp_neg_Ioi`: `e^{−t} g(e^{−t})` is integrable on `(a, ∞)` if and only
  if `g` is integrable on `(0, e^{−a})`.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The substitution `r = e^{−t}` in integrals over `Ioi a`:
`∫_{(a, ∞)} e^{−t} g(e^{−t}) dt = ∫_{(0, e^{−a})} g(r) dr`. No integrability is needed. -/
theorem integral_comp_exp_neg_Ioi (g : ℝ → E) (a : ℝ) :
    ∫ t in Ioi a, exp (-t) • g (exp (-t)) = ∫ r in Ioo 0 (exp (-a)), g r := by
  rw [← image_exp_neg_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
    (fun s _ t _ h ↦ neg_injective (exp_injective h))]
  simp [abs_of_pos (exp_pos _)]

/-- The substitution `r = e^{−t}` preserves integrability: `t ↦ e^{−t} g(e^{−t})` is integrable on
`Ioi a` if and only if `g` is integrable on `Ioo 0 (e^{−a})`. -/
theorem integrableOn_comp_exp_neg_Ioi (g : ℝ → E) (a : ℝ) :
    IntegrableOn (fun t ↦ exp (-t) • g (exp (-t))) (Ioi a) ↔ IntegrableOn g (Ioo 0 (exp (-a))) := by
  rw [← image_exp_neg_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
    (fun s _ t _ h ↦ neg_injective (exp_injective h))]
  simp [abs_of_pos (exp_pos _)]

end TauCeti
