/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv

/-!
# The Taylor remainder bounded by the lower integral of the second derivative

If a curve `f : ℝ → E` in a real normed space has derivative `f'` and `f'` has derivative
`f''` on `[a, b]`, then

`‖f b - f a - (b - a) f'(b)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`

(`TauCeti.eNorm_sub_sub_smul_le_mul_lintegral`). This is the consistency error of a backward
difference quotient, the local truncation error of the backward Euler method. The bound is in
`ℝ≥0∞` with a lower Lebesgue integral, so `f''` need be neither continuous, measurable nor
integrable.

## Proof route

The Taylor remainder `f x - f a - (x - a) f'(x)` vanishes at `a` and has derivative
`-(x - a) f''(x)`, of norm at most `(b - a) ‖f''(x)‖`, and its increment is bounded by the lower
integral of the norm of its derivative (`TauCeti.enorm_sub_le_lintegral_of_hasDerivWithinAt`).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Taylor remainder at the right end point.** If `f` has derivative `f'` and `f'` has
derivative `f''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(b)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`. -/
theorem eNorm_sub_sub_smul_le_mul_lintegral {f f' f'' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' b‖ₑ ≤ ENNReal.ofReal (b - a) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ := by
  -- The remainder `R x = f x - f a - (x - a) f'(x)` has derivative `-(x - a) f''(x)`.
  set R : ℝ → E := fun x ↦ f x - f a - (x - a) • f' x with hR
  have hRd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt R (-((x - a) • f'' x)) (Icc a b) x := by
    have h := HasDerivWithinAt.sub ((hf x hx).sub_const (f a))
      (((hasDerivWithinAt_id x (Icc a b)).sub_const a).smul (hf' x hx))
    convert h using 1
    · ext y
      simp [hR]
    · simp only [id, one_smul]
      abel
  have h := enorm_sub_le_lintegral_of_hasDerivWithinAt hab
    (fun x hx ↦ (hRd x hx).continuousWithinAt)
    (fun x hx ↦ ((hRd x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
  calc ‖f b - f a - (b - a) • f' b‖ₑ = ‖R b - R a‖ₑ := by simp [hR]
    _ ≤ ∫⁻ x in Icc a b, ‖-((x - a) • f'' x)‖ₑ := h
    _ ≤ ∫⁻ x in Icc a b, ENNReal.ofReal (b - a) * ‖f'' x‖ₑ :=
        setLIntegral_mono' measurableSet_Icc fun x hx ↦ by
          rw [eNorm_neg, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.2 hx.1)]
          gcongr
          exact hx.2
    _ = ENNReal.ofReal (b - a) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end TauCeti
