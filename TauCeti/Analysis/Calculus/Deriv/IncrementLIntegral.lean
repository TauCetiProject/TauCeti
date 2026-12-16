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
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv

/-!
# Increments bounded by the lower integral of the derivative

For a curve `f : ℝ → E` in a real normed space, continuous on `[a, b]` with right derivative `f'`
on `(a, b)`,

`‖f b - f a‖ ≤ ∫ₐᵇ ‖f'‖`

(`TauCeti.eNorm_sub_le_lintegral_eNorm_deriv_right`). The bound is in `ℝ≥0∞` with a lower
Lebesgue integral, so `f'` need be neither continuous, measurable nor integrable; Mathlib's
`eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc` is the same bound for a `C¹` curve.

The same bound for the first-order Taylor remainder at the right end point gives the consistency
error of a backward difference quotient: if `f` has derivative `f'` and `f'` has derivative `f''`
on `[a, b]`, then

`‖f b - f a - (b - a) f'(b)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`

(`TauCeti.eNorm_sub_sub_smul_le_mul_lintegral`). This is the local truncation error of the
backward Euler method.

## Proof route

A functional `φ` of norm at most one with `φ (f b - f a) = ‖f b - f a‖` (Hahn–Banach) reduces the
increment bound to the real curve `φ ∘ (f - f a)`, to which
`TauCeti.enorm_le_enorm_add_lintegral_of_inner_deriv_right_le` applies with the rate `‖f'‖`. The
Taylor remainder `f x - f a - (x - a) f'(x)` vanishes at `a` and has derivative
`-(x - a) f''(x)`, of norm at most `(b - a) ‖f''(x)‖`.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The increment of a curve continuous on `[a, b]` with right derivative `f'` on `(a, b)` is
bounded by the lower integral of `‖f'‖`: `‖f b - f a‖ ≤ ∫ₐᵇ ‖f'‖`. -/
theorem eNorm_sub_le_lintegral_eNorm_deriv_right {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivWithinAt f (f' x) (Ioi x) x) :
    ‖f b - f a‖ₑ ≤ ∫⁻ x in Icc a b, ‖f' x‖ₑ := by
  obtain ⟨φ, hφ, hφv⟩ := exists_dual_vector'' ℝ (f b - f a)
  -- The real curve `φ ∘ (f - f a)` vanishes at `a` and takes the value `‖f b - f a‖` at `b`.
  have hrate (x : ℝ) : ENNReal.ofReal ⟪φ (f' x), φ (f x - f a)⟫_ℝ ≤
      ‖f' x‖ₑ * ‖φ (f x - f a)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((real_inner_le_norm _ _).trans ?_)
    gcongr
    exact (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
  have h := enorm_le_enorm_add_lintegral_of_inner_deriv_right_le hab
    (φ.continuous.comp_continuousOn (hf.sub continuousOn_const))
    (fun x hx ↦ φ.hasFDerivAt.comp_hasDerivWithinAt x ((hf' x hx).sub_const (f a)))
    (fun x _ ↦ hrate x)
  simpa [hφv] using h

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
  have h := eNorm_sub_le_lintegral_eNorm_deriv_right hab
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
