/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bochner integrals of negative exponentials

For a measurable function `f` with values in `[0, ∞]` that is finite almost everywhere, the Bochner
integrals of `exp (-f)`, `1 - exp (-f)` and `f exp (-t f)` are the real values of the corresponding
Lebesgue integrals of `ENNReal.expNeg`.

For an integrable function `Y ≥ 0` on an arbitrary measure space, `t ↦ ∫ (1 - exp (-t Y)) dμ` has
the derivative `∫ Y exp (-t Y) dμ` on `[0, ∞)`, one-sided at `0`. The measure may be infinite; then
`exp (-t Y)` itself is not integrable.

## Main statements

* `MeasureTheory.integral_exp_neg_toReal`, `MeasureTheory.integral_one_sub_exp_neg_toReal`,
  `MeasureTheory.integral_toReal_mul_exp_neg`: Bochner integrals as Lebesgue integrals.
* `MeasureTheory.Integrable.one_sub_exp_neg_mul`: `1 - exp (-t Y)` is integrable for `t ≥ 0`.
* `MeasureTheory.Integrable.hasDerivWithinAt_integral_one_sub_exp_neg_mul`: the derivative.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

section Lebesgue

variable {f : α → ℝ≥0∞}

/-- The Bochner integral of `exp (-f)`, for a measurable `f` that is finite almost everywhere, is
the real value of the Lebesgue integral. -/
theorem integral_exp_neg_toReal (hf : AEMeasurable f μ) (hfin : ∀ᵐ x ∂μ, f x ≠ ∞) :
    ∫ x, Real.exp (-(f x).toReal) ∂μ = (∫⁻ x, ENNReal.expNeg (f x) ∂μ).toReal := by
  rw [← integral_toReal (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
  refine integral_congr_ae (hfin.mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.coe_expNeg_eq_ofReal hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The Bochner integral of `1 - exp (-f)`, for a measurable `f` that is finite almost everywhere,
is the real value of the Lebesgue integral. -/
theorem integral_one_sub_exp_neg_toReal (hf : AEMeasurable f μ) (hfin : ∀ᵐ x ∂μ, f x ≠ ∞) :
    ∫ x, (1 - Real.exp (-(f x).toReal)) ∂μ =
      (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ).toReal := by
  rw [← integral_toReal (by fun_prop)
    (ae_of_all _ fun _ ↦ lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)]
  refine integral_congr_ae (hfin.mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_sub_of_le (by simpa using ENNReal.expNeg_le_one (f x)) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.coe_expNeg_eq_ofReal hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The Bochner integral of `f exp (-t f)`, for `t ≥ 0` and a measurable `f` that is finite almost
everywhere, is the real value of the Lebesgue integral. -/
theorem integral_toReal_mul_exp_neg (hf : AEMeasurable f μ) (hfin : ∀ᵐ x ∂μ, f x ≠ ∞) {t : ℝ}
    (ht : 0 ≤ t) : ∫ x, (f x).toReal * Real.exp (-(t * (f x).toReal)) ∂μ =
      (∫⁻ x, f x * ENNReal.expNeg (ENNReal.ofReal t * f x) ∂μ).toReal := by
  rw [← integral_toReal (by fun_prop)
    (hfin.mono fun _ hx ↦ ENNReal.mul_lt_top hx.lt_top ENNReal.coe_lt_top)]
  refine integral_congr_ae (hfin.mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_mul,
    ENNReal.coe_expNeg_eq_ofReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]

end Lebesgue

namespace Integrable

variable {Y : α → ℝ}

/-- For an integrable `Y`, nonnegative almost everywhere, and `t ≥ 0`, the function
`1 - exp (-t Y)` is integrable. -/
theorem one_sub_exp_neg_mul (hY : Integrable Y μ) (hY0 : 0 ≤ᵐ[μ] Y) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ 1 - Real.exp (-(t * Y x))) μ := by
  have hm := hY.aestronglyMeasurable
  refine (hY.const_mul t).mono' (by fun_prop) ?_
  filter_upwards [hY0] with x hx
  rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht hx))))]
  linarith [Real.one_sub_le_exp_neg (t * Y x)]

/-- For an integrable `Y`, nonnegative almost everywhere, the function
`t ↦ ∫ (1 - exp (-t Y)) dμ` has the derivative `∫ Y exp (-t Y) dμ` within `[0, ∞)`, in particular
the right derivative `∫ Y dμ` at `0`. -/
theorem hasDerivWithinAt_integral_one_sub_exp_neg_mul (hY : Integrable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (t : ℝ) :
    HasDerivWithinAt (fun t ↦ ∫ x, (1 - Real.exp (-(t * Y x))) ∂μ)
      (∫ x, Y x * Real.exp (-(t * Y x)) ∂μ) (Ici 0) t := by
  rcases lt_or_ge t 0 with ht | ht
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure (by simpa using ht))
  have hm := hY.aestronglyMeasurable
  have hd (y : ℝ) (s : ℝ) :
      HasDerivAt (fun s ↦ 1 - Real.exp (-(s * y))) (y * Real.exp (-(s * y))) s := by
    simpa [mul_comm] using ((((hasDerivAt_id s).mul_const y).neg).exp).const_sub 1
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs : ∀ᶠ s in 𝓝[Ici 0 \ {t}] t, 0 ≤ s :=
    eventually_mem_nhdsWithin.mono fun s hs ↦ hs.1
  refine (tendsto_integral_filter_of_dominated_convergence (μ := μ) Y
    (F := fun s x ↦ slope (fun s ↦ 1 - Real.exp (-(s * Y x))) t s)
    (.of_forall fun s ↦ by simp only [slope_def_field]; fun_prop) (hs.mono fun s hs ↦ ?_) hY
    (ae_of_all _ fun x ↦ ?_)).congr' (hs.mono fun s hs ↦ ?_)
  · -- The derivative is at most `Y` on `[0, ∞)`, so the slopes are.
    filter_upwards [hY0] with x hx
    have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hd (Y x) u).hasDerivWithinAt) (C := Y x) (fun u hu ↦ by
        rw [norm_mul, Real.norm_of_nonneg hx, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right hx
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu hx)))) ht hs
    rw [slope_def_field, norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) hx this
  · exact (hasDerivWithinAt_iff_tendsto_slope.1 (hd (Y x) t).hasDerivWithinAt)
  · simp only [slope_def_field]
    rw [integral_div, integral_sub (hY.one_sub_exp_neg_mul hY0 hs) (hY.one_sub_exp_neg_mul hY0 ht)]

end Integrable

end MeasureTheory
