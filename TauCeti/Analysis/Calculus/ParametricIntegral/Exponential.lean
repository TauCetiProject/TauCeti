/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating exponential integrals of time-dependent observables

For a finite measure `μ` and a family of observables `V r` whose values are bounded above and whose
time derivative `V' r` is bounded, uniformly for `r` near `t`, this file differentiates
`r ↦ ∫ exp (V r x) dμ` under the integral sign (`TauCeti.hasDerivAt_integral_exp`). When
`V r = u + r v` is affine in `r`, `TauCeti.hasDerivAt_integral_exp_add_mul` needs only
integrability of the exponentials.

For an integrable function `Y ≥ 0` on an arbitrary measure space, `t ↦ ∫ (1 - exp (-t Y)) dμ` has
the derivative `∫ Y exp (-t Y) dμ` on `[0, ∞)`, one-sided at `0`
(`MeasureTheory.Integrable.hasDerivWithinAt_integral_one_sub_exp_neg_mul`). The measure may be
infinite; then `exp (-t Y)` itself is not integrable, but `1 - exp (-t Y)` is
(`MeasureTheory.Integrable.one_sub_exp_neg_mul`).
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- **Differentiating `∫ exp (V r x) dμ` in `r`.** Let `μ` be a finite measure and let `s` be a
neighbourhood of `t` on which, for almost every `x`, `V r x ≤ M` and `r ↦ V r x` has derivative
`V' r x` with `|V' r x| ≤ M'`. Then `exp (V t) * V' t` is integrable, and its integral is the
derivative of `r ↦ ∫ exp (V r x) dμ` at `t`. -/
theorem hasDerivAt_integral_exp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {V V' : ℝ → X → ℝ} {t M M' : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hV : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (V r) μ) (hV' : AEStronglyMeasurable (V' t) μ)
    (hVM : ∀ᵐ x ∂μ, ∀ r ∈ s, V r x ≤ M) (hVM' : ∀ᵐ x ∂μ, ∀ r ∈ s, |V' r x| ≤ M')
    (hderiv : ∀ᵐ x ∂μ, ∀ r ∈ s, HasDerivAt (V · x) (V' r x) r) :
    Integrable (fun x ↦ exp (V t x) * V' t x) μ ∧
      HasDerivAt (fun r ↦ ∫ x, exp (V r x) ∂μ) (∫ x, exp (V t x) * V' t x ∂μ) t := by
  have hexp : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x ↦ exp (V r x)) μ :=
    hV.mono fun r hr ↦ continuous_exp.comp_aestronglyMeasurable hr
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun r x ↦ exp (V r x) * V' r x) (bound := fun _ ↦ exp M * M') hs hexp
    (.of_bound hexp.self_of_nhds (exp M) ?_) (hexp.self_of_nhds.mul hV') ?_
    (integrable_const _) (hderiv.mono fun x hx r hr ↦ (hx r hr).exp)
  · filter_upwards [hVM] with x hx
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 (hx t (mem_of_mem_nhds hs))
  · filter_upwards [hVM, hVM'] with x hx hx' r hr
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul (exp_le_exp.2 (hx r hr)) (hx' r hr) (abs_nonneg _) (exp_pos _).le

end TauCeti

namespace MeasureTheory.Integrable

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {Y : α → ℝ}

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

end MeasureTheory.Integrable
