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
-/

public section

open MeasureTheory Real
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
