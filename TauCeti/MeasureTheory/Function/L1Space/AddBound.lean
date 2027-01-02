/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability from additive bounds

Two criteria for finite measures, with bounds that are sums.

* `MeasureTheory.Integrable.mul_of_abs_le_const_add`: if `A`, `B` and `A B` are integrable, and
  `|f| ≤ c + A`, `|g| ≤ d + B` almost everywhere, then `f g` is integrable.
* `MeasureTheory.Integrable.prod_of_norm_le_add`: a function on a product with
  `‖f (x, y)‖ ≤ a x + b y` almost everywhere, for integrable `a` and `b`, is integrable.
-/

public section

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- If `A`, `B` and `A B` are integrable for a finite measure, and `f`, `g` are bounded by `A` and
`B` up to additive constants, then `f g` is integrable. -/
theorem Integrable.mul_of_abs_le_const_add [IsFiniteMeasure μ] {f g A B : α → ℝ} {c d : ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hAB : Integrable (fun x ↦ A x * B x) μ)
    (hfg : AEStronglyMeasurable (fun x ↦ f x * g x) μ) (hf : ∀ᵐ x ∂μ, |f x| ≤ c + A x)
    (hg : ∀ᵐ x ∂μ, |g x| ≤ d + B x) : Integrable (fun x ↦ f x * g x) μ := by
  have hdom : Integrable (fun x ↦ (c + A x) * (d + B x)) μ := by
    refine (((hAB.add (hA.mul_const d)).add (hB.const_mul c)).add
      (integrable_const (c * d))).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine hdom.mono' hfg ?_
  filter_upwards [hf, hg] with x hx hx'
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hx hx' (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- A function on the product of two finite measure spaces whose norm at `(x, y)` is at most
`a x + b y`, for integrable `a` and `b`, is integrable. -/
theorem Integrable.prod_of_norm_le_add [IsFiniteMeasure μ] [IsFiniteMeasure ν] {E : Type*}
    [NormedAddCommGroup E] {f : α × β → E} {a : α → ℝ} {b : β → ℝ} (ha : Integrable a μ)
    (hb : Integrable b ν) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfab : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ a z.1 + b z.2) : Integrable f (μ.prod ν) :=
  ((ha.comp_fst ν).add (hb.comp_snd μ)).mono' hf hfab

end MeasureTheory
