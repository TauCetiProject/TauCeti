/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Functions with a finite first moment

A function `f` on a seminormed group has finite first moment if `(1 + ‖x‖) • f x` is integrable.
Such a function is integrable, and no measurability of `f` has to be assumed. On the line, the
condition is often imposed at one end only, that is on every half-line `(a, ∞)`; it then still
implies that `f` is almost everywhere strongly measurable, and reflection exchanges the conditions
at the two ends.

The weighted norm `(1 + ‖x‖) * ‖f x‖` is integrable as well, by
`MeasureTheory.Integrable.mul_norm_of_smul`.

## Main results

* `MeasureTheory.Integrable.of_one_add_norm_smul`: a function with finite first moment is
  integrable. The measure can be a restricted one.
* `MeasureTheory.aestronglyMeasurable_of_integrableOn_moment`: almost everywhere strong
  measurability from finite first moments on right half-lines.
* `MeasureTheory.integrableOn_moment_comp_neg_iff`: reflection exchanges finite first moments on
  right and on left half-lines.
-/

public section

open Filter Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function with finite first moment is integrable. -/
theorem Integrable.of_one_add_norm_smul {X : Type*} [SeminormedAddGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f : X → E}
    (hf : Integrable (fun x ↦ (1 + ‖x‖) • f x) μ) : Integrable f μ := by
  have hw : Measurable fun x : X ↦ (1 + ‖x‖)⁻¹ := by fun_prop
  refine (hf.bdd_smul 1 hw.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)).congr
    (ae_of_all _ fun x ↦ inv_smul_smul₀ (by positivity) (f x))
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp)

/-- A function on the line with finite first moment on every right half-line is almost everywhere
strongly measurable. -/
theorem aestronglyMeasurable_of_integrableOn_moment {μ : Measure ℝ} {f : ℝ → E}
    (hf : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • f x) (Ioi a) μ) : AEStronglyMeasurable f μ :=
  (aecover_Ioi tendsto_id).aestronglyMeasurable (l := atBot) fun a ↦
    (Integrable.of_one_add_norm_smul (hf a)).aestronglyMeasurable

/-- Reflecting the line exchanges finite first moments on right and on left half-lines. -/
theorem integrableOn_moment_comp_neg_iff {f : ℝ → E} :
    (∀ a, IntegrableOn (fun x ↦ (1 + |x|) • f (-x)) (Ioi a)) ↔
      ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • f x) (Iio a) := by
  refine neg_surjective.forall.trans (forall_congr' fun a ↦ ?_)
  simpa [Function.comp_def] using
    ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x ↦ (1 + |x|) • f x) (s := Iio a))

end MeasureTheory
