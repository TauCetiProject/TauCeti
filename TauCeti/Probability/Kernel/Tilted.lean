/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Fibrewise exponential tilts of kernels

`ProbabilityTheory.Kernel.expTilt` weights each fibre by a measurable exponential potential
and divides by its normalizer. On a fibre where the weight is not integrable, the Bochner integral
is zero and this construction retains the unnormalized weight. With an integrable weight it agrees
with Mathlib's normalized measure tilt. As for `Kernel.withDensity`, a joint density that is not
measurable gives the zero kernel.

The normalization convention generalizes the conditional-family construction in B. Braams,
`lean-CKSD` (https://github.com/bjbraams/lean-CKSD).
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

namespace ProbabilityTheory.Kernel

/-- The fibrewise exponential tilt of a kernel, normalized by the exponential integral.
For a measurable potential, a fibre with zero normalizer (including a nonintegrable weight) is
left unnormalized. A non-measurable joint density gives the zero kernel. -/
noncomputable def expTilt (κ : Kernel α β) [IsSFiniteKernel κ] (a : β → ℝ) : Kernel α β :=
  κ.withDensity fun s t ↦ ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s)))

/-- The defining density of the fibrewise exponential tilt. -/
theorem expTilt_def (κ : Kernel α β) [IsSFiniteKernel κ] (a : β → ℝ) :
    κ.expTilt a = κ.withDensity fun s t ↦
      ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s))) := (rfl)

/-- The fibrewise exponential tilt of an s-finite kernel is s-finite. -/
instance (κ : Kernel α β) [IsSFiniteKernel κ] (a : β → ℝ) : IsSFiniteKernel (κ.expTilt a) :=
  Kernel.IsSFiniteKernel.withDensity κ fun _ _ ↦ ENNReal.ofReal_ne_top

/-- The density `(s, t) ↦ exp (a t - log ∫ exp a ∂κ s)` of the fibrewise normalized tilt of a
kernel by a measurable potential `a` is jointly measurable. -/
theorem measurable_uncurry_ofReal_exp_sub_log_integral (κ : Kernel α β) {a : β → ℝ}
    (ha : Measurable a) :
    Measurable (Function.uncurry fun s t ↦
      ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s)))) :=
  ((ha.comp measurable_snd).sub
    ((ha.exp.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
      measurable_fst).log).exp.ennreal_ofReal

/-- Each fibre of an exponential tilt is its base fibre weighted by the normalized density. -/
theorem expTilt_apply (κ : Kernel α β) [IsSFiniteKernel κ] {a : β → ℝ}
    (ha : Measurable a) (s : α) :
    κ.expTilt a s = (κ s).withDensity fun t ↦
      ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s))) := by
  rw [expTilt_def, Kernel.withDensity_apply _
    (κ.measurable_uncurry_ofReal_exp_sub_log_integral ha)]

/-- On a fibre where `exp ∘ a` is integrable, the fibrewise normalized tilt of a kernel by `a` is
Mathlib's normalized tilt `(κ s).tilted a`. -/
theorem expTilt_apply_of_integrable (κ : Kernel α β) [IsSFiniteKernel κ]
    {a : β → ℝ} (ha : Measurable a) {s : α} (hint : Integrable (fun t ↦ exp (a t)) (κ s)) :
    κ.expTilt a s = (κ s).tilted a := by
  rw [κ.expTilt_apply ha, Measure.tilted]
  rcases eq_zero_or_neZero (κ s) with h0 | _
  · simp [h0]
  simp_rw [exp_sub, exp_log (integral_exp_pos hint)]

/-- The fibrewise normalized tilt of a kernel has mass one on every fibre with a nonzero
normalizing integral. -/
theorem expTilt_apply_univ (κ : Kernel α β) [IsSFiniteKernel κ]
    {a : β → ℝ} (ha : Measurable a) {s : α} (hs : ∫ t, exp (a t) ∂κ s ≠ 0) :
    κ.expTilt a s Set.univ = 1 := by
  have hint : Integrable (fun t ↦ exp (a t)) (κ s) := by
    by_contra h
    exact hs (integral_undef h)
  have : NeZero (κ s) := ⟨fun h0 ↦ hs (by simp [h0])⟩
  have := isProbabilityMeasure_tilted hint
  rw [κ.expTilt_apply_of_integrable ha hint, measure_univ]

end ProbabilityTheory.Kernel

