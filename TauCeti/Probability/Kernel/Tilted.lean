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

/-- An integrable exponential weight on a nonzero fibre gives a probability measure. -/
theorem isProbabilityMeasure_expTilt_apply (κ : Kernel α β) [IsSFiniteKernel κ]
    {a : β → ℝ} (ha : Measurable a) {s : α} [NeZero (κ s)]
    (hint : Integrable (fun t ↦ exp (a t)) (κ s)) :
    IsProbabilityMeasure (κ.expTilt a s) := by
  rw [κ.expTilt_apply_of_integrable ha hint]
  exact isProbabilityMeasure_tilted hint

/-- On a nonintegrable fibre, the exponential tilt retains the unnormalized weight. -/
theorem expTilt_apply_of_not_integrable (κ : Kernel α β) [IsSFiniteKernel κ]
    {a : β → ℝ} (ha : Measurable a) {s : α}
    (hint : ¬Integrable (fun t ↦ exp (a t)) (κ s)) :
    κ.expTilt a s = (κ s).withDensity fun t ↦ ENNReal.ofReal (exp (a t)) := by
  rw [κ.expTilt_apply ha, integral_undef hint, log_zero]
  simp_rw [sub_zero]

/-- An exponential tilt of a zero fibre is zero. -/
@[simp]
theorem expTilt_apply_eq_zero (κ : Kernel α β) [IsSFiniteKernel κ]
    (a : β → ℝ) {s : α} (hs : κ s = 0) : κ.expTilt a s = 0 := by
  rw [expTilt_def]
  exact Measure.absolutelyContinuous_zero_iff.mp
    (hs ▸ Kernel.withDensity_absolutelyContinuous _ s)

/-- Constant potentials preserve probability fibres. -/
@[simp]
theorem expTilt_const_apply (κ : Kernel α β) [IsSFiniteKernel κ]
    (c : ℝ) (s : α) [IsProbabilityMeasure (κ s)] :
    κ.expTilt (fun _ ↦ c) s = κ s := by
  rw [κ.expTilt_apply_of_integrable measurable_const (by simp)]
  exact tilted_const _ _

/-- Constant potentials preserve Markov kernels. -/
@[simp]
theorem expTilt_const (κ : Kernel α β) [IsMarkovKernel κ] (c : ℝ) :
    κ.expTilt (fun _ ↦ c) = κ := by
  ext1 s
  exact κ.expTilt_const_apply c s

/-- Reweighting a kernel by an exponential adds its potential inside the normalizing integral. -/
theorem integral_exp_withDensity_exp (κ : Kernel α β) [IsSFiniteKernel κ]
    {c : β → ℝ} (hc : Measurable c) (a : β → ℝ) (s : α) :
    ∫ t, exp (a t) ∂(κ.withDensity fun _ t ↦ (exp (c t)).toNNReal) s =
      ∫ t, exp ((c + a) t) ∂κ s := by
  rw [Kernel.integral_withDensity ((hc.comp measurable_snd).exp.real_toNNReal)]
  simp_rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (exp_pos _).le,
    ← exp_add, Pi.add_apply]

/-- Exponentially reweighting the base kernel adds to the tilt potential. -/
theorem expTilt_withDensity_exp (κ : Kernel α β) [IsSFiniteKernel κ]
    {c a : β → ℝ} (hc : Measurable c) (ha : Measurable a) :
    (κ.withDensity fun _ t ↦ (exp (c t)).toNNReal).expTilt a = κ.expTilt (c + a) := by
  have hf : Measurable (Function.uncurry fun (_ : α) t ↦ (exp (c t)).toNNReal) :=
    (hc.comp measurable_snd).exp.real_toNNReal
  rw [expTilt_def, expTilt_def, ← Kernel.withDensity_mul hf
    (Kernel.measurable_uncurry_ofReal_exp_sub_log_integral _ ha)]
  congr 1
  funext s t
  rw [κ.integral_exp_withDensity_exp hc a, ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Pi.add_apply, add_sub_assoc]

/-- The fibrewise normalized tilt of a kernel has mass one on every fibre with a nonzero
normalizing integral. -/
theorem expTilt_apply_univ (κ : Kernel α β) [IsSFiniteKernel κ]
    {a : β → ℝ} (ha : Measurable a) {s : α} (hs : ∫ t, exp (a t) ∂κ s ≠ 0) :
    κ.expTilt a s Set.univ = 1 := by
  have hint : Integrable (fun t ↦ exp (a t)) (κ s) := by
    by_contra h
    exact hs (integral_undef h)
  have : NeZero (κ s) := ⟨fun h0 ↦ hs (by simp [h0])⟩
  have := κ.isProbabilityMeasure_expTilt_apply ha hint
  exact measure_univ

end ProbabilityTheory.Kernel

