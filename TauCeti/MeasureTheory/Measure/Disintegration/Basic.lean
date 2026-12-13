/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Restricting a disintegration formula to subsets of the base

Let `π : X → B`, `μ` a measure on `X`, `ν` a measure on `B` and `𝔪 : B → Measure X`. An
integration formula `∫⁻ x, F (π x, x) ∂μ = ∫⁻ t, ∫⁻ x, F (t, x) ∂𝔪 t ∂ν` for measurable
`F : B × X → ℝ≥0∞` restricts to `∫⁻ x in π ⁻¹' S, f x ∂μ = ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν` for a
measurable `S ⊆ B` whose preimage is null measurable and a measurable `f : X → ℝ≥0∞`: apply it to
`F (t, x) = S.indicator 1 t * f x`.

## Main results

* `TauCeti.setLIntegral_preimage_eq_of_disintegration`: the restricted identity.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {μ : Measure X}
  {ν : Measure B} {π : X → B} {𝔪 : B → Measure X}

/-- An integration formula `∫⁻ x, F (π x, x) ∂μ = ∫⁻ t, ∫⁻ x, F (t, x) ∂𝔪 t ∂ν` for measurable
`F : B × X → ℝ≥0∞`, as in `TauCeti.eq_of_continuous_lintegral_of_disintegration`, gives the
disintegration identity for every measurable `f : X → ℝ≥0∞` over every measurable subset `S` of
the base whose preimage `π ⁻¹' S` is null measurable for `μ` (for instance, every measurable `S`
when `π` is measurable). -/
theorem setLIntegral_preimage_eq_of_disintegration
    (hμ : ∀ F : B × X → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (π x, x) ∂μ = ∫⁻ t, ∫⁻ x, F (t, x) ∂𝔪 t ∂ν)
    {S : Set B} (hS : MeasurableSet S) (hpre : NullMeasurableSet (π ⁻¹' S) μ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in π ⁻¹' S, f x ∂μ = ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν := by
  have hF : Measurable fun p : B × X ↦ S.indicator 1 p.1 * f p.2 :=
    ((measurable_const.indicator hS).comp measurable_fst).mul (hf.comp measurable_snd)
  calc
    ∫⁻ x in π ⁻¹' S, f x ∂μ = ∫⁻ x, S.indicator 1 (π x) * f x ∂μ := by
      rw [← lintegral_indicator₀ hpre]
      congr with x
      rw [← indicator_comp_right π, ← indicator_mul_left]
      simp only [Function.comp_apply, Pi.one_apply, one_mul]
    _ = ∫⁻ t, ∫⁻ x, S.indicator 1 t * f x ∂𝔪 t ∂ν := hμ _ hF
    _ = ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν := by
      rw [← lintegral_indicator hS]
      congr with t
      rw [lintegral_const_mul _ hf]
      exact (indicator_mul_left S 1 fun t ↦ ∫⁻ x, f x ∂𝔪 t).symm.trans <| by
        simp only [Pi.one_apply, one_mul]

end TauCeti
