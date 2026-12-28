/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.InitialLaw

/-!
# Scaling a Brownian path that starts at one

Let `ω` be a Brownian path started at `1`. Scaling it by `√4 = 2` about its initial value keeps the
value `1` at time `0` and doubles the increments: the increment over `[0, 1]` has variance `4`.
Multiplying the whole path by `2` gives a path that starts at `2`, so the two laws differ.

## Main results

* `TauCeti.Examples.BrownianInitialLaw.hasLaw_eval_zero`: the scaled path starts at `1`.
* `TauCeti.Examples.BrownianInitialLaw.hasLaw_eval_sub_eval`: its increment over `[s, t]` is
  centred Gaussian of variance `4 (t - s)`.
* `TauCeti.Examples.BrownianInitialLaw.scaledLaw_ne_map_smul`: its law is not the law of twice
  the path.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Examples.BrownianInitialLaw

/-- The law of a Brownian path started at `1`, scaled by `√4` about its initial value. -/
noncomputable def scaledLaw : Measure C(ℝ≥0, ℝ) :=
  (wienerMeasure.startKernel 1).map (.scaleFrom ℝ 0 √((4 : ℝ≥0) : ℝ))

private theorem hasLaw_scaledLaw :
    HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) (.dirac 1) scaledLaw ∧
      ∀ s t, s ≤ t → HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω s) (gaussianReal 0 (4 * (t - s)))
        scaledLaw := by
  obtain ⟨h₀, -, -, h₁⟩ := (eq_map_scaleFrom_startKernel_wienerMeasure_iff (φ := .id ℝ≥0)
    monotone_id rfl 4 (r := .dirac 1) (ν := scaledLaw)).1 (by
      simp [scaledLaw, Measure.dirac_bind wienerMeasure.startKernel.measurable, bot_eq_zero'])
  exact ⟨by simpa using h₀, by simpa using h₁⟩

/-- The scaled path starts at `1`. -/
theorem hasLaw_eval_zero : HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) (.dirac 1) scaledLaw :=
  hasLaw_scaledLaw.1

/-- The increment of the scaled path over `[s, t]` is centred Gaussian of variance `4 (t - s)`. This
is the law of twice an increment of Brownian motion. -/
theorem hasLaw_eval_sub_eval {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω s) (gaussianReal 0 (4 * (t - s))) scaledLaw :=
  hasLaw_scaledLaw.2 s t hst

/-- Multiplying the whole path by `2` gives another law, because that path starts at `2`. -/
theorem scaledLaw_ne_map_smul :
    scaledLaw ≠ (wienerMeasure.startKernel 1).map ((2 : ℝ) • ·) := by
  intro h
  have hm : Measurable fun ω : C(ℝ≥0, ℝ) ↦ (2 : ℝ) • ω := Continuous.measurable (by fun_prop)
  have h₁ := (Measure.hasLaw_eval_startKernel_comp (r := .dirac 1)
    ae_eval_zero_wienerMeasure).ae_eq_of_dirac
  rw [Measure.dirac_bind wienerMeasure.startKernel.measurable] at h₁
  have h₂ := hasLaw_eval_zero.ae_eq_of_dirac
  rw [h] at h₂
  obtain ⟨ω, h₃, h₄⟩ := (h₁.and (ae_of_ae_map hm.aemeasurable h₂)).exists
  norm_num [h₃] at h₄

end TauCeti.Examples.BrownianInitialLaw
