/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Stopped
import TauCeti.Probability.HasLaw

/-!
# Examples for the Brownian bridge before a fixed time

The law of the Brownian bridge stopped at a time `a < 1` has a density with respect to the law of
Brownian motion stopped at `a`. At `a = 1` there is no density: the bridge almost surely ends at
`0`, an event of probability `0` for Brownian motion.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval TauCeti

/-- At time `1` the law of the bridge is not absolutely continuous with respect to the law of
Brownian motion. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {b : Ω → C(I, ℝ)} {P : Measure Ω}
    {B : Ω' → C(I, ℝ)} {P' : Measure Ω'} (hb : IsBrownianBridge b P) (hB : IsBrownianOnUnit B P') :
    ¬ P.map (fun ω ↦ stopAt 1 (b ω)) ≪ P'.map (fun ω ↦ stopAt 1 (B ω)) := by
  intro h
  have := hb.isProbabilityMeasure
  have hstop : Measurable (stopAt 1 : C(I, ℝ) → C(I, ℝ)) := (continuous_stopAt 1).measurable
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  -- Brownian motion almost surely does not end at `0`, and absolute continuity gives this to `b`.
  have hB1 : ∀ᵐ ω ∂P', B ω 1 ≠ 0 :=
    (hB.hasLaw_eval 1).ae (by simpa using (gaussianReal 0 1).ae_ne 0)
  have hB1' : ∀ᵐ f ∂P'.map fun ω ↦ stopAt 1 (B ω), f 1 ≠ 0 :=
    (ae_map_iff (hstop.comp_aemeasurable hB.aemeasurable)
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const).compl).2
      (by simpa using hB1)
  have hb1 := ae_of_ae_map (hstop.comp_aemeasurable hb.aemeasurable) (h.ae_le hB1')
  obtain ⟨ω, h1, h0⟩ := (hb1.and hb.ae_eval_one).exists
  simp [h0] at h1
