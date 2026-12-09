/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Memorylessness above an independent random threshold

Let `Z` have the exponential law of rate `r` and be independent of a sub-σ-algebra `m`, and let
`X` be an `m`-measurable threshold that is nonnegative on an event `A` of `m`. Then on the event
`A ∩ {X < Z}` the excess `Z - X` again has the exponential law of rate `r`, and it is independent
of that event: for every measurable `g ≥ 0`,

  `∫⁻ ω in A ∩ {X < Z}, g (Z ω - X ω) ∂P = P (A ∩ {X < Z}) * ∫⁻ x, g x ∂expMeasure r`.

This is the memoryless property of the exponential law with a random threshold in place of a
fixed one. It computes the overshoot of a random walk with exponential upward jumps over a level:
the walk crosses the level by a jump that exceeds a threshold determined by the past, and the
amount by which it crosses is again exponential.

The proof freezes the threshold: given `m`, the joint law of `X` and `Z` restricted to `A` is a
product, so integrating `Z` out first reduces the claim to the deterministic memoryless property
`TauCeti.Probability.setLIntegral_Ioi_comp_sub_expMeasure`.

## Main results

* `TauCeti.Probability.setLIntegral_comp_sub_of_indep_expMeasure`: the identity above.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {X Z : Ω → ℝ} {A : Set Ω} {r : ℝ}

/-- **Memorylessness above an independent threshold.** Let `Z` have the exponential law and be
independent of `m`, and let the `m`-measurable threshold `X` be almost surely nonnegative on the
event `A ∈ m`. Then integrating a function of the excess `Z - X` over `A ∩ {X < Z}` gives the
probability of that event times the integral of the function against the exponential law. -/
theorem setLIntegral_comp_sub_of_indep_expMeasure (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hZ : Measurable Z) (hlaw : HasLaw Z (expMeasure r) P)
    (hindep : Indep (MeasurableSpace.comap Z inferInstance) m P) (hA : MeasurableSet[m] A)
    (hXA : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ X ω) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in A ∩ {ω | X ω < Z ω}, g (Z ω - X ω) ∂P =
      P (A ∩ {ω | X ω < Z ω}) * ∫⁻ x, g x ∂expMeasure r := by
  have hX' : Measurable X := hX.mono hm le_rfl
  have hprod := map_restrict_prodMk_eq_prod_of_indep hm hX hZ hindep hA
  rw [hlaw.map_eq] at hprod
  set ν := (P.restrict A).map X
  -- Integrating out `Z` first, with the threshold `X` frozen.
  have key (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ ω in A ∩ {ω | X ω < Z ω}, f (Z ω - X ω) ∂P =
        ∫⁻ x, ∫⁻ z in Ioi x, f (z - x) ∂expMeasure r ∂ν := by
    have hT : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hF : Measurable ({p : ℝ × ℝ | p.1 < p.2}.indicator fun p ↦ f (p.2 - p.1)) :=
      (hf.comp (measurable_snd.sub measurable_fst)).indicator hT
    have h1 := lintegral_map hF (hX'.prodMk hZ) (μ := P.restrict A)
    rw [hprod, lintegral_prod _ hF.aemeasurable] at h1
    rw [inter_comm, ← Measure.restrict_restrict (measurableSet_lt hX' hZ),
      ← lintegral_indicator (measurableSet_lt hX' hZ)]
    simp_rw [← lintegral_indicator measurableSet_Ioi]
    simp only [indicator_apply, mem_ofPred_eq, mem_Ioi] at h1 ⊢
    exact h1.symm
  have hν : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_map_iff hX'.aemeasurable measurableSet_Ici]
    exact (ae_restrict_iff' (hm A hA)).2 hXA
  have hone := key (fun _ ↦ 1) measurable_const
  simp only [setLIntegral_one] at hone
  rw [key g hg, hone, ← lintegral_mul_const'' _ ?_]
  · exact lintegral_congr_ae (hν.mono fun x hx ↦ setLIntegral_Ioi_comp_sub_expMeasure hx hg)
  · exact (Antitone.measurable fun a b hab ↦ measure_mono (Ioi_subset_Ioi hab)).aemeasurable

end TauCeti.Probability
