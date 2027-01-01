/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Probability.Process.Predictable.Measure

/-!
# Itô integrals under a change of the sample space

Let `f : Ω → Ω'` be a measure-preserving map of filtered probability spaces, measurable at every
time for the σ-algebras of the two filtrations. If `I` is an Itô integral of `H` against `W` on
`Ω'`, then `I t (f ω)` is an Itô integral of `H t (f ω)` against `W t (f ω)` on `Ω`. In
particular an Itô integral whose integrand is a functional of a path is itself a functional of this
path. Nothing is assumed of the integrator. For the corresponding statement about the `L²` integral
on a finite horizon see
`TauCeti.Probability.IsFilteredPreBrownianReal.l2Integral_compMeasurePreserving`.

## Main results

* `TauCeti.Probability.IsItoIntegral.comp_measurePreserving`: the pullback of an Itô integral.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
  {Q : Measure Ω'} {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 m'} {W H I : ℝ≥0 → Ω' → ℝ}

/-- **Pullback of an Itô integral.** Along a measure-preserving map `f` which is measurable at every
time for the two filtrations, an Itô integral of `H` against `W` pulls back to an Itô integral of
the pullback of `H` against the pullback of `W`. -/
theorem IsItoIntegral.comp_measurePreserving (hI : IsItoIntegral 𝒢 Q W H I) {f : Ω → Ω'}
    (hf : MeasurePreserving f P Q) (hℱ : ∀ t, Measurable[ℱ t, 𝒢 t] f) :
    IsItoIntegral ℱ P (fun t ω ↦ W t (f ω)) (fun t ω ↦ H t (f ω)) (fun t ω ↦ I t (f ω)) where
  isStronglyPredictable :=
    StronglyMeasurable.comp_measurable hI.isStronglyPredictable
      (ℱ.measurable_prodMap_predictable 𝒢 hℱ)
  ae_continuous := hf.quasiMeasurePreserving.ae hI.ae_continuous
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, hE, hG⟩ := hI.exists_approx t
    have hle (p : Ω' → Prop) : P {ω | p (f ω)} ≤ Q {ω | p ω} :=
      (Measure.le_map_apply hf.measurable.aemeasurable {ω | p ω}).trans_eq (by rw [hf.map_eq])
    have hhold (k : ℕ) (s : ℝ≥0) (ω : Ω) : Finance.simpleHolding (τ k) (n k)
        (fun j ω ↦ a k j (f ω)) s ω = Finance.simpleHolding (τ k) (n k) (a k) s (f ω) := by
      simp only [Finance.simpleHolding_def]
    have hgain (k : ℕ) (ω : Ω) : Finance.simpleGains (τ k) (n k) (fun j ω ↦ a k j (f ω))
        (fun t ω ↦ W t (f ω)) t ω = Finance.simpleGains (τ k) (n k) (a k) W t (f ω) := by
      simp only [Finance.simpleGains_def]
    refine ⟨n, τ, fun k j ω ↦ a k j (f ω), hτ, fun k j hj ↦ (ha k j hj).comp_measurable (hℱ _),
      fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · simp only [hhold]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hE ε hε)
        (fun _ ↦ zero_le) fun k ↦ hle fun ω ↦
          ε ≤ ∫⁻ s, ‖Finance.simpleHolding (τ k) (n k) (a k) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t
    · simp only [hgain]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hG ε hε)
        (fun _ ↦ zero_le) fun k ↦ hle fun ω ↦
          ε ≤ edist (Finance.simpleGains (τ k) (n k) (a k) W t ω) (I t ω)

end TauCeti.Probability
