/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Skorokhod.Coupling
import TauCeti.MeasureTheory.Measure.UnitIntervalMap.Convergent

/-!
# Skorokhod's representation theorem

Weakly convergent probability measures on a metrizable second-countable space with a standard
Borel measurable structure in which the open sets of the given topology are measurable are the laws
of measurable functions on the unit interval that converge almost everywhere. The proof
first obtains a convergent joint law using
`ProbabilityMeasure.exists_jointLaw_tendsto_ae_of_tendsto`, then transports it to the unit
interval using `Measure.exists_unitInterval_realization_of_tendsto_ae`. The marginal equalities
for the transported coordinates follow by composing their laws with the two coordinate projections.

For the classical representation theorem, see Billingsley, *Convergence of Probability Measures*,
second edition (1999), Theorem 6.7, p. 70. The transport supplier adapts Igor Kortchemski's
`BGW.Probability.exists_tendsto_ae_unitInterval_of_commonSpace` from
`BGW/Probability/SkorokhodRepresentationTransport.lean` in random-trees-lean v1.0.1.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

/-- **Skorokhod's representation theorem.** On a metrizable second-countable space with a
standard Borel measurable structure in which open sets are measurable, weakly convergent probability
measures are the laws of random elements on `[0, 1]` with Lebesgue measure that converge almost
surely. -/
theorem exists_tendsto_ae_of_tendsto {S : Type*} [TopologicalSpace S]
    [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [StandardBorelSpace S]
    {P : ℕ → ProbabilityMeasure S} {Q : ProbabilityMeasure S}
    (h : Tendsto P atTop (𝓝 Q)) :
    ∃ (Y : ℕ → unitInterval → S) (Y₀ : unitInterval → S), (∀ n, Measurable (Y n)) ∧
      Measurable Y₀ ∧ (∀ n, (volume : Measure unitInterval).map (Y n) = P n) ∧
      (volume : Measure unitInterval).map Y₀ = Q ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval), Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)) := by
  have : BorelSpace S :=
    (measurable_id : Measurable (@id S)).borelSpace_codomain Function.surjective_id
  obtain ⟨γ, hlimit, hseq, hconv⟩ := exists_jointLaw_tendsto_ae_of_tendsto h
  have hcoord (n : ℕ) : Measurable (fun p : S × (ℕ → S) ↦ p.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  obtain ⟨Y, Y₀, hY, hY₀, -, hYlaw, hY₀law, hYconv⟩ :=
    (γ : Measure (S × (ℕ → S))).exists_unitInterval_realization_of_tendsto_ae
      (X := fun n p ↦ p.2 n) (Y := Prod.fst) (fun n ↦ (hcoord n).aemeasurable) hconv
  exact ⟨Y, Y₀, hY, hY₀, fun n ↦ (hYlaw n).trans (hseq n), hY₀law.trans hlimit, hYconv⟩

end MeasureTheory.ProbabilityMeasure
