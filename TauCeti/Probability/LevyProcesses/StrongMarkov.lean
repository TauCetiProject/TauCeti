/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.LevyProcesses.Basic
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Stopping
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue

/-!
# The strong Markov property of Lévy processes

Let `X` be a Lévy process in law, jointly measurable in time and `ω`, with almost surely
right-continuous paths, and adapted to a filtration `ℱ` such that every increment `X t - X s`,
`s ≤ t`, is independent of `ℱ s`. The natural filtration of `X` is one
(`ProbabilityTheory.HasIndepIncrements.indep_comap_sub_natural`). Restarted at an
almost surely finite stopping time `τ`, the process `t ↦ X (τ + t) - X τ` is again a Lévy process in
law, with the path law of `X`, and its path is independent of the σ-algebra `ℱ_τ` of the past.
Neither completeness nor right continuity of `ℱ` is assumed.

The same holds at stopping times of the right-continuous hull `ℱ.rightCont`, since the increments
are also independent of the past for this larger filtration. If every path is right-continuous,
first entrance times into open sets are stopping times of the hull, but in general not of `ℱ`.

At a fixed time `s`, the restarted process is a Lévy process in law without any path regularity
(`TauCeti.IsLevyProcessInLaw.shift`), with the path law of `X`
(`TauCeti.IsLevyProcessInLaw.hasLaw_shift`), and independent of `ℱ s`
(`MeasureTheory.Adapted.indep_comap_shift_sub`). The general restart theorems
`MeasureTheory.IsStoppingTime.hasLaw_stoppedValue_add_const_sub_stoppedValue` and
`MeasureTheory.IsStoppingTime.indep_stoppedValue_add_const_sub_stoppedValue` carry the law and the
independence over to `τ`. Joint measurability is used here for the measurability of
`X (τ + t) - X τ`, which is part of the definition of a Lévy process in law. It holds if every path
is right-continuous (`MeasureTheory.Adapted.isProgressive_of_isRightContinuous`).

## Main results

* `TauCeti.IsLevyProcessInLaw.strongMarkov`: the strong Markov property.
* `TauCeti.IsLevyProcessInLaw.strongMarkov_rightCont`: the strong Markov property at stopping times
  of the right-continuous hull of the filtration.

## References

* J. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités de
  Saint-Flour, Lecture Notes in Mathematics 307, Springer, 1973; translated with notes by
  P. Ouwehand as *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 1.4.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 40.10.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}

/-- **The strong Markov property of a Lévy process.** Let `X` be a Lévy process in law, jointly
measurable in time and `ω`, with almost surely right-continuous paths, adapted to `ℱ` and with every
increment `X t - X s`, `s ≤ t`, independent of `ℱ s`. If `τ` is an almost surely finite stopping
time of `ℱ`, then `t ↦ X (τ + t) - X τ` is a Lévy process in law, its path law is that of `X`, and
its path is independent of the σ-algebra of `τ`. On the null event `{τ = ⊤}`, the fixed time
`(⊤ : WithTop ℝ≥0).untopA` replaces `τ`. -/
theorem strongMarkov (hX : IsLevyProcessInLaw X P) (hXm : Measurable (Function.uncurry X))
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsLevyProcessInLaw (fun t ω ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω) P ∧
      P.map (fun ω t ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω) = P.map (fun ω t ↦ X t ω) ∧
      Indep (.comap (fun ω t ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω) inferInstance)
        hτ.measurableSpace P := by
  have := hX.isProbabilityMeasure
  have hshift := hℱ.adapted.indep_comap_shift_sub hindep
  -- The general restart theorems use `X` stopped at `τ + t`, which agrees off `{τ = ⊤}`.
  have hae : (fun ω (t : ℝ≥0) ↦ stoppedValue X (fun ω' ↦ τ ω' + t) ω - stoppedValue X τ ω) =ᵐ[P]
      fun ω t ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω :=
    hfin.mono fun ω hω ↦ funext fun t ↦
      (stoppedValue_add_const_sub_stoppedValue t hω).trans (by simp only [stoppedValue])
  have hlaw := (hτ.hasLaw_stoppedValue_add_const_sub_stoppedValue hfin hrc hX.hasLaw_shift
    hshift).congr hae.symm
  have hτm : Measurable fun ω ↦ (τ ω).untopA := hτ.measurable'.untopA
  have hm (t : ℝ≥0) : Measurable fun ω ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω :=
    (hXm.comp ((hτm.add_const t).prodMk measurable_id)).sub
      (hXm.comp (hτm.prodMk measurable_id))
  have hpath : HasLaw (fun ω t ↦ X t ω) (P.map fun ω t ↦ X t ω) P :=
    hasLaw_map (Measurable.of_eval hX.measurable).aemeasurable
  exact ⟨hX.of_identDistrib hm (hpath.identDistrib hlaw), hlaw.map_eq,
    (hτ.indep_stoppedValue_add_const_sub_stoppedValue hfin hrc hX.hasLaw_shift
      hshift).comap_congr_left hae⟩

/-- **The strong Markov property for the right-continuous hull.** Under the hypotheses of
`TauCeti.IsLevyProcessInLaw.strongMarkov` on `X` and `ℱ`, the conclusion also holds at the almost
surely finite stopping times of `ℱ.rightCont`, with the σ-algebra of `τ` for `ℱ.rightCont`. -/
theorem strongMarkov_rightCont (hX : IsLevyProcessInLaw X P)
    (hXm : Measurable (Function.uncurry X)) (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (hτ : IsStoppingTime ℱ.rightCont τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsLevyProcessInLaw (fun t ω ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω) P ∧
      P.map (fun ω t ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω) = P.map (fun ω t ↦ X t ω) ∧
      Indep (.comap (fun ω t ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω) inferInstance)
        hτ.measurableSpace P := by
  have := hX.isProbabilityMeasure
  refine hX.strongMarkov hXm hrc (fun t ↦ (hℱ t).mono (ℱ.le_rightCont t)) (fun s t hst ↦ ?_) hτ hfin
  -- The increment over `[s, t]` is one coordinate of the process of all increments after `s`.
  exact indep_of_indep_of_le_left
    (hℱ.adapted.indep_comap_sub_Ici_rightCont hindep (hrc.mono fun _ hω ↦ hω s))
    (MeasurableSpace.comap_le_comap_pi (g := fun (u : Set.Ici s) ω ↦ X u ω - X s ω) ⟨t, hst⟩)

end TauCeti.IsLevyProcessInLaw
