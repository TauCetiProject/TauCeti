/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Reflected
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic

/-!
# Examples: the strong Markov property of the reflected process

Instances of `TauCeti.IsLevyProcessInLaw.reflected_strongMarkov` and
`TauCeti.IsLevyProcessInLaw.reflected_runningInf_strongMarkov_firstPassageBelow` for the coordinate
process on the space of real càdlàg paths.

* The strong Markov property of the path reflected at its running infimum, under a law for which the
  coordinate process is spectrally positive, for a general filtration and an almost surely finite
  stopping time of its right-continuous hull.
* The reflected path of a Lévy process vanishes at the first-passage time below a level `-a`. On the
  event that this time is finite, the reflected path starts afresh from `0` there: what follows is
  independent of the past and distributed as the whole reflected path.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Cadlag
open scoped ENNReal NNReal

namespace TauCeti.Examples.LevyReflected

variable {Q : Measure (Cadlag ℝ)}

/-- The strong Markov property of the reflected coordinate process under the law of a spectrally
positive Lévy process. -/
example (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Cadlag ℝ)))
    (hℱ : StronglyAdapted ℱ fun t (x : Cadlag ℝ) ↦ x t)
    (hind : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun x : Cadlag ℝ ↦ x t - x s) inferInstance) (ℱ s) Q)
    {τ : Cadlag ℝ → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ.rightCont τ) (hfin : ∀ᵐ x ∂Q, τ x ≠ ⊤)
    {G : (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G) {A : Set (Cadlag ℝ)}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ x in A, G (fun t ↦ reflected x ((τ x).untopA + t)) ∂Q =
      ∫⁻ x in A, ∫⁻ y, G (reflectFrom (reflected x (τ x).untopA) y) ∂Q ∂Q := by
  simpa only [Function.comp_apply, ← shift_apply] using
    hQ.isLevyProcess.reflected_strongMarkov (Y := fun x ↦ x) hℱ hind hτ hA (ae_restrict_of_ae hfin)
      (hG.comp (Measurable.of_eval measurable_eval))

/-- The reflected path of a Lévy process starts afresh from `0` at its first-passage time `T` below
`-a`: on the event that `T` is finite, its path after `T` is independent of the past at `T`, with
the law of the whole reflected path. -/
example (hX : IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q) {a : ℝ}
    {G : (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G) {A : Set (Cadlag ℝ)}
    (hA : MeasurableSet[((adapted_canonicalFiltration ℝ).isStoppingTime_firstPassageBelow
      a).measurableSpace] A) :
    ∫⁻ x in A ∩ {x | firstPassageBelow a x ≠ ⊤},
        G (fun t ↦ reflected x ((firstPassageBelow a x).toNNReal + t)) ∂Q =
      Q (A ∩ {x | firstPassageBelow a x ≠ ⊤}) * ∫⁻ x, G (reflected x) ∂Q := by
  have := hX.isProbabilityMeasure
  simpa only [Function.comp_apply, ← shift_apply] using
    hX.reflected_runningInf_strongMarkov_firstPassageBelow (Y := fun x ↦ x)
      (adapted_canonicalFiltration ℝ).stronglyAdapted
      (fun _ _ hst ↦ hX.hasIndepIncrements.indep_comap_sub_canonicalFiltration hX.ae_eval_zero hst)
      hA (hG.comp ((Measurable.of_eval measurable_eval).comp measurable_fst))

end TauCeti.Examples.LevyReflected
