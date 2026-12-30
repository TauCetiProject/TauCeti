/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Reflected
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
import TauCeti.Data.ENNReal.Operations

/-!
# Examples: the strong Markov property of the reflected process

Instances of `TauCeti.IsLevyProcessInLaw.reflected_strongMarkov` and
`TauCeti.IsLevyProcessInLaw.reflected_strongMarkov_of_eq_zero` for the coordinate process on the
space of real càdlàg paths.

* The strong Markov property of the path reflected at its running infimum, under a law for which the
  coordinate process is spectrally positive, for a general filtration and an almost surely finite
  stopping time.
* The reflected path of a Lévy process vanishes at the first-passage time below a level `-a`. If
  this time is almost surely finite, the reflected path starts afresh from `0` there: what follows
  is independent of the past and distributed as the whole reflected path.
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
    {τ : Cadlag ℝ → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ x ∂Q, τ x ≠ ⊤)
    {G : (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G) {A : Set (Cadlag ℝ)}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ x in A, G (fun t ↦ reflected x ((τ x).untopA + t)) ∂Q =
      ∫⁻ x in A, ∫⁻ y, G (reflectFrom (reflected x (τ x).untopA) y) ∂Q ∂Q :=
  hQ.isLevyProcess.reflected_strongMarkov (Y := id) hℱ hind hτ hfin hG hA

/-- If the first-passage time `T` of a Lévy process below `-a` is almost surely finite, then the
reflected path starts afresh from `0` at `T`: its path after `T` is independent of the past at `T`,
with the law of the whole reflected path. -/
example (hX : IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q) {a : ℝ}
    (hfin : ∀ᵐ x ∂Q, firstPassageBelow a x ≠ ⊤) {G : (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {A : Set (Cadlag ℝ)}
    (hA : MeasurableSet[((adapted_canonicalFiltration ℝ).isStoppingTime_firstPassageBelow
      a).measurableSpace] A) :
    ∫⁻ x in A, G (fun t ↦ reflected x ((firstPassageBelow a x).toNNReal + t)) ∂Q =
      Q A * ∫⁻ x, G (reflected x) ∂Q := by
  have := hX.isProbabilityMeasure
  obtain ⟨hℱ, hind, hT⟩ := (canonicalFiltration ℝ).isStoppingTime_firstPassageBelow (Q := Q)
    (adapted_canonicalFiltration ℝ).stronglyAdapted
    fun s t hst ↦ hX.hasIndepIncrements.indep_comap_sub_canonicalFiltration hX.ae_eval_zero hst
  have huntop : ∀ᵐ x ∂Q.restrict A,
      WithTop.untopA (firstPassageBelow a x) = (firstPassageBelow a x).toNNReal :=
    ae_restrict_of_ae <| hfin.mono fun _ ↦ ENNReal.untopA_eq_toNNReal
  calc ∫⁻ x in A, G (fun t ↦ reflected x ((firstPassageBelow a x).toNNReal + t)) ∂Q
      = ∫⁻ x in A, G (fun t ↦ reflected x (WithTop.untopA (firstPassageBelow a x) + t)) ∂Q :=
        lintegral_congr_ae <| huntop.mono fun _ hx ↦ by simp only [hx]
    _ = Q A * ∫⁻ x, G (reflected x) ∂Q :=
        hX.reflected_strongMarkov_of_eq_zero (Y := id) hℱ hind (hT a) hfin hG hA <|
          huntop.mono fun x hx ↦ by rw [hx, id_eq, reflected_firstPassageBelow]

end TauCeti.Examples.LevyReflected
