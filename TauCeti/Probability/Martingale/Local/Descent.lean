/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Completion
public import TauCeti.Probability.Martingale.CountableStopping
public import TauCeti.Probability.Martingale.Local.Dominated
public import TauCeti.Probability.Process.CountableLevelLocalizer
import TauCeti.Probability.Process.LocalProperty

/-!
# Descent of continuous local martingales to smaller filtrations

On a finite measure space, consider a process strongly adapted to a smaller filtration whose paths
are almost surely continuous, with the same value at a time as at any time it covers. It remains a
native local martingale there if it is a native local martingale in a larger filtration on the same
measure space. Neither filtration needs completeness or right continuity. The conclusion supplies
actual stopping times of the smaller filtration, not just martingale versions of stopped paths.
This allows constructions made with extra information to be used on the original filtration.

The time index is any second-countable conditionally complete linear order with a least element and
the order topology. The condition on covering pairs is void on a densely ordered index such as
`ℝ≥0`. In general, together with continuity, it says that the paths are càdlàg without jumps.

Localizing times with countable ranges constructed in the smaller filtration bound the stopped
stages, without any moment assumption on the initial value. Countable-range stopping preserves
native local martingales; boundedness then makes these stages true martingales in the larger
filtration, and their adaptedness gives the smaller-filtration martingale identities.
A second theorem allows the larger filtration to live on the completed ambient space, using
`ProbabilityTheory.Locally.martingale_completion_iff` to transfer the resulting raw localizers
back unchanged.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ 𝒢 : Filtration ι m} {X : ι → Ω → E}

/-- On a finite measure space, a process strongly adapted to a smaller filtration whose paths are
almost surely continuous, with the same value at a time as at any time it covers, is a native local
martingale there whenever it is one in a larger filtration on the same measure space. No usual
conditions or integrability of the initial value are assumed. On a densely ordered index, the
condition `hcov` on covering pairs is void. -/
theorem StronglyAdapted.locally_martingale_of_le (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → X t ω = X s ω)
    (hFG : ∀ t, ℱ t ≤ 𝒢 t)
    (hlocal : Locally (fun Y ↦ Martingale Y 𝒢 P) 𝒢 X P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P := by
  obtain ⟨η, hη, hcount, hbound⟩ :=
    hX.exists_isLocalizingSequence_countable_range_norm_stopIndicator_le hc hcov
  refine locally_iff_stopIndicator.mpr ⟨η, hη, fun n ↦ ?_⟩
  have hZF := hX.stopIndicator_of_countable_range (hη.isStoppingTime n) (hcount n)
  -- Upgrade in the larger filtration, then restrict the martingale test events.
  have hm : Martingale (stopIndicator (η n) X) 𝒢 P :=
    StronglyAdapted.martingale_of_locally_martingale_of_bounded (fun t ↦ (hZF t).mono (hFG t))
      (hlocal.martingale_stopIndicator_of_countable_range
        ((hη.isStoppingTime n).mono_filtration hFG) (hcount n))
      fun _ ↦ ⟨_, hbound.mono fun ω hω t _ ↦ (hω n t).2⟩
  exact (hZF.martingale_iff_setIntegral_eq fun t ↦ hm.integrable t).2
    fun s t hst B hB ↦ hm.setIntegral_eq hst (hFG s _ hB)

/-- On a finite measure space, a process strongly adapted to `ℱ` whose paths are `P`-almost surely
continuous, with the same value at a time as at any time it covers, is a native local martingale for
`(ℱ, P)` if it is a native local martingale for a larger filtration `𝒢` on
`(NullMeasurableSpace Ω P, P.completion)`. On a densely ordered index, the condition `hcov` on
covering pairs is void.
The resulting localizing times are stopping times of the original raw filtration `ℱ`. -/
theorem StronglyAdapted.locally_martingale_of_le_completion (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → X t ω = X s ω)
    {𝒢 : Filtration ι (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))}
    (hFG : ∀ t, ℱ t ≤ 𝒢 t)
    (hlocal : @Locally ι (NullMeasurableSpace Ω P) E _ _ _ _ _ _
      (fun Y ↦ Martingale Y 𝒢 P.completion) 𝒢 X P.completion) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P := by
  apply ProbabilityTheory.Locally.martingale_completion_iff.mp
  exact StronglyAdapted.locally_martingale_of_le (P := P.completion) (𝒢 := 𝒢)
    ((stronglyAdapted_monoAmbient_iff _).mpr hX)
    (hc.filter_mono P.ae_completion.le) (hcov.filter_mono P.ae_completion.le) hFG hlocal

end MeasureTheory
