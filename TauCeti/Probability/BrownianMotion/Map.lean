/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Filtered pre-Brownian motion under a change of the probability space

Let `f : Ω → Ω'` be a measure-preserving map which is measurable at every time for filtrations `ℱ`
on `Ω` and `𝒢` on `Ω'`. If `W` is adapted to `𝒢` and `W t (f ω)` is a pre-Brownian motion relative
to `ℱ`, then `W` is a pre-Brownian motion relative to `𝒢`. This turns a Brownian motion built from a
process into a Brownian motion on the space of the paths of this process.

Being a pre-Brownian motion relative to `ℱ` is also a property of the finite horizons: it is enough
that, for every `t`, the measure agrees on `ℱ t` with a measure under which a process equal to `W`
up to time `t` is a pre-Brownian motion.

## Main results

* `TauCeti.Probability.IsFilteredPreBrownianReal.of_comp_measurePreserving`: a process is a filtered
  pre-Brownian motion if its pullback is one.
* `TauCeti.Probability.isFilteredPreBrownianReal_of_forall_exists`: the criterion on finite
  horizons.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

namespace IsFilteredPreBrownianReal

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
  {Q : Measure Ω'} {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 m'} {W : ℝ≥0 → Ω' → ℝ} {f : Ω → Ω'}

/-- Let `f` be a measure-preserving map which is measurable at every time for the filtrations `ℱ`
and `𝒢`. An adapted process whose pullback along `f` is a pre-Brownian motion relative to `ℱ` is a
pre-Brownian motion relative to `𝒢`. -/
theorem of_comp_measurePreserving (hW : IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t (f ω)) P)
    (hf : MeasurePreserving f P Q) (hℱ : ∀ t, Measurable[ℱ t, 𝒢 t] f) (hWa : Adapted 𝒢 W) :
    IsFilteredPreBrownianReal 𝒢 W Q := by
  refine hWa.isFilteredPreBrownianReal (fun t ↦ ⟨hWa.measurable.aemeasurable, ?_⟩)
    fun s t hst ↦ ?_
  · rw [← hf.map_eq, Measure.map_map hWa.measurable hf.measurable]
    exact (hW.hasLaw_eval t).map_eq
  have hm := hWa.measurable (i := t) |>.sub (hWa.measurable (i := s))
  rw [Indep_iff]
  rintro _ B ⟨A, hA, rfl⟩ hB
  rw [← hf.measure_preimage ((hm hA).inter (𝒢.le s B hB)).nullMeasurableSet,
    ← hf.measure_preimage (hm hA).nullMeasurableSet,
    ← hf.measure_preimage (𝒢.le s B hB).nullMeasurableSet]
  exact (Indep_iff _ _ _).1 (hW.indep_sub hst) _ _ ⟨A, hA, rfl⟩ (hℱ s hB)

end IsFilteredPreBrownianReal

/-- **Filtered pre-Brownian motion is a property of the finite horizons.** Suppose that for every
`t` the measure `P` agrees on `ℱ t` with a measure `Q` under which some process equal to `W` up to
time `t` is a pre-Brownian motion relative to `ℱ`. Then `W` is a pre-Brownian motion relative to `ℱ`
under `P`. -/
theorem isFilteredPreBrownianReal_of_forall_exists {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → ℝ}
    (h : ∀ t, ∃ (Q : Measure Ω) (V : ℝ≥0 → Ω → ℝ), IsFilteredPreBrownianReal ℱ V Q ∧
      (∀ s ≤ t, V s = W s) ∧ ∀ A, MeasurableSet[ℱ t] A → P A = Q A) :
    IsFilteredPreBrownianReal ℱ W P := by
  have hW : Adapted ℱ W := fun t ↦ by
    obtain ⟨Q, V, hV, hVW, -⟩ := h t
    exact hVW t le_rfl ▸ hV.adapted t
  refine hW.isFilteredPreBrownianReal (fun t ↦ ⟨hW.measurable.aemeasurable, ?_⟩) fun s t hst ↦ ?_
  · obtain ⟨Q, V, hV, hVW, hPQ⟩ := h t
    rw [← (hV.hasLaw_eval t).map_eq, hVW t le_rfl]
    ext S hS
    rw [Measure.map_apply hW.measurable hS, Measure.map_apply hW.measurable hS, hPQ _ (hW t hS)]
  · obtain ⟨Q, V, hV, hVW, hPQ⟩ := h t
    have hind := hV.indep_sub hst
    rw [hVW t le_rfl, hVW s hst] at hind
    have hle : MeasurableSpace.comap (W t - W s) inferInstance ≤ ℱ t :=
      ((hW t).sub ((hW s).mono (ℱ.mono hst) le_rfl)).comap_le
    rw [Indep_iff] at hind ⊢
    intro A B hA hB
    rw [hPQ _ ((hle A hA).inter (ℱ.mono hst B hB)), hPQ _ (hle A hA), hPQ _ (ℱ.mono hst B hB)]
    exact hind A B hA hB

end TauCeti.Probability
