/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Independence.Map

/-!
# Filtered pre-Brownian motion under a change of the probability space

Let `f : Ω → Ω'` be a measure-preserving map which is measurable at every time for filtrations `ℱ`
on `Ω` and `𝒢` on `Ω'`. If `W` is adapted to `𝒢` and `W t (f ω)` is a pre-Brownian motion relative
to `ℱ`, then `W` is a pre-Brownian motion relative to `𝒢`. This turns a pre-Brownian motion built
from a process into a pre-Brownian motion on the space of the paths of this process.

## Main result

* `TauCeti.Probability.IsFilteredPreBrownianReal.of_comp_measurePreserving`: a process is a filtered
  pre-Brownian motion if its pullback is one.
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
  have hm : Measurable (W t - W s) := hWa.measurable.sub hWa.measurable
  rw [← hf.map_eq, indep_map_iff_comap hf.measurable.aemeasurable hm.comap_le (𝒢.le s),
    MeasurableSpace.comap_comp]
  exact indep_of_indep_of_le_right (hW.indep_sub hst) (hℱ s).comap_le

end IsFilteredPreBrownianReal

end TauCeti.Probability
