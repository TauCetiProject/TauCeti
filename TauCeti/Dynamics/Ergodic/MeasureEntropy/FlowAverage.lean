/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Prod
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Factor
import TauCeti.Dynamics.Flow.TimeSkew
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Entropy of the unit-interval average for continuous flows

Averaging a probability over the unit interval preserves the entropy of every fixed
time map that preserves the input probability.
-/

public section

open MeasureTheory Function Set TauCeti

namespace Flow

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Unit-interval flow averaging preserves the entropy of every time map preserving the input. -/
theorem measureEntropy_flowAverage (ϕ : Flow ℝ X) (ν : ProbabilityMeasure X) {t : ℝ}
    (hν : ν ∈ invariantProbabilities (ϕ t)) :
    measureEntropy (ϕ.flowAverage ν : Measure X) (ϕ t) = measureEntropy (ν : Measure X) (ϕ t) := by
  let timeLaw := volume.restrict (Ioc (0 : ℝ) 1)
  let : IsProbabilityMeasure timeLaw := TauCeti.isProbabilityMeasure_volume_restrict_Ioc_zero_one
  let productLaw := timeLaw.prod (ν : Measure X)
  let e := flowTimeSkewEquiv ϕ
  let ρ := productLaw.map e
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2
    inferInstance
  have hT := mem_invariantProbabilities.1 hν
  have hU : MeasurePreserving (Prod.map id (ϕ t)) productLaw productLaw :=
    (MeasurePreserving.id timeLaw).prod hT
  have hmp : MeasurePreserving e productLaw ρ := e.measurable.measurePreserving productLaw
  have hsem := flowTimeSkewEquiv_semiconj ϕ t
  have hρ := (IsFactorMap.of_semiconj hmp hsem).measurePreserving_target hU hU.measurable
  have hproj : ρ.map Prod.snd = (ϕ.flowAverage ν : Measure X) := by
    dsimp only [ρ]
    rw [Measure.map_map measurable_snd e.measurable, coe_flowAverage]
    exact congrArg (productLaw.map) (ϕ.snd_comp_flowTimeSkewEquiv)
  rw [← hproj, ← measureEntropy_prodMap_id_left hρ,
    ← measureEntropy_eq_of_measurableEquiv e hmp hsem hU,
    measureEntropy_prodMap_id_left hU, Measure.map_snd_prod, measure_univ, one_smul]

end Flow
