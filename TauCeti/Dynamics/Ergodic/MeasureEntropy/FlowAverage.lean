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
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Entropy of the unit-interval average for continuous flows

Averaging a probability over the unit interval preserves the entropy of any fixed
time map under which the input is invariant. This supplies the time-one entropy
identity needed in ClassicalErgodicTheory §7.3. The proof conjugates the product
of the identity time coordinate and the time map by the skew change of coordinates
`(s, x) ↦ (s, ϕ s x)`.
-/

public section

open MeasureTheory Function Set TauCeti

namespace Flow

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private def flowTimeSkewEquiv (ϕ : Flow ℝ X) : (ℝ × X) ≃ᵐ (ℝ × X) where
  toFun z := (z.1, ϕ z.1 z.2)
  invFun z := (z.1, ϕ (-z.1) z.2)
  left_inv z := Prod.ext rfl (by simp only [← ϕ.map_add, neg_add_cancel, ϕ.map_zero, id_eq])
  right_inv z := Prod.ext rfl (by simp only [← ϕ.map_add, add_neg_cancel, ϕ.map_zero, id_eq])
  measurable_toFun := measurable_fst.prodMk ϕ.cont'.measurable
  measurable_invFun := measurable_fst.prodMk
    (ϕ.continuous (continuous_neg.comp continuous_fst) continuous_snd).measurable

private theorem flowTimeSkewEquiv_semiconj (ϕ : Flow ℝ X) (t : ℝ) :
    Semiconj (flowTimeSkewEquiv ϕ)
      (Prod.map id (ϕ t)) (Prod.map id (ϕ t)) := by
  intro z
  refine Prod.ext rfl ?_
  -- The first coordinate is fixed, and the second compares the two orders of time addition.
  change ϕ z.1 (ϕ t z.2) = ϕ t (ϕ z.1 z.2)
  rw [← ϕ.map_add, ← ϕ.map_add, add_comm z.1 t]

/-- Averaging over the unit interval preserves the entropy of a time map that preserves the input
probability. The skew pushforward is conjugate to the original product with the identity time
coordinate, and the second projection preserves entropy for both laws. -/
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
    change (productLaw.map e).map Prod.snd = (ϕ.flowAverage ν : Measure X)
    rw [Measure.map_map measurable_snd e.measurable, coe_flowAverage]
    rfl
  rw [← hproj, ← measureEntropy_prodMap_id_left hρ,
    ← measureEntropy_eq_of_measurableEquiv e hmp hsem hU,
    measureEntropy_prodMap_id_left hU, Measure.map_snd_prod, measure_univ, one_smul]

end Flow
