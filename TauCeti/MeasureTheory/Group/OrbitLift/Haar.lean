/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Finite
public import Mathlib.MeasureTheory.Measure.Haar.Unique

public import Mathlib.Dynamics.Ergodic.Action.Basic
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Haar measure from an orbit lift

For a discrete stabilizer, a nonzero invariant measure finite on compact sets lifts to
a Haar measure. A common section then gives proportionality on the orbit. For any stabilizer,
two invariant probabilities carried by the same orbit coincide by ergodicity.

## References

For the orbit measure argument see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Set MeasureTheory MulAction
open scoped NNReal ENNReal

namespace MulAction

section Lift

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ ν : Measure X} {y : X}
  [SMulInvariantMeasure G X μ] [DiscreteTopology (stabilizer G y)]

/-- A nonzero invariant measure finite on compact sets lifts to a Haar measure. -/
theorem OrbitLift.isHaarMeasure [MeasurableSpace G] [BorelSpace G] [MeasurableSMul G X]
    [IsFiniteMeasureOnCompacts μ] [NeZero μ] (a : OrbitLift G y μ) : a.measure.IsHaarMeasure := by
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := a.isLocallyFiniteMeasure_measure
  have := a.neZero_measure
  have : a.measure.IsMulLeftInvariant :=
    ⟨fun g ↦ a.map_mul_left_eq_self (measurePreserving_smul g μ)⟩
  exact {}

/-- On an orbit with discrete stabilizer, any invariant measure is a multiple of a nonzero
invariant measure on that orbit if both measures are finite on compact sets. -/
theorem invariant_measure_eq_smul_of_orbit [@MeasurableSMul G X _ (borel G) _]
    [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] [SMulInvariantMeasure G X ν]
    (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    ∃ c : ℝ≥0, μ = c • ν := by
  by_cases h : μ = 0
  · exact ⟨0, by rw [h, zero_smul]⟩
  have : NeZero μ := ⟨h⟩
  borelize G
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y
    (continuous_id.smul continuous_const)
  let a : OrbitLift G y μ := OrbitLift.ofSection hσ hs hμ
  let b : OrbitLift G y ν := OrbitLift.ofSection hσ hs hν
  have ht : a.transversal = b.transversal := by
    ext g
    rw [a.mem_transversal, b.mem_transversal]
    unfold a b
    rw [OrbitLift.ofSection_repr_of_mem hσ hs hμ (mem_orbit y g),
      OrbitLift.ofSection_repr_of_mem hσ hs hν (mem_orbit y g)]
  have := a.isHaarMeasure
  have := b.isHaarMeasure
  have he := Measure.isMulLeftInvariant_eq_smul a.measure b.measure
  refine ⟨a.measure.haarScalarFactor b.measure, ?_⟩
  ext U hu
  have ha := a.measure_preimage_transversal 1 hu
  have hb := b.measure_preimage_transversal 1 hu
  rw [he, ht, smul_apply, hb] at ha
  simpa using ha.symm

end Lift

open Filter

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MulAction G X] [ContinuousSMul G X] [@MeasurableSMul G X _ (borel G) _] {μ ν : Measure X} {y : X}
  [SMulInvariantMeasure G X μ]

/-- An invariant measure carried by one orbit is ergodic. -/
theorem ergodicSMul_of_measure_compl_orbit_eq_zero [SFinite μ] (hμ : μ (orbit G y)ᶜ = 0) :
    ErgodicSMul G X μ := by
  borelize G
  let m : Measure G := Measure.haar
  refine ⟨fun {s} hs hi ↦ ?_⟩
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, he⟩ := TauCeti.exists_measurable_orbit_section G y
    (continuous_id.smul continuous_const)
  have ho : ∀ᵐ x ∂μ, x ∈ orbit G y := ae_iff.mpr hμ
  have haux : ∀ᵐ x ∂μ, ∀ᵐ g ∂m, ((g * σ x) • y ∈ s ↔ x ∈ s) := by
    rw [Measure.ae_ae_comm]
    · refine ae_of_all _ fun g ↦ ?_
      filter_upwards [ho, (hi g).mem_iff] with x hx hx'
      rw [mul_smul, he x hx]
      exact hx'
    · exact ((hs.preimage ((measurable_snd.mul (hσ.comp measurable_fst)).smul_const y)).mem.iff
        (hs.preimage measurable_fst).mem).setOf
  have ha : ∀ᵐ x ∂μ, ∀ᵐ g ∂m, (g • x ∈ s ↔ x ∈ s) := by
    filter_upwards [ho, haux] with x hx hx'
    simpa only [mul_smul, he x hx] using hx'
  suffices (∃ᵐ x ∂μ, x ∈ s) → ∀ᵐ x ∂μ, x ∈ s by
    simp only [eventuallyEmptyOrUniv_iff, ← not_frequently]
    exact or_not_of_imp this
  intro h
  obtain ⟨x, hx, hx', hx''⟩ := (h.and_eventually (ho.and ha)).exists
  filter_upwards [ho, ha] with z hz hz'
  have hz'' : z ∈ orbit G x := by rwa [orbit_eq_iff.mpr hx']
  obtain ⟨g, rfl⟩ := hz''
  obtain ⟨b, hb, hb'⟩ := (hz'.and ((quasiMeasurePreserving_mul_right m g).ae hx'')).exists
  exact hb.mp (by rw [← mul_smul]; exact hb'.mpr hx)

/-- An orbit carries at most one invariant probability. -/
theorem invariant_probability_unique_of_orbit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    μ = ν := by
  borelize G
  let ρ : Measure X := (2 : ℝ≥0∞)⁻¹ • (μ + ν)
  have : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    simp [ρ, ENNReal.inv_two_add_inv_two]
  have : ErgodicSMul G X ρ := ergodicSMul_of_measure_compl_orbit_eq_zero (y := y)
    (by simp [ρ, hμ, hν])
  have hm : μ ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right ν).smul_right (by simp)
  have hn : ν ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right' μ).smul_right (by simp)
  exact (ErgodicSMul.eq_of_absolutelyContinuous G hm).trans
    (ErgodicSMul.eq_of_absolutelyContinuous G hn).symm

end MulAction
