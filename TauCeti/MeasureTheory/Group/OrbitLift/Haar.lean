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
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Haar measure from an orbit lift

For a discrete stabilizer, a nonzero invariant measure finite on compact sets lifts to
a Haar measure. For any stabilizer, two nonzero invariant measures carried by the
same orbit are proportional if both are finite on compact sets. Thus two invariant
probabilities carried by that orbit coincide.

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

/-- Two invariant measures carried by the same orbit are proportional if both are
finite on compact sets and the second measure is nonzero. -/
theorem invariant_measure_eq_smul_of_orbit [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] [SMulInvariantMeasure G X ν]
    (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    ∃ c : ℝ≥0, μ = c • ν := by
  borelize G
  have hs : IsSigmaCompact (orbit G y) :=
    isSigmaCompact_range (continuous_id.smul (continuous_const (y := y)))
  have hσ (m : Measure X) [IsFiniteMeasureOnCompacts m] (hm : m (orbit G y)ᶜ = 0) :
      SigmaFinite m := by
    have hr : m.restrict (orbit G y) = m := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hm)
    exact hr ▸ (hs.sigmaFinite_restrict (μ := m))
  have := hσ μ hμ
  have := hσ ν hν
  have : ErgodicSMul G X (μ + ν) :=
    ergodicSMul_of_measure_compl_orbit_eq_zero (y := y) (by simp [hμ, hν])
  obtain ⟨a, ha⟩ := ErgodicSMul.eq_smul_of_absolutelyContinuous_of_sigmaFinite G
    (show μ ≪ μ + ν from Measure.AbsolutelyContinuous.rfl.add_right ν)
  obtain ⟨b, hb⟩ := ErgodicSMul.eq_smul_of_absolutelyContinuous_of_sigmaFinite G
    (show ν ≪ μ + ν from Measure.AbsolutelyContinuous.rfl.add_right' μ)
  have hb0 : b ≠ 0 := fun h ↦ NeZero.ne ν (by simpa [h] using hb)
  refine ⟨a / b, ?_⟩
  calc
    μ = a • (μ + ν) := ha
    _ = (a / b) • (b • (μ + ν)) := by rw [smul_smul, div_mul_cancel₀ _ hb0]
    _ = (a / b) • ν := congrArg ((a / b) • ·) hb.symm

/-- An orbit carries at most one invariant probability. -/
theorem invariant_probability_unique_of_orbit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    μ = ν := by
  obtain ⟨c, hc⟩ := invariant_measure_eq_smul_of_orbit hμ hν
  have h : (1 : ℝ≥0∞) = c := by
    simpa [smul_apply] using congrArg (fun m : Measure X ↦ m univ) hc
  have hc1 : c = 1 := ENNReal.coe_injective (by simpa using h.symm)
  simpa [hc1] using hc

end MulAction
