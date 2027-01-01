/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Group.Orbit.Section
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Invariant measures on a single orbit

Let `G` be a locally compact second countable Hausdorff group with the Borel σ-algebra.
Let `X` be a Hausdorff space with a σ-algebra that contains all open sets. Assume that
the action of `G` on `X` is continuous and separately measurable.

An s-finite invariant measure carried by one orbit is ergodic. Two σ-finite
invariant measures on the same orbit are proportional if the second measure
is nonzero. In particular, there is at most one invariant probability on an orbit.
The stabilizer need not be discrete.

## References

The proof of `ergodicSMul_of_measure_compl_orbit_eq_zero` adapts Yury Kudryashov's left regular
action instance in Mathlib's `Mathlib/Dynamics/Ergodic/Action/Regular.lean`. A measurable
orbit section gives representatives for the points of the orbit.

For the orbit measure argument see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.

For the application to orbit averages see N. A. Shah, *Unipotent flows on homogeneous spaces*
(1994), Theorem 2.29, pp. 29–30.
-/

public section

open Set MeasureTheory MulAction
open scoped NNReal ENNReal

namespace MulAction

open Filter

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X] [ContinuousSMul G X]
  [MeasurableSMul G X] {μ ν : Measure X} {y : X} [SMulInvariantMeasure G X μ]

/-- An s-finite invariant measure carried by one orbit is ergodic. -/
theorem ergodicSMul_of_measure_compl_orbit_eq_zero [SFinite μ] (hμ : μ (orbit G y)ᶜ = 0) :
    ErgodicSMul G X μ := by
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
sigma-finite and the second measure is nonzero. -/
theorem smulInvariantMeasure_eq_smul_of_measure_compl_orbit_eq_zero
    [SigmaFinite μ]
    [SigmaFinite ν] [NeZero ν] [SMulInvariantMeasure G X ν]
    (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    ∃ c : ℝ≥0, μ = c • ν := by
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
theorem smulInvariantMeasure_eq_of_measure_compl_orbit_eq_zero
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    μ = ν := by
  obtain ⟨c, hc⟩ := smulInvariantMeasure_eq_smul_of_measure_compl_orbit_eq_zero hμ hν
  have h : (1 : ℝ≥0∞) = c := by
    simpa [smul_apply] using congrArg (fun m : Measure X ↦ m univ) hc
  have hc1 : c = 1 := ENNReal.coe_injective (by simpa using h.symm)
  simpa [hc1] using hc

end MulAction
