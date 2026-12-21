/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComass.Basic
public import TauCeti.Analysis.Distribution.Mass.Measure

/-!
# Mass measure for a smooth comass field

If a pointwise comass is obtained from the reference norm by a smooth linear isomorphism
on the values of the tests, precomposition by its inverse turns ordinary unit tests into
unit tests for the comass. The transformed distribution has the same regional masses as
the original distribution in that comass. When the distribution has locally finite mass,
the ordinary mass measure of its transport agrees with the comass regional mass on open sets.

Adapted from Riccardo Brasca's `VariableComassMeasure.lean` in ColdingMinicozziTheory
at commit `ba6f65bfe13f`:
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/ba6f65bfe13f
-/

public section
noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace Distribution

open TestFunction

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

variable [MeasurableSpace E] [BorelSpace E]

/-- The mass measure of `T` for the varying comass `v ↦ ‖B x v‖` at `x`, that is
`fun x ↦ comassOfContinuousLinearMap (B x)`. It is defined as the ordinary mass measure
`massMeasure (comapLinearEquivField B hB' T)` of the transported distribution on `G`-valued
tests. When `T` has locally finite mass, it agrees on open sets with the comass local mass
`localMassWithComass`: see `Distribution.massMeasureOfLinearEquivField_preimage_coe`. -/
def massMeasureOfLinearEquivField (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : Measure Ω :=
  massMeasure (comapLinearEquivField B hB' T)

/-- The comass mass measure is the mass measure of the transported distribution. -/
theorem massMeasureOfLinearEquivField_def (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) :
    massMeasureOfLinearEquivField B hB' T = massMeasure (comapLinearEquivField B hB' T) := (rfl)

/-- Comass mass measures are finite on compact sets. -/
instance (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : IsFiniteMeasureOnCompacts (massMeasureOfLinearEquivField B hB' T) := by
  rw [massMeasureOfLinearEquivField_def]
  infer_instance

/-- Comass mass measures are outer regular. -/
instance (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : (massMeasureOfLinearEquivField B hB' T).OuterRegular := by
  rw [massMeasureOfLinearEquivField_def]
  infer_instance

/-- On open comparison regions the comass mass measure equals the local dual mass. -/
theorem massMeasureOfLinearEquivField_preimage_coe [CompleteSpace G] {T : Test →L[ℝ] ℝ}
    (hT : HasLocallyFiniteMass T)
    (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {U : Set E} (hU : IsOpen U) :
    massMeasureOfLinearEquivField B hB' T (Subtype.val ⁻¹' U) =
      localMassWithComass (fun x ↦ comassOfContinuousLinearMap (B x : F →L[ℝ] G)) T U := by
  rw [massMeasureOfLinearEquivField_def,
    massMeasure_preimage_coe (hT.comapLinearEquivField B hB') hU,
    localMass_comapLinearEquivField B hB']

end Distribution
