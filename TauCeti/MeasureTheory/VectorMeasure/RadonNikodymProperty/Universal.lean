/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.CountablyGenerated
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.SubSigmaAlgebra
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Universality of the unit interval for the Radon–Nikodým property

The Radon–Nikodým property `TauCeti.HasRNP X` of a real normed space `X` is defined as the
Radon–Nikodým property with respect to Lebesgue measure on the unit interval `[0, 1]`. This file
shows that this single measure decides the property for every σ-finite measure space: a space with
the Radon–Nikodým property has the Radon–Nikodým property with respect to every σ-finite measure
on every measurable space (`TauCeti.HasRNP.hasRNPWith`). Hence the intrinsic property is
equivalent to the relative property for all finite measure spaces
(`TauCeti.hasRNP_iff_finite_measures`) and for all σ-finite measure spaces
(`TauCeti.hasRNP_iff_sigmaFinite_measures`). Both characterizations quantify over measure spaces in
an arbitrary universe, independent of the universe of `X`. No completeness of `X` is assumed: the
Radon–Nikodým property forces it (`TauCeti.HasRNP.completeSpace`).

The characterization does not extend to arbitrary positive measures. For the measure `∞ • δₐ`
every vector measure of finite variation concentrated at `a` is absolutely continuous, while every
integrable density vanishes at `a`, so not even `ℝ` has the property with respect to it.

## The argument

A σ-finite measure `μ` is equivalent to the finite measure `μ.toFinite`, and equivalent σ-finite
measures give the same property (`TauCeti.hasRNPWith_congr_ac`). For a finite measure it suffices
to have the property with respect to the trims of the measure to all countably generated
sub-σ-algebras (`TauCeti.hasRNPWith_of_forall_countablyGenerated_trim`). Such a trim is a finite
measure on a countably generated measurable space, where the property follows from the intrinsic
one by removing the atoms and transporting the property to the atomless part through a standard
Borel image, on which the normalized measure is isomorphic to the unit interval modulo null sets
(`TauCeti.HasRNP.hasRNPWith_of_countablyGenerated`). Conversely, Lebesgue measure on the unit
interval, lifted to any universe along `ULift.up`, is a finite measure.

## Main results

* `TauCeti.HasRNP.hasRNPWith`: the Radon–Nikodým property gives the Radon–Nikodým property with
  respect to every σ-finite measure.
* `TauCeti.hasRNP_iff_finite_measures`: the Radon–Nikodým property is the Radon–Nikodým property
  with respect to all finite measures.
* `TauCeti.hasRNP_iff_sigmaFinite_measures`: the Radon–Nikodým property is the Radon–Nikodým
  property with respect to all σ-finite measures.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.26 and Definition 1.3.27.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter III.
-/

public section

open MeasureTheory Set

universe u

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Universality of the unit interval.** A real normed space with the Radon–Nikodým property
has the Radon–Nikodým property with respect to every σ-finite measure. -/
theorem HasRNP.hasRNPWith (h : HasRNP X) {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [SigmaFinite μ] : HasRNPWith X μ :=
  (hasRNPWith_congr_ac (absolutelyContinuous_toFinite μ) (toFinite_absolutelyContinuous μ)).2 <|
    hasRNPWith_of_forall_countablyGenerated_trim fun _ _ _ => h.hasRNPWith_of_countablyGenerated

/-- The Radon–Nikodým property with respect to Lebesgue measure on the unit interval, lifted to an
arbitrary universe, is the Radon–Nikodým property. -/
private theorem hasRNP_of_hasRNPWith_ulift
    (h : HasRNPWith X ((volume : Measure unitInterval).map ULift.up.{u})) : HasRNP X := by
  -- `ULift.up` is the forward map of the measurable equivalence `MeasurableEquiv.ulift.symm`,
  -- so the σ-algebra of the lift pulls back along it to that of the unit interval.
  have hup : ⇑(MeasurableEquiv.ulift : ULift.{u} unitInterval ≃ᵐ unitInterval).symm =
      ULift.up := rfl
  have hc : MeasurableSpace.comap ULift.up.{u} ULift.instMeasurableSpace =
      (inferInstance : MeasurableSpace unitInterval) := by
    rw [← hup]
    exact MeasurableEquiv.ulift.symm.measurableEmbedding.comap_eq
  exact hasRNP_iff_volume_unitInterval.2 <|
    h.of_measurePreserving_of_comap_eq (measurable_up.measurePreserving _) hc

/-- **Universality of the unit interval for finite measures.** A real normed space has the
Radon–Nikodým property exactly when it has the Radon–Nikodým property with respect to every finite
measure, on measurable spaces in any fixed universe. -/
theorem hasRNP_iff_finite_measures :
    HasRNP X ↔ ∀ (A : Type u) (_ : MeasurableSpace A) (ν : Measure A),
      IsFiniteMeasure ν → HasRNPWith X ν :=
  ⟨fun h _ _ ν _ => h.hasRNPWith ν, fun h => hasRNP_of_hasRNPWith_ulift (h _ _ _ inferInstance)⟩

/-- **Universality of the unit interval for σ-finite measures.** A real normed space has the
Radon–Nikodým property exactly when it has the Radon–Nikodým property with respect to every
σ-finite measure, on measurable spaces in any fixed universe. -/
theorem hasRNP_iff_sigmaFinite_measures :
    HasRNP X ↔ ∀ (A : Type u) (_ : MeasurableSpace A) (ν : Measure A),
      SigmaFinite ν → HasRNPWith X ν :=
  ⟨fun h _ _ ν _ => h.hasRNPWith ν, fun h => hasRNP_of_hasRNPWith_ulift (h _ _ _ inferInstance)⟩

end TauCeti
