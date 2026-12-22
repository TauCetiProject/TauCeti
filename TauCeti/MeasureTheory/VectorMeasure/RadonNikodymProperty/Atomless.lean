/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.MeasureTheory.Measure.UnitIntervalMap.Separable

/-!
# The Radon–Nikodým property for atomless measures

The Radon–Nikodým property `TauCeti.HasRNP X` is defined using Lebesgue measure on the unit
interval `[0, 1]`. This file shows that it gives the Radon–Nikodým property with respect to every
σ-finite measure without atoms on a countably generated measurable space
(`TauCeti.HasRNP.hasRNPWith_of_noAtoms`). Standard Borel spaces are countably generated, and a
σ-finite measure with null singletons on such a space has no atoms.

A σ-finite measure is equivalent to a finite one, `MeasureTheory.Measure.toFinite`, and equivalent
σ-finite measures have the same Radon–Nikodým property. If the measure is nonzero, its
normalization is an atomless separable probability measure. It is sent to Lebesgue measure on
the unit interval by a measure-preserving map whose measurable preimages exhaust the measurable
sets modulo null sets
(`MeasureTheory.Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage`).
The property is then transported along that map with
`TauCeti.HasRNPWith.of_measurePreserving_of_ae_eq_preimage`.

This is the main step in comparing the intrinsic Radon–Nikodým property with the Radon–Nikodým
property with respect to arbitrary finite measures: a finite measure on a countably generated space
splits into countably many atoms of finite mass and a remainder without atoms.

## Main results

* `TauCeti.HasRNP.hasRNPWith_of_noAtoms`: the Radon–Nikodým property with respect to a σ-finite
  measure without atoms on a countably generated measurable space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.26 and its proof.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter III.
-/

public section

open MeasureTheory Set unitInterval

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The Radon–Nikodým property for atomless measures.** A real normed space with the
Radon–Nikodým property has the Radon–Nikodým property with respect to every σ-finite measure
without atoms on a countably generated measurable space. -/
theorem HasRNP.hasRNPWith_of_noAtoms {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] {μ : Measure S} [SigmaFinite μ] [NoAtoms μ]
    (h : HasRNP X) : HasRNPWith X μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · exact hasRNPWith_zero
  have : NoAtoms μ.toFinite := (toFinite_absolutelyContinuous μ).noAtoms
  obtain ⟨f, hf, hfs⟩ :=
    Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage μ.toFinite
  have hfin : HasRNPWith X μ.toFinite :=
    (hasRNP_iff_volume_unitInterval.1 h).of_measurePreserving_of_ae_eq_preimage hf fun s hs ↦ by
      obtain ⟨t, ht, hts⟩ := hfs s hs
      exact ⟨t, ht, hts.symm⟩
  exact (hasRNPWith_congr_ac (absolutelyContinuous_toFinite μ)
    (toFinite_absolutelyContinuous μ)).2 hfin

end TauCeti
