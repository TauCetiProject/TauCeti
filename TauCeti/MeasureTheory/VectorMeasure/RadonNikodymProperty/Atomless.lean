/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The Radon–Nikodým property for atomless measures

The Radon–Nikodým property `TauCeti.HasRNP X` is defined using Lebesgue measure on the unit
interval `[0, 1]`. This file shows that it gives the Radon–Nikodým property with respect to every
σ-finite measure without atoms on a countably generated measurable space
(`TauCeti.HasRNP.hasRNPWith_of_noAtoms`). Standard Borel spaces are countably generated, and a
σ-finite measure with null singletons on such a space has no atoms.

A σ-finite measure is equivalent to a finite one, `MeasureTheory.Measure.toFinite`, and equivalent
σ-finite measures have the same Radon–Nikodým property. For a finite measure, every measurable set
agrees up to a null set with the preimage of a Borel set under a measure-preserving map into the
unit interval with a multiple of Lebesgue measure, so the property is transported along that map
with `TauCeti.HasRNPWith.of_measurePreserving_of_ae_eq_preimage`. A countably generated measurable
space is pulled back from the Cantor space `ℕ → Bool` along a single measurable map, and the image
of a measure without atoms has no atoms there (`MeasureTheory.Measure.noAtoms_map_of_comap_eq`),
so in particular its singletons are null. On the Cantor space, which is standard Borel, a
probability measure with null singletons is isomorphic modulo null sets to the unit interval
(`MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval`).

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

/-- A real normed space with the Radon–Nikodým property has the Radon–Nikodým property with respect
to every finite measure with null singletons on a standard Borel space. -/
private theorem HasRNP.hasRNPWith_of_nullSingletonClass {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] {ν : Measure T} [IsFiniteMeasure ν] [NullSingletonClass ν]
    (h : HasRNP X) : HasRNPWith X ν := by
  have hI := hasRNP_iff_volume_unitInterval.1 h
  rcases eq_zero_or_neZero ν with rfl | hν
  · -- The constant map into `I` pushes the zero measure forward to the restriction of Lebesgue
    -- measure to `∅`.
    have h₀ : HasRNPWith X (0 : Measure I) := by
      simpa using hI.restrict MeasurableSet.empty
    exact h₀.of_measurePreserving_of_ae_eq_preimage (F := fun _ => (0 : I))
      ⟨measurable_const, by simp⟩
      fun _ _ => ⟨∅, .empty, by rw [ae_zero]; exact Filter.eventually_bot⟩
  -- Normalize `ν` to a probability measure, which is isomorphic to the unit interval.
  have hc₀ : (ν univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top ν univ)
  obtain ⟨φ, ψ, hφ, hψ, hψφ, -⟩ := Measure.exists_mpModNull_equiv_unitInterval ((ν univ)⁻¹ • ν)
  have h₁ : HasRNPWith X ((ν univ)⁻¹ • ν) :=
    hI.of_measurePreserving_of_ae_eq_preimage hφ fun A hA =>
      ⟨ψ ⁻¹' A, hψ.measurable hA, Filter.eventuallyEqSet_iff.2 <| hψφ.mono fun x hx => by
        simp [hx]⟩
  exact (hasRNPWith_congr_ac (Measure.absolutelyContinuous_smul hc₀)
    Measure.smul_absolutelyContinuous).2 h₁

/-- **The Radon–Nikodým property for atomless measures.** A real normed space with the
Radon–Nikodým property has the Radon–Nikodým property with respect to every σ-finite measure
without atoms on a countably generated measurable space. -/
theorem HasRNP.hasRNPWith_of_noAtoms {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] {μ : Measure S} [SigmaFinite μ] [NoAtoms μ]
    (h : HasRNP X) : HasRNPWith X μ := by
  -- Pull the measurable structure of `S` back from the Cantor space along a single map `q`.
  obtain ⟨q, hq, hqS⟩ := Set.Countable.exists_measurable_comap_eq_generateFrom
    (MeasurableSpace.countable_countableGeneratingSet (α := S))
    fun _ => MeasurableSpace.measurableSet_countableGeneratingSet
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hqS
  -- The image of `μ` has no atoms, so null singletons, and so does the image of the finite
  -- measure `μ.toFinite ≪ μ`.
  have : NoAtoms (μ.map q) := Measure.noAtoms_map_of_comap_eq hqS
  have : NullSingletonClass (μ.map q) := ⟨fun y => by
    by_contra hy
    exact NoAtoms.not_isAtom _ (Measure.isAtom_singleton_iff.2 (pos_iff_ne_zero.2 hy))⟩
  have : NullSingletonClass (μ.toFinite.map q) :=
    ⟨fun y => ((toFinite_absolutelyContinuous μ).map hq) (measure_singleton y)⟩
  have hq₁ : HasRNPWith X (μ.toFinite.map q) := h.hasRNPWith_of_nullSingletonClass
  have hfin : HasRNPWith X μ.toFinite :=
    hq₁.of_measurePreserving_of_ae_eq_preimage ⟨hq, rfl⟩ fun A hA => by
        obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hqS.symm ▸ hA)
        exact ⟨B, hB, .rfl⟩
  exact (hasRNPWith_congr_ac (absolutelyContinuous_toFinite μ)
    (toFinite_absolutelyContinuous μ)).2 hfin

end TauCeti
