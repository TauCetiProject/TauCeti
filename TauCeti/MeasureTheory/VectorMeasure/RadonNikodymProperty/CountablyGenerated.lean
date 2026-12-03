/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Atomless
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Atom

/-!
# The Radon–Nikodým property for measures on countably generated spaces

The Radon–Nikodým property `TauCeti.HasRNP X` is defined using Lebesgue measure on the unit
interval `[0, 1]`. This file shows that it gives the Radon–Nikodým property with respect to every
σ-finite measure on a countably generated measurable space
(`TauCeti.HasRNP.hasRNPWith_of_countablyGenerated`). Together with the passage from countably
generated sub-σ-algebras, `TauCeti.hasRNPWith_of_forall_countablyGenerated_trim`, this gives the
property with respect to every σ-finite measure (`TauCeti.HasRNP.hasRNPWith`).

A σ-finite measure splits into countably many atoms, each of finite mass, and a remainder without
atoms (`MeasureTheory.Measure.exists_countable_isAtom_noAtoms_restrict_compl`). Every Banach space
has the Radon–Nikodým property on the atoms, so they may be removed
(`TauCeti.hasRNPWith_iff_restrict_compl_sUnion_of_isAtom`), and the atomless remainder is handled by
`TauCeti.HasRNP.hasRNPWith_of_noAtoms`.

On the atoms the densities are constant functions whose Bochner integrals must recover the vector
measure, which needs completeness of `X`; the Radon–Nikodým property itself forces completeness
(`TauCeti.HasRNP.completeSpace`).

## Main results

* `TauCeti.HasRNP.hasRNPWith_of_countablyGenerated`: the Radon–Nikodým property with respect to a
  σ-finite measure on a countably generated measurable space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.26 and its proof.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter III.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The Radon–Nikodým property for measures on countably generated spaces.** A real normed
space with the Radon–Nikodým property has the Radon–Nikodým property with respect to every
σ-finite measure on a countably generated measurable space. -/
theorem HasRNP.hasRNPWith_of_countablyGenerated {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] {μ : Measure S} [SigmaFinite μ] (h : HasRNP X) :
    HasRNPWith X μ := by
  have := h.completeSpace
  -- Remove countably many atoms, of finite mass since `μ` is σ-finite; no atoms remain.
  obtain ⟨𝒜, h𝒜, -, hatom, _⟩ := Measure.exists_countable_isAtom_noAtoms_restrict_compl μ
  rw [hasRNPWith_iff_restrict_compl_sUnion_of_isAtom h𝒜 hatom fun A hA =>
    (hatom A hA).measure_ne_top]
  exact h.hasRNPWith_of_noAtoms

end TauCeti
