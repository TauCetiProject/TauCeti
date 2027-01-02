/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FiniteMeasuredSets
public import TauCeti.MeasureTheory.Measure.MeasureAlgebra.Hom
public import TauCeti.MeasureTheory.Measure.UnitIntervalMap.Separable
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Separable atomless probability measure algebras are the measure algebra of the unit interval

The measure algebra of a measure `μ` consists of its measurable sets modulo null sets, with the
measure and the distance `μ (s ∆ t)`. This file proves the classical classification of these
algebras for probability measures: the measure algebra of a probability measure `μ` on an arbitrary
measurable space is isomorphic to that of Lebesgue measure on the unit interval `[0, 1]` if and
only if `μ` is separable (`MeasureTheory.IsSeparable`: countably many measurable sets approximate
every measurable set of finite measure in measure) and has no atoms (`MeasureTheory.NoAtoms`:
every measurable set of positive measure has a measurable subset of strictly smaller positive
measure).

Isomorphisms of measure algebras are described on representatives, by a map of sets
`η : Set I → Set S` representing a measure-preserving homomorphism (`TauCeti.IsMeasureAlgebraHom`)
that is onto up to null sets. Its inverse is
`TauCeti.IsMeasureAlgebraHom.exists_inverse`, and such a homomorphism transports `L¹` functions,
their integrals and their essential bounds (`TauCeti.IsMeasureAlgebraHom.transportL1Equiv`),
although it need not come from a map of points.

For the classification, the isomorphism does come from a point map: there is a measure-preserving
map `f : S → I` such that every measurable set of `S` agrees `μ`-almost everywhere with the
preimage of a measurable subset of `I`
(`MeasureTheory.Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage`). A separable
probability measure is generated modulo null sets by countably many sets, whose indicators form
a measurable map `q` into the Cantor space `ℕ → Bool` along which every measurable set is almost
everywhere the preimage of a measurable set
(`TauCeti.exists_measurable_forall_ae_eq_preimage`). The image of `μ` under `q` has no atoms
(`AEMeasurable.noAtoms_map_of_forall_ae_eq_preimage`), so it is an atomless probability
measure on a standard Borel space, isomorphic modulo null sets to the unit interval
(`MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval`).

Conversely, a measure algebra isomorphic to that of the unit interval inherits a countable dense
family, the absence of atoms and total mass one, since the isomorphism preserves the distance
`μ (s ∆ t)` (`TauCeti.IsMeasureAlgebraHom.measure_symmDiff`), almost inclusion and measure.

## Main results

* `MeasureTheory.Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage`: a separable
  atomless probability measure is pushed forward to Lebesgue measure on the unit interval by a
  map whose measurable preimages exhaust the measurable sets modulo null sets.
* `TauCeti.exists_isMeasureAlgebraHom_unitInterval_surjective_modNull_iff`: the measure algebra
  of `μ` is isomorphic to that of the unit interval if and only if `μ` is a separable probability
  measure without atoms.
* `TauCeti.exists_unitInterval_measureAlgebra_orderIso`: a separable atomless probability measure
  has an isometric order isomorphism from the interval's metric measure-algebra quotient,
  induced by measurable preimages.

## Attribution

This classification and its supporting lemmas adapt the formalization by elorist in
[Tau Ceti PR #55876](https://github.com/TauCetiProject/TauCeti/pull/55876).

## References

* C. Carathéodory, *Die Homomorphieen von Somen und die Multiplikation von Inhaltsfunktionen*,
  Annali della Scuola Normale Superiore di Pisa (2) 8 (1939), 105–130.
* P. R. Halmos, *Measure Theory*, Van Nostrand, 1950, §41 (isomorphisms of measure rings).
* D. H. Fremlin, *Measure Theory*, Volume 3, Torres Fremlin, 2002, §331 (Maharam's theorem).
-/

public section

open MeasureTheory Set Filter unitInterval
open scoped ENNReal

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- **Classification of separable atomless probability measure algebras** (Carathéodory). The
measure algebra of a measure `μ` is isomorphic to that of Lebesgue measure on the unit interval,
through a measure-preserving homomorphism `η` that is onto up to null sets, if and only if `μ` is a
separable probability measure without atoms. The inverse homomorphism is given by
`TauCeti.IsMeasureAlgebraHom.exists_inverse`. -/
theorem exists_isMeasureAlgebraHom_unitInterval_surjective_modNull_iff :
    (∃ η : Set I → Set S, IsMeasureAlgebraHom η volume μ ∧
      ∀ s, MeasurableSet s → ∃ t, MeasurableSet t ∧ η t =ᵐ[μ] s) ↔
      IsProbabilityMeasure μ ∧ IsSeparable μ ∧ NoAtoms μ := by
  refine ⟨fun ⟨η, hη, hsurj⟩ ↦ ?_, fun ⟨_, _, _⟩ ↦
    (Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage μ).elim
      fun f ⟨hf, hfs⟩ ↦ ⟨(f ⁻¹' ·), hf.isMeasureAlgebraHom_preimage, hfs⟩⟩
  have hprob : IsProbabilityMeasure μ := ⟨by rw [hη.measure_univ_eq hsurj, measure_univ]⟩
  have hsurj' : ∀ s, MeasurableSet s → μ s ≠ ∞ →
      ∃ t, MeasurableSet t ∧ volume t ≠ ∞ ∧ η t =ᵐ[μ] s := by
    intro s hs _
    obtain ⟨t, ht, hts⟩ := hsurj s hs
    exact ⟨t, ht, measure_ne_top _ _, hts⟩
  have : NoAtoms (volume : Measure I) := Measure.noAtoms_of_nullSingletonClass
  exact ⟨hprob, hη.isSeparable hsurj', hη.noAtoms hsurj'⟩

/-- The measure algebra of a separable atomless probability measure is isometrically
order-isomorphic to that of Lebesgue measure on the unit interval. The isomorphism is induced
by preimages of a measure-preserving map, so it preserves countable unions and intersections
on classes (as suprema and infima). -/
theorem exists_unitInterval_measureAlgebra_orderIso (μ : Measure S)
    [IsProbabilityMeasure μ] [IsSeparable μ] [NoAtoms μ] :
    ∃ (f : S → I) (hf : MeasurePreserving f μ volume)
      (e : SeparationQuotient (FiniteMeasuredSets (volume : Measure I)) ≃o
        SeparationQuotient (FiniteMeasuredSets μ)),
      Isometry e ∧ ∀ t : FiniteMeasuredSets (volume : Measure I),
        e (SeparationQuotient.mk t) = SeparationQuotient.mk (t.preimage hf) := by
  obtain ⟨f, hf, hfs⟩ := Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage μ
  have hsurj (s : Set S) (hs : MeasurableSet s) (_ : μ s ≠ ∞) := hfs s hs
  let e := FiniteMeasuredSets.preimageIsometryEquiv hf hsurj
  exact ⟨f, hf, ⟨e.toEquiv, FiniteMeasuredSets.preimageIsometryEquiv_le_iff hf hsurj _ _⟩,
    e.isometry, FiniteMeasuredSets.preimageIsometryEquiv_mk hf hsurj⟩

end TauCeti
