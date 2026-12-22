/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.MeasureTheory.Measure.MeasureAlgebraHom
import TauCeti.MeasureTheory.Measure.AESubset
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Separable atomless probability measure algebras are the measure algebra of the unit interval

The measure algebra of a measure `μ` consists of its measurable sets modulo null sets, with the
measure and the distance `μ (s ∆ t)`. This file proves the classical classification of these
algebras for probability measures: the measure algebra of a probability measure `μ` on an arbitrary
measurable space is isomorphic to that of Lebesgue measure on the unit interval `[0, 1]` if and
only if `μ` is separable (`MeasureTheory.IsSeparable`: countably many measurable sets approximate
every measurable set in measure) and has no atoms (`MeasureTheory.NoAtoms`: every measurable set of
positive measure has a measurable subset of strictly smaller positive measure).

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
measure is generated modulo null sets by countably many sets, whose indicators form a measurable
map `q` into the Cantor space `ℕ → Bool` along which every measurable set is almost a preimage
(`TauCeti.exists_measurable_forall_ae_eq_preimage`). The image of `μ` under `q` has no atoms
(`MeasureTheory.Measure.noAtoms_map_of_forall_ae_eq_preimage`), so it is an atomless probability
measure on a standard Borel space, isomorphic modulo null sets to the unit interval
(`MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval`).

Conversely, a measure algebra isomorphic to that of the unit interval inherits a countable dense
family, the absence of atoms and total mass one, since the isomorphism preserves the distance
`μ (s ∆ t)` (`TauCeti.IsMeasureAlgebraHom.measure_symmDiff`), almost inclusion and measure.

## Main results

* `MeasureTheory.Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage`: a separable
  atomless probability measure is the pullback of Lebesgue measure on the unit interval along a
  measure-preserving map, modulo null sets.
* `TauCeti.exists_isMeasureAlgebraHom_unitInterval_iff`: the measure algebra of `μ` is isomorphic to
  that of the unit interval if and only if `μ` is a separable probability measure without atoms.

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
open scoped ENNReal symmDiff

namespace MeasureTheory.Measure

/-- **Carathéodory's classification, on points.** A separable probability measure `μ` without atoms
on an arbitrary measurable space is carried by a measure-preserving map `f` to Lebesgue measure on
the unit interval, and every measurable set agrees `μ`-almost everywhere with the preimage of a
measurable subset of the unit interval. Thus the preimage map of `f` is an isomorphism of measure
algebras (`TauCeti.exists_isMeasureAlgebraHom_unitInterval_iff`). -/
theorem exists_measurePreserving_unitInterval_forall_ae_eq_preimage {S : Type*}
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] [IsSeparable μ] [NoAtoms μ] :
    ∃ f : S → I, MeasurePreserving f μ volume ∧
      ∀ s, MeasurableSet s → ∃ t, MeasurableSet t ∧ f ⁻¹' t =ᵐ[μ] s := by
  -- Pull `μ` back from an atomless probability measure on the Cantor space, modulo null sets.
  obtain ⟨q, hq, hqs⟩ := TauCeti.exists_measurable_forall_ae_eq_preimage (μ := μ)
  have : NoAtoms (μ.map q) := noAtoms_map_of_forall_ae_eq_preimage hq hqs
  have : NullSingletonClass (μ.map q) := NoAtoms.nullSingletonClass
  have hqμ : MeasurePreserving q μ (μ.map q) := ⟨hq, rfl⟩
  -- The Cantor space is standard Borel, so its atomless probability measure is the unit interval.
  obtain ⟨φ, ψ, hφ, hψ, hψφ, -⟩ := exists_mpModNull_equiv_unitInterval (μ.map q)
  refine ⟨φ ∘ q, hφ.comp hqμ, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, hts⟩ := hqs s hs
  refine ⟨ψ ⁻¹' t, hψ.measurable ht, ?_⟩
  rw [preimage_comp]
  refine (hqμ.quasiMeasurePreserving.preimage_ae_eq ?_).trans hts
  exact eventuallyEqSet_iff.2 (hψφ.mono fun x hx ↦ by simp [hx])

end MeasureTheory.Measure

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- **Classification of separable atomless probability measure algebras** (Carathéodory). The
measure algebra of a measure `μ` is isomorphic to that of Lebesgue measure on the unit interval,
through a measure-preserving homomorphism `η` that is onto up to null sets, if and only if `μ` is a
separable probability measure without atoms. The inverse homomorphism is given by
`TauCeti.IsMeasureAlgebraHom.exists_inverse`. -/
theorem exists_isMeasureAlgebraHom_unitInterval_iff :
    (∃ η : Set I → Set S, IsMeasureAlgebraHom η volume μ ∧
      ∀ s, MeasurableSet s → ∃ t, MeasurableSet t ∧ η t =ᵐ[μ] s) ↔
      IsProbabilityMeasure μ ∧ IsSeparable μ ∧ NoAtoms μ := by
  refine ⟨fun ⟨η, hη, hsurj⟩ ↦ ?_, fun ⟨_, _, _⟩ ↦
    (Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage μ).elim
      fun f ⟨hf, hfs⟩ ↦ ⟨(f ⁻¹' ·), hf.isMeasureAlgebraHom_preimage, hfs⟩⟩
  have hvol (t : Set I) : volume t ≠ ∞ := measure_ne_top _ _
  have hμη {t : Set I} (ht : MeasurableSet t) {s : Set S} (hts : η t =ᵐ[μ] s) :
      μ s = volume t := by
    rw [← measure_congr hts, hη.measure_eq ht (hvol t)]
  -- Total mass: `univ` is almost an image `η t`, and the image `η univ` has measure one.
  have hprob : IsProbabilityMeasure μ := by
    obtain ⟨t, ht, htu⟩ := hsurj univ .univ
    refine ⟨le_antisymm (hμη ht htu ▸ prob_le_one) ?_⟩
    rw [← measure_univ (μ := (volume : Measure I)), ← hη.measure_eq .univ (hvol univ)]
    exact measure_mono (subset_univ _)
  refine ⟨hprob, ⟨?_⟩, ⟨fun s hs ↦ ?_⟩⟩
  · -- The images of a countable measure-dense family of the unit interval are measure-dense.
    obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense (volume : Measure I)
    refine ⟨η '' 𝒜, h𝒜c.image η, ?_, fun s hs _ ε hε ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact hη.measurableSet (h𝒜.measurable a ha) (hvol a)
    obtain ⟨t, ht, hts⟩ := hsurj s hs
    obtain ⟨a, ha, hta⟩ := h𝒜.approx t ht (hvol t) ε hε
    refine ⟨η a, mem_image_of_mem η ha, ?_⟩
    rwa [← measure_congr (hts.symmDiff EventuallyEqSet.rfl),
      hη.measure_symmDiff ht (hvol t) (h𝒜.measurable a ha) (hvol a)]
  · -- An atom `s = η t` would make `t` an atom: a smaller subset `u` of `t` gives a measurable
    -- subset `s ∩ η u` of `s` of measure strictly between `0` and `μ s`.
    have : NoAtoms (volume : Measure I) := ⟨fun t ↦ Measure.not_isAtom_of_nullSingletonClass t⟩
    obtain ⟨t, ht, hts⟩ := hsurj s hs.measurableSet
    obtain ⟨u, hut, hu, hu0, hut'⟩ :=
      NoAtoms.exists_measurable_subset_lt ht (hμη ht hts ▸ hs.pos)
    have hus : η u ≤ᵐ[μ] s := ((hη.ae_subset_iff hu (hvol u) ht (hvol t)).2
      (EventuallySubset.of_subset hut)).congr EventuallyEqSet.rfl hts
    have hsu : μ (s ∩ η u) = volume u := by
      rw [inter_comm, (ae_subset_iff_measure_inter_eq hs.measurableSet.nullMeasurableSet
        (hη.measure_ne_top hu (hvol u))).1 hus, hη.measure_eq hu (hvol u)]
    rcases hs.measure_eq_zero_or_eq' _ inter_subset_left
      (hs.measurableSet.inter (hη.measurableSet hu (hvol u))) with h | h
    · exact hu0.ne' (hsu ▸ h)
    · exact hut'.ne (hsu ▸ h.trans (hμη ht hts))

end TauCeti
