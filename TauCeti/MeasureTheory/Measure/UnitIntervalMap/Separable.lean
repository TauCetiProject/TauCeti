/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Transport of separable atomless probability measures to the unit interval

A separable atomless probability measure on an arbitrary measurable space is sent to Lebesgue
measure on the unit interval by a measure-preserving map whose measurable preimages exhaust
the measurable sets modulo null sets
(`MeasureTheory.Measure.exists_measurePreserving_unitInterval_forall_ae_eq_preimage`).
The construction uses the countable encoding into Cantor space and the standard-Borel
transport theorem. It adapts the formalization in Tau Ceti PR #55876 by elorist.
-/

public section

open MeasureTheory Set Filter unitInterval

namespace MeasureTheory.Measure

/-- **Carathéodory's classification, on points.** A separable probability measure `μ` without atoms
on an arbitrary measurable space is carried by a measure-preserving map `f` to Lebesgue measure on
the unit interval, and every measurable set agrees `μ`-almost everywhere with the preimage of a
measurable subset of the unit interval. Thus the preimage map of `f` is an isomorphism of measure
algebras. Adapted from Tau Ceti PR #55876 by elorist. -/
theorem exists_measurePreserving_unitInterval_forall_ae_eq_preimage {S : Type*}
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] [IsSeparable μ] [NoAtoms μ] :
    ∃ f : S → I, MeasurePreserving f μ volume ∧
      ∀ s, MeasurableSet s → ∃ t, MeasurableSet t ∧ f ⁻¹' t =ᵐ[μ] s := by
  -- Encode the measurable sets modulo null sets in an atomless Cantor-space probability measure.
  obtain ⟨q, hq, hqs⟩ := TauCeti.exists_measurable_forall_ae_eq_preimage (μ := μ)
  have : NoAtoms (μ.map q) := hq.aemeasurable.noAtoms_map_of_forall_ae_eq_preimage hqs
  have : NullSingletonClass (μ.map q) := NoAtoms.nullSingletonClass
  have hqμ : MeasurePreserving q μ (μ.map q) := hq.measurePreserving μ
  -- The Cantor space is standard Borel, so its atomless probability measure is the unit interval.
  obtain ⟨φ, ψ, hφ, hψ, hψφ, -⟩ := exists_mpModNull_equiv_unitInterval (μ.map q)
  refine ⟨φ ∘ q, hφ.comp hqμ, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, hts⟩ := hqs s hs
  refine ⟨ψ ⁻¹' t, hψ.measurable ht, ?_⟩
  rw [preimage_comp]
  refine (hqμ.quasiMeasurePreserving.preimage_ae_eq ?_).trans hts
  have hinv : ψ ∘ φ =ᵐ[μ.map q] id := hψφ
  simpa only [Set.preimage_comp, Set.preimage_id] using hinv.preimage t

end MeasureTheory.Measure
