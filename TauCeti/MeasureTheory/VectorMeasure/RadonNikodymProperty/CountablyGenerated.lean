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
# The Radon–Nikodým property for measures on countably generated spaces

The Radon–Nikodým property `TauCeti.HasRNP X` is defined using Lebesgue measure on the unit
interval `[0, 1]`. This file shows that it gives the Radon–Nikodým property with respect to every
σ-finite measure without atoms on a countably generated measurable space
(`TauCeti.HasRNP.hasRNPWith_of_noAtoms`) and, for a Banach space `X`, with respect to every
σ-finite measure on a countably generated measurable space
(`TauCeti.HasRNP.hasRNPWith_of_countablyGenerated`). Standard Borel spaces are countably generated,
and a σ-finite measure with null singletons on such a space has no atoms.

A σ-finite measure is equivalent to a finite one, `MeasureTheory.Measure.toFinite`, and equivalent
σ-finite measures have the same Radon–Nikodým property. A countably generated measurable space is
pulled back from the Cantor space `ℕ → Bool` along a single measurable map, so the property is
transported from the image of this finite measure on the Cantor space, which is standard Borel.

On a standard Borel space a finite measure splits into its restriction to the countable set of
points of positive mass and a remainder with null singletons. Every Banach space has the
Radon–Nikodým property with respect to the first part
(`TauCeti.hasRNPWith_of_countable_of_ae_mem`), and the two parts are glued by
`TauCeti.hasRNPWith_iff_forall_restrict`. For the second part, every measurable set agrees up to a
null set with the preimage of a Borel set under a measure-preserving map into the unit interval
with a multiple of Lebesgue measure, so the property is transported along that map with
`TauCeti.HasRNPWith.of_measurePreserving_of_ae_eq_preimage`. On the Cantor space, a probability
measure with null singletons is isomorphic modulo null sets to the unit interval
(`MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval`). The image of a measure without atoms
has no atoms on the Cantor space (`MeasureTheory.Measure.noAtoms_map_of_comap_eq`), so in
particular its singletons are null; this gives the atomless case without completeness of `X`.

Completeness of `X` is needed for measures with atoms: the Bochner integral in an incomplete space
vanishes, so a Dirac mass carrying a nonzero vector has no density.

## Main results

* `TauCeti.HasRNP.hasRNPWith_of_noAtoms`: the Radon–Nikodým property with respect to a σ-finite
  measure without atoms on a countably generated measurable space.
* `TauCeti.HasRNP.hasRNPWith_of_countablyGenerated`: for a Banach space, the Radon–Nikodým property
  with respect to a σ-finite measure on a countably generated measurable space.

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

/-- The Radon–Nikodým property with respect to a σ-finite measure `μ` on a countably generated
space follows from the property with respect to the finite image measures `μ.toFinite.map q` on
the Cantor space, for the measurable maps `q` along which the σ-algebra of the Cantor space pulls
back to that of the source. -/
private theorem hasRNPWith_of_forall_map_cantor {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] {μ : Measure S} [SigmaFinite μ]
    (h : ∀ q : S → ℕ → Bool, Measurable q →
      MeasurableSpace.comap q inferInstance = ‹MeasurableSpace S› →
        HasRNPWith X (μ.toFinite.map q)) :
    HasRNPWith X μ := by
  -- Pull the measurable structure of `S` back from the Cantor space along a single map `q`.
  obtain ⟨q, hq, hqS⟩ := Set.Countable.exists_measurable_comap_eq_generateFrom
    (MeasurableSpace.countable_countableGeneratingSet (α := S))
    fun _ => MeasurableSpace.measurableSet_countableGeneratingSet
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hqS
  exact (hasRNPWith_congr_ac (absolutelyContinuous_toFinite μ)
    (toFinite_absolutelyContinuous μ)).2
    ((h q hq hqS).of_measurePreserving_of_comap_eq ⟨hq, rfl⟩ hqS)

/-- **The Radon–Nikodým property for atomless measures.** A real normed space with the
Radon–Nikodým property has the Radon–Nikodým property with respect to every σ-finite measure
without atoms on a countably generated measurable space. -/
theorem HasRNP.hasRNPWith_of_noAtoms {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] {μ : Measure S} [SigmaFinite μ] [NoAtoms μ]
    (h : HasRNP X) : HasRNPWith X μ :=
  hasRNPWith_of_forall_map_cantor fun q hq hqS => by
    -- The image of `μ` has no atoms, so null singletons, and so does the image of the finite
    -- measure `μ.toFinite ≪ μ`.
    have : NoAtoms (μ.map q) := Measure.noAtoms_map_of_comap_eq hqS
    have : NullSingletonClass (μ.map q) := NoAtoms.nullSingletonClass
    have : NullSingletonClass (μ.toFinite.map q) :=
      NullSingletonClass.of_absolutelyContinuous ((toFinite_absolutelyContinuous μ).map hq)
    exact h.hasRNPWith_of_nullSingletonClass

/-- A real Banach space with the Radon–Nikodým property has the Radon–Nikodým property with
respect to every finite measure on a standard Borel space. The points of positive mass form a
countable set `C`; every Banach space has the property with respect to the restriction to `C`, and
the restriction to the complement of `C` has null singletons. -/
private theorem HasRNP.hasRNPWith_of_standardBorelSpace [CompleteSpace X] {T : Type*}
    [MeasurableSpace T] [StandardBorelSpace T] {ν : Measure T} [IsFiniteMeasure ν]
    (h : HasRNP X) : HasRNPWith X ν := by
  set C : Set T := {t | 0 < ν {t}}
  have hC : C.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun t => measurableSet_singleton t) fun _ _ hst => disjoint_singleton.2 hst
  have : NullSingletonClass (ν.restrict Cᶜ) := ⟨fun t => by
    rw [Measure.restrict_apply (measurableSet_singleton t)]
    by_cases ht : t ∈ C
    · rw [singleton_inter_eq_empty.2 (notMem_compl_iff.2 ht), measure_empty]
    · exact measure_mono_null inter_subset_left (nonpos_iff_eq_zero.1 (not_lt.1 ht))⟩
  -- Glue the part `C` carried by the points of positive mass to the part `Cᶜ` with null
  -- singletons.
  refine (hasRNPWith_iff_forall_restrict (s := fun n => if n = 0 then C else Cᶜ)
    (fun n => by split_ifs; exacts [hC.measurableSet, hC.measurableSet.compl])
    (eq_univ_of_forall fun t => ?_)).2 fun n => ?_
  · by_cases ht : t ∈ C
    exacts [mem_iUnion.2 ⟨0, by simpa⟩, mem_iUnion.2 ⟨1, by simpa⟩]
  · split_ifs
    exacts [hasRNPWith_of_countable_of_ae_mem hC (ae_restrict_mem hC.measurableSet),
      h.hasRNPWith_of_nullSingletonClass]

/-- **The Radon–Nikodým property for measures on countably generated spaces.** A real Banach
space with the Radon–Nikodým property has the Radon–Nikodým property with respect to every
σ-finite measure on a countably generated measurable space. -/
theorem HasRNP.hasRNPWith_of_countablyGenerated [CompleteSpace X] {S : Type*}
    [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] {μ : Measure S} [SigmaFinite μ]
    (h : HasRNP X) : HasRNPWith X μ :=
  hasRNPWith_of_forall_map_cantor fun _ _ _ => h.hasRNPWith_of_standardBorelSpace

end TauCeti
