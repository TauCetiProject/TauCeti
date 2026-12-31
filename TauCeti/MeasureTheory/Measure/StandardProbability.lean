/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso.Completion

import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Standard probability spaces

A probability `μ` on an arbitrary measurable space `X` is *standard*, or a *standard probability
space*, when its completion is isomorphic modulo null sets to the completion of a probability on
a standard Borel space. These are the probability spaces whose completion is a Lebesgue space in
the sense of Rokhlin. The definition only sees the completed space, so a probability and its
completion are standard together; this is what lets completed spaces such as Lebesgue measure on
the Lebesgue σ-algebra of the unit interval qualify, although they are not isomorphic modulo null
sets to any probability on a standard Borel space with its own σ-algebra.

A probability is *standard nonatomic* when its completion is isomorphic modulo null sets to the
completion of Lebesgue measure on `unitInterval`.

## Main declarations

* `MeasureTheory.Measure.IsStandardProbability`: the completion of `μ` is isomorphic modulo null
  sets to the completion of a probability on a standard Borel space.
* `MeasureTheory.Measure.IsStandardNonatomicProbability`: the completion of `μ` is isomorphic
  modulo null sets to the completion of Lebesgue measure on `unitInterval`.
* `MeasureTheory.Measure.isStandardProbability_of_standardBorelSpace`: every probability on a
  standard Borel space is standard; so is every Borel probability on a Polish space.
* `TauCeti.Mod0MeasureIso.isStandardProbability_iff` and
  `MeasureTheory.Measure.isStandardProbability_iff_of_mod0MeasureIso_completion`: standardness is
  invariant under isomorphism modulo null sets, of the measures or of their completions.
* `MeasureTheory.Measure.isStandardProbability_completion_iff`: a probability and its completion
  are standard together.
* `MeasureTheory.Measure.isStandardProbability_comap_subtypeVal_iff`: a probability is standard
  exactly when its restriction to a set of full measure is.
* `MeasureTheory.Measure.isStandardNonatomicProbability_iff`: a probability is standard
  nonatomic exactly when it is standard and has no atoms.
* `TauCeti.Mod0MeasureIso.isStandardNonatomicProbability_iff`: being standard nonatomic is
  invariant under isomorphism modulo null sets.

## References

* O. Sarig, *Lecture notes on ergodic theory* (2023), Appendix A: Definition A.2 (standard
  probability spaces), Theorem A.2 (the nonatomic case) and Definition A.5 (Lebesgue spaces).
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace MeasureTheory.Measure

variable {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X'] {μ : Measure X}
  {μ' : Measure X'}

/-- A measure `μ` is a *standard probability*, or `(X, μ)` a standard probability space, when
its completion is isomorphic modulo null sets to the completion of a probability `ν` on a
standard Borel space `Y`.

The model `Y` is taken in `Type`; since every standard Borel space embeds measurably into `ℝ`,
this is no restriction, and `isStandardProbability_of_mod0MeasureIso_completion` accepts a model
in any universe. A standard probability is a probability measure
(`MeasureTheory.Measure.IsStandardProbability.isProbabilityMeasure`). -/
def IsStandardProbability (μ : Measure X) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (ν : Measure Y),
    IsProbabilityMeasure ν ∧
      Nonempty (TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace Y ν)
        μ.completion ν.completion)

theorem isStandardProbability_def :
    μ.IsStandardProbability ↔
      ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (ν : Measure Y),
        IsProbabilityMeasure ν ∧
          Nonempty (TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace Y ν)
            μ.completion ν.completion) :=
  Iff.rfl

/-- A model of a completed measure on a standard Borel space, in any universe, moves to a model on
`ℝ` along the measurable embedding `embeddingReal`. -/
private theorem exists_real_of_mod0MeasureIso_completion {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (e : TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace Y ν)
      μ.completion ν.completion) :
    ∃ ν' : Measure ℝ, IsProbabilityMeasure ν' ∧
      Nonempty (TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace ℝ ν')
        μ.completion ν'.completion) := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  exact ⟨ν.map (embeddingReal Y), inferInstance,
    ⟨e.trans ((measurableEmbedding_embeddingReal Y).mod0MeasureIso rfl).completion⟩⟩

/-- A standard probability has a model on `ℝ`: its completion is isomorphic modulo null sets to
the completion of a Borel probability on the real line. -/
theorem isStandardProbability_iff_exists_real :
    μ.IsStandardProbability ↔
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        Nonempty (TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace ℝ ν)
          μ.completion ν.completion) :=
  ⟨fun ⟨_, _, _, _, _, ⟨e⟩⟩ ↦ exists_real_of_mod0MeasureIso_completion e,
    fun ⟨ν, hν, he⟩ ↦ ⟨ℝ, inferInstance, inferInstance, ν, hν, he⟩⟩

/-- A measure whose completion is isomorphic modulo null sets to the completion of a probability on
a standard Borel space, in any universe, is a standard probability. -/
theorem isStandardProbability_of_mod0MeasureIso_completion {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (e : TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace Y ν)
      μ.completion ν.completion) :
    μ.IsStandardProbability :=
  isStandardProbability_iff_exists_real.mpr (exists_real_of_mod0MeasureIso_completion e)

/-- A standard probability is a probability measure. -/
theorem IsStandardProbability.isProbabilityMeasure (h : μ.IsStandardProbability) :
    IsProbabilityMeasure μ := by
  obtain ⟨Y, _, _, ν, hν, ⟨e⟩⟩ := h
  -- Completion changes no measure of a set, so `ν.completion`, its image `μ.completion` under
  -- the backward map, and hence `μ` are probability measures.
  have : IsProbabilityMeasure ν.completion := ⟨(ν.completion_apply univ).trans measure_univ⟩
  have : IsProbabilityMeasure μ.completion := e.map_invFun ▸ inferInstance
  exact ⟨(μ.completion_apply univ).symm.trans (measure_univ (μ := μ.completion))⟩

/-- Standardness is invariant under isomorphism modulo null sets of the completions. -/
theorem isStandardProbability_iff_of_mod0MeasureIso_completion
    (e : TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace X' μ')
      μ.completion μ'.completion) :
    μ.IsStandardProbability ↔ μ'.IsStandardProbability :=
  ⟨fun ⟨Y, mY, hY, ν, hν, ⟨f⟩⟩ ↦ ⟨Y, mY, hY, ν, hν, ⟨e.symm.trans f⟩⟩,
    fun ⟨Y, mY, hY, ν, hν, ⟨f⟩⟩ ↦ ⟨Y, mY, hY, ν, hν, ⟨e.trans f⟩⟩⟩

/-- A measure and its completion are standard probabilities together. -/
@[simp]
theorem isStandardProbability_completion_iff :
    μ.completion.IsStandardProbability ↔ μ.IsStandardProbability :=
  isStandardProbability_iff_of_mod0MeasureIso_completion
    (TauCeti.Mod0MeasureIso.completionId μ.completion)

end MeasureTheory.Measure

namespace TauCeti.Mod0MeasureIso

variable {X X' Y : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  {μ : Measure X} {μ' : Measure X'} {ν : Measure Y}

/-- Standardness is invariant under isomorphism modulo null sets. -/
theorem isStandardProbability_iff (e : Mod0MeasureIso X X' μ μ') :
    μ.IsStandardProbability ↔ μ'.IsStandardProbability :=
  Measure.isStandardProbability_iff_of_mod0MeasureIso_completion e.completion

/-- A measure isomorphic modulo null sets to a probability on a standard Borel space, without
completing either, is a standard probability. -/
theorem isStandardProbability [StandardBorelSpace Y] [IsProbabilityMeasure ν]
    (e : Mod0MeasureIso X Y μ ν) : μ.IsStandardProbability :=
  Measure.isStandardProbability_of_mod0MeasureIso_completion e.completion

end TauCeti.Mod0MeasureIso

namespace MeasureTheory.Measure

variable {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X'] {μ : Measure X}
  {μ' : Measure X'}

/-- Every probability on a standard Borel space is a standard probability, through the identity.
In particular every Borel probability on a Polish space, or on a compact metrizable space, is. -/
theorem isStandardProbability_of_standardBorelSpace [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : μ.IsStandardProbability :=
  (TauCeti.Mod0MeasureIso.refl μ).isStandardProbability

/-- A measure is a standard probability exactly when its restriction to a set `s` of full measure,
as a measure on the subtype `s`, is. The set `s` need only be null-measurable, which its full
measure already ensures. -/
theorem isStandardProbability_comap_subtypeVal_iff {s : Set X} (hμs : ∀ᵐ x ∂μ, x ∈ s) :
    (μ.comap ((↑) : s → X)).IsStandardProbability ↔ μ.IsStandardProbability := by
  -- Replace `s` by a measurable subset `t` of full measure, and compare both subtypes.
  have hs : NullMeasurableSet s μ := (NullMeasurableSet.of_null (mem_ae_iff.mp hμs)).of_compl
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  have hμt : ∀ᵐ x ∂μ, x ∈ t := by
    filter_upwards [hμs, hst.mem_iff] with x hx h using h.mpr hx
  rcases isEmpty_or_nonempty t with hempty | hne
  · -- An empty full-measure set forces `μ = 0`, and neither side is then a probability.
    have hμ : μ = 0 := by
      rw [isEmpty_coe_sort.mp hempty] at hμt
      simpa using hμt
    subst hμ
    refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
    · have := h.isProbabilityMeasure
      exact IsProbabilityMeasure.ne_zero _ (comap_zero ((↑) : s → X))
    · have := h.isProbabilityMeasure
      exact IsProbabilityMeasure.ne_zero (0 : Measure X) rfl
  · -- Both restrictions give a measurable `A` the mass `μ (t ∩ A) = μ (s ∩ A)`.
    have hmap : (μ.comap ((↑) : t → X)).map (inclusion hts) = μ.comap ((↑) : s → X) := by
      ext u hu
      obtain ⟨A, hA, rfl⟩ := hu
      have himage : ∀ v : Set s, MeasurableSet v → NullMeasurableSet ((↑) '' v) μ := by
        rintro _ ⟨B, hB, rfl⟩
        rw [Subtype.image_preimage_coe]
        exact hs.inter hB.nullMeasurableSet
      rw [map_apply (measurable_inclusion hts) (measurable_subtypeVal hA),
        comap_subtypeVal_apply ht, comap_apply₀ _ _ Subtype.val_injective himage
          (measurable_subtypeVal hA).nullMeasurableSet,
        ← preimage_comp, val_comp_inclusion, Subtype.image_preimage_coe,
        Subtype.image_preimage_coe]
      exact measure_congr (hst.inter Filter.EventuallyEqSet.rfl)
    have hval := (MeasurableEmbedding.subtypeVal ht).mod0MeasureIso
      (map_comap_subtype_coe_eq_self μ ht (mem_ae_iff.mp hμt))
    have hincl := (ht.measurableEmbedding_inclusion hts).mod0MeasureIso hmap
    exact hincl.isStandardProbability_iff.symm.trans hval.isStandardProbability_iff

/-! ### Standard nonatomic probabilities -/

/-- A measure `μ` is a *standard nonatomic probability* when its completion is isomorphic modulo
null sets to the completion of Lebesgue measure on `unitInterval`. By
`MeasureTheory.Measure.isStandardNonatomicProbability_iff`, these are the standard probabilities
without atoms. -/
def IsStandardNonatomicProbability (μ : Measure X) : Prop :=
  Nonempty (TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace I volume)
    μ.completion (volume : Measure I).completion)

theorem isStandardNonatomicProbability_def :
    μ.IsStandardNonatomicProbability ↔
      Nonempty (TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace I volume)
        μ.completion (volume : Measure I).completion) :=
  Iff.rfl

/-- Being a standard nonatomic probability is invariant under isomorphism modulo null sets of the
completions. -/
theorem isStandardNonatomicProbability_iff_of_mod0MeasureIso_completion
    (e : TauCeti.Mod0MeasureIso (NullMeasurableSpace X μ) (NullMeasurableSpace X' μ')
      μ.completion μ'.completion) :
    μ.IsStandardNonatomicProbability ↔ μ'.IsStandardNonatomicProbability :=
  ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- A measure and its completion are standard nonatomic probabilities together. -/
@[simp]
theorem isStandardNonatomicProbability_completion_iff :
    μ.completion.IsStandardNonatomicProbability ↔ μ.IsStandardNonatomicProbability :=
  isStandardNonatomicProbability_iff_of_mod0MeasureIso_completion
    (TauCeti.Mod0MeasureIso.completionId μ.completion)

/-- A standard nonatomic probability is a standard probability. -/
theorem IsStandardNonatomicProbability.isStandardProbability
    (h : μ.IsStandardNonatomicProbability) : μ.IsStandardProbability :=
  let ⟨e⟩ := h
  isStandardProbability_of_mod0MeasureIso_completion e

/-- A standard nonatomic probability has no atoms. -/
theorem IsStandardNonatomicProbability.noAtoms (h : μ.IsStandardNonatomicProbability) :
    NoAtoms μ :=
  let ⟨e⟩ := h
  have : NoAtoms (volume : Measure I) := noAtoms_of_nullSingletonClass
  noAtoms_completion_iff.mp (e.noAtoms_iff.mpr (noAtoms_completion_iff.mpr this))

/-- A standard probability without atoms is a standard nonatomic probability: the absence of atoms
passes to the standard Borel model, where every singleton becomes null, and such a model is
isomorphic modulo null sets to the unit interval. -/
theorem IsStandardProbability.isStandardNonatomicProbability (h : μ.IsStandardProbability)
    [NoAtoms μ] : μ.IsStandardNonatomicProbability := by
  obtain ⟨Y, _, _, ν, hν, ⟨e⟩⟩ := h
  have : NoAtoms ν :=
    noAtoms_completion_iff.mp (e.noAtoms_iff.mp (noAtoms_completion_iff.mpr inferInstance))
  have : NullSingletonClass ν := NoAtoms.nullSingletonClass
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := exists_mpModNull_equiv_unitInterval ν
  exact ⟨e.trans (TauCeti.Mod0MeasureIso.ofMeasurePreserving hf hg hgf hfg).completion⟩

/-- A measure is a standard nonatomic probability if and only if it is a standard probability
without atoms. -/
theorem isStandardNonatomicProbability_iff :
    μ.IsStandardNonatomicProbability ↔ μ.IsStandardProbability ∧ NoAtoms μ :=
  ⟨fun h ↦ ⟨h.isStandardProbability, h.noAtoms⟩,
    fun ⟨h, _⟩ ↦ h.isStandardNonatomicProbability⟩

/-- Lebesgue measure on the unit interval is a standard nonatomic probability. -/
theorem isStandardNonatomicProbability_volume_unitInterval :
    (volume : Measure I).IsStandardNonatomicProbability :=
  ⟨TauCeti.Mod0MeasureIso.refl _⟩

end MeasureTheory.Measure

namespace TauCeti.Mod0MeasureIso

variable {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X'] {μ : Measure X}
  {μ' : Measure X'}

/-- Being a standard nonatomic probability is invariant under isomorphism modulo null sets. -/
theorem isStandardNonatomicProbability_iff (e : Mod0MeasureIso X X' μ μ') :
    μ.IsStandardNonatomicProbability ↔ μ'.IsStandardNonatomicProbability :=
  Measure.isStandardNonatomicProbability_iff_of_mod0MeasureIso_completion e.completion

/-- A measure isomorphic modulo null sets to Lebesgue measure on the unit interval, without
completing either, is a standard nonatomic probability. -/
theorem isStandardNonatomicProbability (e : Mod0MeasureIso X I μ volume) :
    μ.IsStandardNonatomicProbability :=
  ⟨e.completion⟩

end TauCeti.Mod0MeasureIso
