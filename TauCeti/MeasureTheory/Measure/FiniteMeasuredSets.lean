/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.UniformSpace.Separation
public import TauCeti.MeasureTheory.Measure.MeasuredSets.Basic
public import TauCeti.MeasureTheory.Measure.MeasuredSets.Completion
public import TauCeti.MeasureTheory.Measure.NullMeasurable
public import TauCeti.Topology.Algebra.SeparationQuotient.Lattice
import TauCeti.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.EMetricSpace.SeparationQuotient

/-!
# The metric space of finite-measure sets modulo null sets

For an arbitrary measure `μ`, the measurable sets of finite measure carry the pseudo-distance
`μ (s ∆ t)`. They form the type `TauCeti.FiniteMeasuredSets μ`, the finite-measure part of
Mathlib's `MeasureTheory.MeasuredSets μ`. The extended distance of `MeasuredSets μ` is finite on
these sets, so it is turned into the real pseudo-distance `μ.real (s ∆ t)`
(`TauCeti.FiniteMeasuredSets.dist_def`).

Two sets are at distance zero exactly when they agree almost everywhere
(`TauCeti.FiniteMeasuredSets.inseparable_iff`). The separation quotient
`SeparationQuotient (FiniteMeasuredSets μ)` is therefore the metric space of finite-measure sets
modulo null sets: two sets have the same class exactly when they agree almost everywhere
(`TauCeti.FiniteMeasuredSets.mk_eq_mk_iff_ae_eq`), and the distance of two classes is the measure
of the symmetric difference of any representatives (`TauCeti.FiniteMeasuredSets.dist_mk_mk`,
`TauCeti.FiniteMeasuredSets.edist_mk_mk`). For a finite measure every measurable set appears and
this is the measure algebra of `μ` with its usual metric
(`TauCeti.FiniteMeasuredSets.measureAlgebraIsometryEquiv`). For an arbitrary measure only the sets
of finite measure appear; these are closed under union, intersection and difference, but in general
not under complement.

The set operations make `FiniteMeasuredSets μ` a generalized Boolean algebra. Each of union,
intersection and difference changes by at most the sum of the changes in its two arguments. On
representatives this is a bound on extended distances, for instance
`μ ((s ∪ t) ∆ (s' ∪ t')) ≤ μ (s ∆ s') + μ (t ∆ t')` (`TauCeti.FiniteMeasuredSets.edist_sup_sup_le`,
`TauCeti.FiniteMeasuredSets.edist_inf_inf_le`, `TauCeti.FiniteMeasuredSets.edist_sdiff_sdiff_le`).
So the operations are jointly continuous and descend to the separation quotient; union and
intersection descend as for any topological lattice (`SeparationQuotient.instLattice`). The
quotient is again a generalized Boolean algebra
(`TauCeti.FiniteMeasuredSets.instGeneralizedBooleanAlgebraSeparationQuotient`), ordered by
inclusion up to null sets (`TauCeti.FiniteMeasuredSets.mk_le_mk_iff`). On classes the same bounds
hold for the real distance (`TauCeti.FiniteMeasuredSets.dist_sup_sup_le`,
`TauCeti.FiniteMeasuredSets.dist_inf_inf_le`, `TauCeti.FiniteMeasuredSets.dist_sdiff_sdiff_le`),
and difference is jointly continuous
(`TauCeti.FiniteMeasuredSets.continuous_sdiff_separationQuotient`). The measure of a set is its
distance to `⊥`, both for sets and for classes (`TauCeti.FiniteMeasuredSets.edist_bot`,
`TauCeti.FiniteMeasuredSets.dist_bot`, `TauCeti.FiniteMeasuredSets.edist_mk_bot`,
`TauCeti.FiniteMeasuredSets.dist_mk_bot`). For a finite measure the whole space has finite
measure, so the sets and their classes also have complements and form Boolean algebras
(`TauCeti.FiniteMeasuredSets.instBooleanAlgebra`,
`TauCeti.FiniteMeasuredSets.instBooleanAlgebraSeparationQuotient`), and complement preserves the
distance between classes (`TauCeti.FiniteMeasuredSets.dist_compl_compl`).

Separability of this metric space is separability of the measure
(`TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff`). This is the condition on
the measure in the separability criterion for Bochner spaces: for `1 ≤ p < ∞` and nonzero
`Lᵖ(μ; E)`, the space `Lᵖ(μ; E)` is separable exactly when `μ` is separable and the coefficient
space `E` is separable.

The quotient is natural in the measure space:

* A measure-preserving map `f` pulls finite-measure sets back to finite-measure sets
  (`TauCeti.FiniteMeasuredSets.preimage`), preserving the distance, so it induces an isometry of
  the quotients (`TauCeti.FiniteMeasuredSets.isometry_map_preimage`). This pullback respects
  identities and composition and depends only on the almost everywhere class of `f`
  (`TauCeti.FiniteMeasuredSets.map_preimage_congr_ae`). If every finite-measure measurable set is
  almost everywhere a measurable preimage, the induced map of quotients is an isometric equivalence
  (`TauCeti.FiniteMeasuredSets.preimageIsometryEquiv`).
* Restriction of the measure to a set `A` is a contraction
  (`TauCeti.FiniteMeasuredSets.restrict`, `TauCeti.FiniteMeasuredSets.lipschitzWith_restrict`),
  and so is the induced map of the quotients
  (`TauCeti.FiniteMeasuredSets.lipschitzWith_map_restrict`). For measurable `A`, intersection with
  `A` embeds the quotient for `μ.restrict A` isometrically into the quotient for `μ`
  (`TauCeti.FiniteMeasuredSets.ofRestrict`, `TauCeti.FiniteMeasuredSets.isometry_map_ofRestrict`).
* Completing the measure does not change the quotient: the inclusion of measurable sets into
  null-measurable sets induces an isometric equivalence
  `TauCeti.FiniteMeasuredSets.completionIsometryEquiv μ` with the quotient for `μ.completion`. If
  `μ` is finite, then so is `μ.completion` (`MeasureTheory.Measure.completion.isFiniteMeasure`), and
  both quotients are Boolean algebras.

## Main declarations

* `TauCeti.FiniteMeasuredSets μ`: the measurable sets of finite `μ`-measure, with the
  pseudo-distance `μ.real (s ∆ t)`.
* `TauCeti.FiniteMeasuredSets.mk_eq_mk_iff_ae_eq`: two sets have the same class in the separation
  quotient exactly when they agree almost everywhere.
* `TauCeti.FiniteMeasuredSets.instGeneralizedBooleanAlgebraSeparationQuotient`: the classes form a
  generalized Boolean algebra, and for a finite measure a Boolean algebra
  (`TauCeti.FiniteMeasuredSets.instBooleanAlgebraSeparationQuotient`).
* `TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff`: the quotient is separable
  exactly when `μ` is separable.
* `TauCeti.FiniteMeasuredSets.completionIsometryEquiv`: the isometric equivalence with the quotient
  for the completed measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.2.27 and Proposition 1.2.29.
* P. R. Halmos, *Measure Theory*, Springer, 1974, Chapter VIII (measure rings).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal symmDiff

namespace TauCeti

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

/-- The measurable sets of finite `μ`-measure. It carries the pseudo-distance `μ.real (s ∆ t)`
(`TauCeti.FiniteMeasuredSets.dist_def`), the restriction of the extended distance of
`MeasureTheory.MeasuredSets μ`, and the set operations `∪`, `∩` and `\` as `⊔`, `⊓` and `\`. -/
@[expose] def FiniteMeasuredSets (μ : Measure α) : Type _ := {s : MeasuredSets μ // μ s ≠ ∞}

namespace FiniteMeasuredSets

instance : SetLike (FiniteMeasuredSets μ) α where
  coe s := (s.val : Set α)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- The order of inclusion. -/
instance : PartialOrder (FiniteMeasuredSets μ) :=
  .ofSetLike _

@[ext]
theorem ext {s t : FiniteMeasuredSets μ} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  SetLike.ext h

/-- The underlying set of `s` is that of `s` regarded as an element of `MeasuredSets μ`. -/
@[simp]
theorem coe_val (s : FiniteMeasuredSets μ) : ((s.val : MeasuredSets μ) : Set α) = s :=
  (rfl)

theorem measurableSet (s : FiniteMeasuredSets μ) : MeasurableSet (s : Set α) :=
  s.val.property

theorem measure_ne_top (s : FiniteMeasuredSets μ) : μ s ≠ ∞ :=
  s.property

/-- A measurable set of finite measure, as an element of `FiniteMeasuredSets μ`. -/
def ofMeasurableSet (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : FiniteMeasuredSets μ :=
  ⟨⟨s, hs⟩, hμs⟩

@[simp]
theorem mem_ofMeasurableSet {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {x : α} :
    x ∈ ofMeasurableSet s hs hμs ↔ x ∈ s :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_ofMeasurableSet (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    (ofMeasurableSet s hs hμs : Set α) = s :=
  (rfl)

/-- The pseudo-distance `μ.real (s ∆ t)`. Its extended distance is that of the subtype of
`MeasureTheory.MeasuredSets μ`, which is finite on sets of finite measure. -/
noncomputable instance : PseudoMetricSpace (FiniteMeasuredSets μ) :=
  letI : PseudoEMetricSpace (FiniteMeasuredSets μ) :=
    inferInstanceAs (PseudoEMetricSpace {s : MeasuredSets μ // μ s ≠ ∞})
  PseudoEMetricSpace.toPseudoMetricSpaceOfDist (fun s t ↦ μ.real ((s : Set α) ∆ t))
    (fun _ _ ↦ measureReal_nonneg) fun s t ↦
      (ofReal_measureReal (measure_symmDiff_ne_top s.measure_ne_top t.measure_ne_top)).symm

theorem edist_def (s t : FiniteMeasuredSets μ) : edist s t = μ ((s : Set α) ∆ t) :=
  (rfl)

theorem dist_def (s t : FiniteMeasuredSets μ) : dist s t = μ.real ((s : Set α) ∆ t) :=
  (rfl)

/-- Two measurable sets of finite measure are inseparable exactly when they agree almost
everywhere. -/
@[simp]
theorem inseparable_iff {s t : FiniteMeasuredSets μ} :
    Inseparable s t ↔ (s : Set α) =ᵐ[μ] t :=
  -- The topology is that of the subtype of `MeasuredSets μ`, by construction of the instance.
  (subtype_inseparable_iff s t).trans MeasuredSets.inseparable_iff_ae_eq

/-- A measure `μ` is separable exactly when its measurable sets of finite measure, with the
pseudo-distance `μ (s ∆ t)`, form a separable space. -/
theorem separableSpace_iff : SeparableSpace (FiniteMeasuredSets μ) ↔ IsSeparable μ :=
  -- The topology is that of the subtype of `MeasuredSets μ`, by construction of the instance.
  isSeparable_iff_separableSpace_measuredSets_measure_ne_top.symm

/-! ### The set operations -/

instance : Max (FiniteMeasuredSets μ) where
  max s t := .ofMeasurableSet (s ∪ t) (s.measurableSet.union t.measurableSet)
    (measure_union_ne_top s.measure_ne_top t.measure_ne_top)

instance : Min (FiniteMeasuredSets μ) where
  min s t := .ofMeasurableSet (s ∩ t) (s.measurableSet.inter t.measurableSet)
    (measure_inter_lt_top_of_left_ne_top s.measure_ne_top).ne

instance : SDiff (FiniteMeasuredSets μ) where
  sdiff s t := .ofMeasurableSet (s \ t) (s.measurableSet.diff t.measurableSet)
    (ne_top_of_le_ne_top s.measure_ne_top (measure_mono sdiff_subset))

instance : Bot (FiniteMeasuredSets μ) where
  bot := .ofMeasurableSet ∅ .empty (by simp)

@[simp, norm_cast]
theorem coe_sup (s t : FiniteMeasuredSets μ) :
    ((s ⊔ t : FiniteMeasuredSets μ) : Set α) = (s : Set α) ∪ t :=
  (rfl)

@[simp, norm_cast]
theorem coe_inf (s t : FiniteMeasuredSets μ) :
    ((s ⊓ t : FiniteMeasuredSets μ) : Set α) = (s : Set α) ∩ t :=
  (rfl)

@[simp, norm_cast]
theorem coe_sdiff (s t : FiniteMeasuredSets μ) :
    ((s \ t : FiniteMeasuredSets μ) : Set α) = (s : Set α) \ t :=
  (rfl)

@[simp, norm_cast]
theorem coe_symmDiff (s t : FiniteMeasuredSets μ) :
    ((s ∆ t : FiniteMeasuredSets μ) : Set α) = (s : Set α) ∆ t := by
  rw [symmDiff_def s t, coe_sup, coe_sdiff, coe_sdiff, Set.symmDiff_def]

@[simp, norm_cast]
theorem coe_bot : ((⊥ : FiniteMeasuredSets μ) : Set α) = ∅ :=
  (rfl)

/-- The measurable sets of finite measure form a generalized Boolean algebra under union,
intersection and difference, ordered by inclusion. -/
instance : GeneralizedBooleanAlgebra (FiniteMeasuredSets μ) :=
  SetLike.coe_injective.generalizedBooleanAlgebra _ SetLike.coe_subset_coe SetLike.coe_ssubset_coe
    coe_sup coe_inf coe_bot coe_sdiff

instance [IsFiniteMeasure μ] : Top (FiniteMeasuredSets μ) where
  top := .ofMeasurableSet univ .univ (MeasureTheory.measure_ne_top μ univ)

@[simp, norm_cast]
theorem coe_top [IsFiniteMeasure μ] : ((⊤ : FiniteMeasuredSets μ) : Set α) = univ :=
  (rfl)

/-- For a finite measure, the whole space is the greatest set of finite measure. -/
instance [IsFiniteMeasure μ] : OrderTop (FiniteMeasuredSets μ) where
  le_top s := SetLike.coe_subset_coe.1 <| by rw [coe_top]; exact subset_univ _

/-- For a finite measure, the measurable sets form a Boolean algebra under union, intersection,
difference and complement, ordered by inclusion. -/
instance instBooleanAlgebra [IsFiniteMeasure μ] : BooleanAlgebra (FiniteMeasuredSets μ) :=
  GeneralizedBooleanAlgebra.toBooleanAlgebra

@[simp, norm_cast]
theorem coe_compl [IsFiniteMeasure μ] (s : FiniteMeasuredSets μ) :
    ((sᶜ : FiniteMeasuredSets μ) : Set α) = (s : Set α)ᶜ := by
  rw [← top_sdiff (x := s), coe_sdiff, coe_top, compl_eq_univ_sdiff]

@[simp, norm_cast]
theorem coe_himp [IsFiniteMeasure μ] (s t : FiniteMeasuredSets μ) :
    ((s ⇨ t : FiniteMeasuredSets μ) : Set α) = (s : Set α) ⇨ t := by
  rw [himp_eq (x := s), coe_sup, coe_compl, himp_eq (x := (s : Set α))]

section Mem

variable {s t : FiniteMeasuredSets μ} {x : α}

@[simp]
theorem mem_sup : x ∈ s ⊔ t ↔ x ∈ s ∨ x ∈ t := by
  simp only [← SetLike.mem_coe, coe_sup, mem_union]

@[simp]
theorem mem_inf : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := by
  simp only [← SetLike.mem_coe, coe_inf, mem_inter_iff]

@[simp]
theorem mem_sdiff : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := by
  simp only [← SetLike.mem_coe, coe_sdiff, Set.mem_sdiff]

/-- Membership in a symmetric difference. Like `Set.mem_symmDiff`, this is not a simp lemma. -/
theorem mem_symmDiff : x ∈ s ∆ t ↔ x ∈ s ∧ x ∉ t ∨ x ∈ t ∧ x ∉ s := by
  simp only [← SetLike.mem_coe, coe_symmDiff, Set.mem_symmDiff]

@[simp]
theorem notMem_bot : x ∉ (⊥ : FiniteMeasuredSets μ) := by
  simp only [← SetLike.mem_coe, coe_bot, mem_empty_iff_false, not_false_eq_true]

@[simp]
theorem mem_top [IsFiniteMeasure μ] : x ∈ (⊤ : FiniteMeasuredSets μ) := by
  simp only [← SetLike.mem_coe, coe_top, mem_univ]

@[simp]
theorem mem_compl_iff [IsFiniteMeasure μ] : x ∈ sᶜ ↔ x ∉ s := by
  simp only [← SetLike.mem_coe, coe_compl, Set.mem_compl_iff]

@[simp]
theorem mem_himp_iff [IsFiniteMeasure μ] : x ∈ s ⇨ t ↔ x ∈ s → x ∈ t := by
  simp only [← SetLike.mem_coe, coe_himp, Set.mem_himp_iff]

end Mem

/-- Union is non-expansive in each variable: the extended distance between `s ∪ t` and `s' ∪ t'`
is at most the sum of the extended distances between `s` and `s'` and between `t` and `t'`. -/
theorem edist_sup_sup_le (s t s' t' : FiniteMeasuredSets μ) :
    edist (s ⊔ t) (s' ⊔ t') ≤ edist s s' + edist t t' := by
  simpa only [edist_def, coe_sup, MeasuredSets.edist_def, MeasuredSets.coe_sup, coe_val] using
    MeasuredSets.edist_sup_sup_le s.val t.val s'.val t'.val

/-- Intersection is non-expansive in each variable: the extended distance between `s ∩ t` and
`s' ∩ t'` is at most the sum of the extended distances between `s` and `s'` and between `t` and
`t'`. -/
theorem edist_inf_inf_le (s t s' t' : FiniteMeasuredSets μ) :
    edist (s ⊓ t) (s' ⊓ t') ≤ edist s s' + edist t t' := by
  simpa only [edist_def, coe_inf, MeasuredSets.edist_def, MeasuredSets.coe_inf, coe_val] using
    MeasuredSets.edist_inf_inf_le s.val t.val s'.val t'.val

/-- Difference is non-expansive in each variable: the extended distance between `s \ t` and
`s' \ t'` is at most the sum of the extended distances between `s` and `s'` and between `t` and
`t'`. -/
theorem edist_sdiff_sdiff_le (s t s' t' : FiniteMeasuredSets μ) :
    edist (s \ t) (s' \ t') ≤ edist s s' + edist t t' := by
  simpa only [edist_def, coe_sdiff, MeasuredSets.edist_def, MeasuredSets.coe_sdiff, coe_val] using
    MeasuredSets.edist_sdiff_sdiff_le s.val t.val s'.val t'.val

/-- The measure of a set of finite measure is its extended distance to `⊥`. -/
@[simp]
theorem edist_bot (s : FiniteMeasuredSets μ) : edist s ⊥ = μ s := by
  rw [edist_def, coe_bot, ← bot_eq_empty, symmDiff_bot]

/-- The real measure of a set of finite measure is its distance to `⊥`. -/
@[simp]
theorem dist_bot (s : FiniteMeasuredSets μ) : dist s ⊥ = μ.real s := by
  rw [dist_def, coe_bot, ← bot_eq_empty, symmDiff_bot]

/-- Union and intersection are jointly continuous: they are non-expansive in each variable. -/
instance : TopologicalLattice (FiniteMeasuredSets μ) where
  continuous_sup := (LipschitzWith.uncurry_of_edist_le_add edist_sup_sup_le).continuous
  continuous_inf := (LipschitzWith.uncurry_of_edist_le_add edist_inf_inf_le).continuous

/-- Difference is jointly continuous: it is non-expansive in each variable. -/
theorem continuous_sdiff :
    Continuous fun p : FiniteMeasuredSets μ × FiniteMeasuredSets μ ↦ p.1 \ p.2 :=
  (LipschitzWith.uncurry_of_edist_le_add edist_sdiff_sdiff_le).continuous

/-! ### The separation quotient -/

open SeparationQuotient

/-- Difference descends to the classes of finite-measure sets modulo null sets. -/
noncomputable instance : SDiff (SeparationQuotient (FiniteMeasuredSets μ)) where
  sdiff := lift₂ (fun s t ↦ mk (s \ t)) fun _ _ _ _ hs ht ↦
    mk_eq_mk.2 ((hs.prod ht).map continuous_sdiff)

@[simp]
theorem mk_sdiff (s t : FiniteMeasuredSets μ) :
    (mk (s \ t) : SeparationQuotient (FiniteMeasuredSets μ)) = mk s \ mk t :=
  rfl

@[simp]
theorem mk_symmDiff (s t : FiniteMeasuredSets μ) :
    (mk (s ∆ t) : SeparationQuotient (FiniteMeasuredSets μ)) = mk s ∆ mk t := by
  rw [symmDiff_def s t, mk_sup, mk_sdiff, mk_sdiff, symmDiff_def]

/-- The classes of finite-measure sets modulo null sets form a generalized Boolean algebra under
the operations induced by union, intersection and difference. -/
noncomputable instance instGeneralizedBooleanAlgebraSeparationQuotient :
    GeneralizedBooleanAlgebra (SeparationQuotient (FiniteMeasuredSets μ)) where
  le_sup_inf := surjective_mk.forall₃.2 fun s t u ↦ by
    simpa only [mk_sup, mk_inf] using monotone_mk (le_sup_inf (x := s) (y := t) (z := u))
  sup_inf_sdiff := surjective_mk.forall₂.2 fun s t ↦ by
    simp only [← mk_sup, ← mk_inf, ← mk_sdiff, sup_inf_sdiff]
  inf_inf_sdiff := surjective_mk.forall₂.2 fun s t ↦ by
    simp only [← mk_inf, ← mk_sdiff, inf_inf_sdiff, mk_bot]

/-- For a finite measure, the classes of measurable sets modulo null sets form a Boolean algebra
under the operations induced by union, intersection, difference and complement. -/
noncomputable instance instBooleanAlgebraSeparationQuotient [IsFiniteMeasure μ] :
    BooleanAlgebra (SeparationQuotient (FiniteMeasuredSets μ)) :=
  GeneralizedBooleanAlgebra.toBooleanAlgebra

@[simp]
theorem mk_compl [IsFiniteMeasure μ] (s : FiniteMeasuredSets μ) :
    (mk sᶜ : SeparationQuotient (FiniteMeasuredSets μ)) = (mk s)ᶜ := by
  rw [← top_sdiff (x := s), mk_sdiff, mk_top, top_sdiff]

@[simp]
theorem mk_himp [IsFiniteMeasure μ] (s t : FiniteMeasuredSets μ) :
    (mk (s ⇨ t) : SeparationQuotient (FiniteMeasuredSets μ)) = mk s ⇨ mk t := by
  rw [himp_eq (x := s), mk_sup, mk_compl, himp_eq]

/-- Difference of classes of finite-measure sets is jointly continuous, since it is induced by the
jointly continuous difference of representatives. -/
theorem continuous_sdiff_separationQuotient :
    Continuous fun p : SeparationQuotient (FiniteMeasuredSets μ) ×
      SeparationQuotient (FiniteMeasuredSets μ) ↦ p.1 \ p.2 :=
  continuous_lift₂.2 (continuous_mk.comp continuous_sdiff)

/-- Two measurable sets of finite measure have the same class modulo null sets exactly when they
agree almost everywhere. -/
theorem mk_eq_mk_iff_ae_eq {s t : FiniteMeasuredSets μ} :
    (mk s : SeparationQuotient (FiniteMeasuredSets μ)) = mk t ↔ (s : Set α) =ᵐ[μ] t := by
  rw [mk_eq_mk, inseparable_iff]

/-- The extended distance between two classes of finite-measure sets is the measure `μ (s ∆ t)`
of the symmetric difference of any of their representatives. -/
theorem edist_mk_mk (s t : FiniteMeasuredSets μ) :
    edist (mk s : SeparationQuotient (FiniteMeasuredSets μ)) (mk t) = μ ((s : Set α) ∆ t) :=
  edist_mk s t

/-- The distance between two classes of finite-measure sets is the real measure `μ.real (s ∆ t)`
of the symmetric difference of any of their representatives. -/
theorem dist_mk_mk (s t : FiniteMeasuredSets μ) :
    dist (mk s : SeparationQuotient (FiniteMeasuredSets μ)) (mk t) = μ.real ((s : Set α) ∆ t) :=
  dist_mk s t

/-- The order on the classes of finite-measure sets is inclusion up to a null set. -/
@[simp]
theorem mk_le_mk_iff {s t : FiniteMeasuredSets μ} :
    (mk s : SeparationQuotient (FiniteMeasuredSets μ)) ≤ mk t ↔ (s : Set α) ≤ᵐ[μ] t := by
  rw [← sup_eq_right, ← mk_sup, mk_eq_mk_iff_ae_eq, coe_sup, union_ae_eq_right_iff_ae_subset]

/-- The class of a set of finite measure is `⊥` exactly when the set is null. -/
@[simp]
theorem mk_eq_bot_iff {s : FiniteMeasuredSets μ} :
    (mk s : SeparationQuotient (FiniteMeasuredSets μ)) = ⊥ ↔ μ s = 0 := by
  rw [← mk_bot, mk_eq_mk_iff_ae_eq, coe_bot, ae_eq_empty]

/-- For a finite measure, the class of a set is `⊤` exactly when its complement is null. -/
@[simp]
theorem mk_eq_top_iff [IsFiniteMeasure μ] {s : FiniteMeasuredSets μ} :
    (mk s : SeparationQuotient (FiniteMeasuredSets μ)) = ⊤ ↔ μ (s : Set α)ᶜ = 0 := by
  rw [← mk_top, mk_eq_mk_iff_ae_eq, coe_top, ae_eq_univ]

/-- The measure of a set of finite measure is the extended distance of its class to `⊥`. -/
@[simp]
theorem edist_mk_bot (s : FiniteMeasuredSets μ) :
    edist (mk s : SeparationQuotient (FiniteMeasuredSets μ)) ⊥ = μ s := by
  rw [← mk_bot, edist_mk, edist_bot]

/-- The real measure of a set of finite measure is the distance of its class to `⊥`. -/
@[simp]
theorem dist_mk_bot (s : FiniteMeasuredSets μ) :
    dist (mk s : SeparationQuotient (FiniteMeasuredSets μ)) ⊥ = μ.real s := by
  rw [← mk_bot, dist_mk, dist_bot]

/-- The union of classes modulo null sets is non-expansive in each variable: the distance between
`a ⊔ b` and `a' ⊔ b'` is at most the sum of the distances between `a` and `a'` and between `b` and
`b'`. -/
theorem dist_sup_sup_le : ∀ a b a' b' : SeparationQuotient (FiniteMeasuredSets μ),
    dist (a ⊔ b) (a' ⊔ b') ≤ dist a a' + dist b b' :=
  surjective_mk.forall₂.2 fun s t ↦ surjective_mk.forall₂.2 fun s' t' ↦ by
    simpa only [← mk_sup, dist_edist, edist_mk] using
      ENNReal.toReal_le_add (edist_sup_sup_le s t s' t') (edist_ne_top _ _) (edist_ne_top _ _)

/-- The intersection of classes modulo null sets is non-expansive in each variable: the distance
between `a ⊓ b` and `a' ⊓ b'` is at most the sum of the distances between `a` and `a'` and between
`b` and `b'`. -/
theorem dist_inf_inf_le : ∀ a b a' b' : SeparationQuotient (FiniteMeasuredSets μ),
    dist (a ⊓ b) (a' ⊓ b') ≤ dist a a' + dist b b' :=
  surjective_mk.forall₂.2 fun s t ↦ surjective_mk.forall₂.2 fun s' t' ↦ by
    simpa only [← mk_inf, dist_edist, edist_mk] using
      ENNReal.toReal_le_add (edist_inf_inf_le s t s' t') (edist_ne_top _ _) (edist_ne_top _ _)

/-- The difference of classes modulo null sets is non-expansive in each variable: the distance
between `a \ b` and `a' \ b'` is at most the sum of the distances between `a` and `a'` and between
`b` and `b'`. -/
theorem dist_sdiff_sdiff_le : ∀ a b a' b' : SeparationQuotient (FiniteMeasuredSets μ),
    dist (a \ b) (a' \ b') ≤ dist a a' + dist b b' :=
  surjective_mk.forall₂.2 fun s t ↦ surjective_mk.forall₂.2 fun s' t' ↦ by
    simpa only [← mk_sdiff, dist_edist, edist_mk] using
      ENNReal.toReal_le_add (edist_sdiff_sdiff_le s t s' t') (edist_ne_top _ _) (edist_ne_top _ _)

/-- For a finite measure, complement preserves the distance between classes of sets modulo null
sets. -/
@[simp]
theorem dist_compl_compl [IsFiniteMeasure μ] (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    dist aᶜ bᶜ = dist a b := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  rw [← mk_compl, ← mk_compl, dist_mk_mk, dist_mk_mk, coe_compl, coe_compl, compl_symmDiff_compl]

/-- A measure is separable exactly when the metric space of its finite-measure sets modulo null
sets is separable. -/
theorem separableSpace_separationQuotient_iff :
    SeparableSpace (SeparationQuotient (FiniteMeasuredSets μ)) ↔ IsSeparable μ := by
  rw [← separableSpace_iff]
  exact ⟨fun _ ↦ isOpenMap_mk.separableSpace_of_isInducing isInducing_mk,
    fun _ ↦ isQuotientMap_mk.separableSpace⟩

/-! ### Measure-preserving maps -/

/-- The preimage of a measurable set of finite measure under a measure-preserving map. -/
def preimage {f : α → β} (t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    FiniteMeasuredSets μ :=
  .ofMeasurableSet (f ⁻¹' t) (hf.measurable t.measurableSet)
    ((hf.measure_preimage t.measurableSet.nullMeasurableSet).trans_ne t.measure_ne_top)

@[simp, norm_cast]
theorem coe_preimage {f : α → β} (t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    (t.preimage hf : Set α) = f ⁻¹' t :=
  (rfl)

/-- Pulling back finite-measure sets along a measure-preserving map preserves the extended
distance `μ (s ∆ t)`. -/
theorem isometry_preimage {f : α → β} (hf : MeasurePreserving f μ ν) :
    Isometry fun t : FiniteMeasuredSets ν ↦ t.preimage hf := fun s t ↦ by
  simp only [edist_def, coe_preimage, ← preimage_symmDiff]
  exact hf.measure_preimage (s.measurableSet.symmDiff t.measurableSet).nullMeasurableSet

/-- A measure-preserving map induces an isometry of the metric spaces of finite-measure sets
modulo null sets. -/
theorem isometry_map_preimage {f : α → β} (hf : MeasurePreserving f μ ν) :
    Isometry (SeparationQuotient.map fun t : FiniteMeasuredSets ν ↦ t.preimage hf) :=
  (isometry_preimage hf).separationQuotient_map

@[simp]
theorem map_preimage_mk {f : α → β} (hf : MeasurePreserving f μ ν) (t : FiniteMeasuredSets ν) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) (mk t) =
      mk (t.preimage hf) :=
  map_mk (isometry_preimage hf).uniformContinuous t

/-- Pullback along a measure-preserving map preserves and reflects order on classes of
finite-measure sets modulo null sets. -/
@[simp]
theorem map_preimage_le_iff {f : α → β} (hf : MeasurePreserving f μ ν)
    (a b : SeparationQuotient (FiniteMeasuredSets ν)) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) a ≤
      SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) b ↔ a ≤ b := by
  obtain ⟨a, rfl⟩ := surjective_mk a
  obtain ⟨b, rfl⟩ := surjective_mk b
  rw [map_preimage_mk, map_preimage_mk, mk_le_mk_iff, mk_le_mk_iff, ae_subset,
    ae_subset, coe_preimage, coe_preimage, ← preimage_sdiff,
    hf.measure_preimage (a.measurableSet.diff b.measurableSet).nullMeasurableSet]

/-- Pulling back along the identity fixes every finite-measure set. -/
@[simp]
theorem preimage_id (t : FiniteMeasuredSets μ) : t.preimage (.id μ) = t :=
  (rfl)

/-- Pulling back finite-measure sets reverses composition of measure-preserving maps. -/
theorem preimage_comp {f : α → β} {g : β → γ} (t : FiniteMeasuredSets ρ)
    (hg : MeasurePreserving g ν ρ) (hf : MeasurePreserving f μ ν) :
    t.preimage (hg.comp hf) = (t.preimage hg).preimage hf :=
  (rfl)

/-- Pulling back along the identity fixes every class of finite-measure sets modulo null sets. -/
theorem map_preimage_id :
    SeparationQuotient.map (fun t : FiniteMeasuredSets μ ↦ t.preimage (.id μ)) = id :=
  map_id

/-- Pulling back classes of finite-measure sets modulo null sets reverses composition of
measure-preserving maps. -/
theorem map_preimage_comp {f : α → β} {g : β → γ} (hg : MeasurePreserving g ν ρ)
    (hf : MeasurePreserving f μ ν) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ρ ↦ t.preimage (hg.comp hf)) =
      SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) ∘
        SeparationQuotient.map (fun t : FiniteMeasuredSets ρ ↦ t.preimage hg) :=
  (map_comp (isometry_preimage hg).uniformContinuous
    (isometry_preimage hf).uniformContinuous).symm

/-- Measure-preserving maps that agree almost everywhere induce the same map of finite-measure
sets modulo null sets. -/
theorem map_preimage_congr_ae {f f' : α → β} (hf : MeasurePreserving f μ ν)
    (hf' : MeasurePreserving f' μ ν) (h : f =ᵐ[μ] f') :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) =
      SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf') :=
  funext <| surjective_mk.forall.2 fun t ↦ by
    rw [map_preimage_mk, map_preimage_mk, mk_eq_mk_iff_ae_eq, coe_preimage, coe_preimage]
    exact h.preimage _

/-- If a measure-preserving map is a measurable embedding, every finite-measure set is the
preimage of a finite-measure set. -/
theorem preimage_surjective {f : α → β} (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) :
    Function.Surjective fun t : FiniteMeasuredSets ν ↦ t.preimage hf := fun s ↦ by
  have hpre : f ⁻¹' (f '' s) = s := he.injective.preimage_image _
  have hm : MeasurableSet (f '' s) := he.measurableSet_image.2 s.measurableSet
  refine ⟨.ofMeasurableSet (f '' s) hm ?_, SetLike.coe_injective hpre⟩
  rw [← hf.measure_preimage hm.nullMeasurableSet, hpre]
  exact s.measure_ne_top

/-- The pullback on classes of finite-measure sets is surjective if every finite-measure
measurable set is almost everywhere the preimage of a measurable set. -/
theorem map_preimage_surjective {f : α → β} (hf : MeasurePreserving f μ ν)
    (hsurj : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ t, MeasurableSet t ∧ f ⁻¹' t =ᵐ[μ] s) :
    Function.Surjective (SeparationQuotient.map fun t : FiniteMeasuredSets ν ↦ t.preimage hf) :=
  surjective_mk.forall.2 fun s ↦ by
    obtain ⟨t, ht, hts⟩ := hsurj s s.measurableSet s.measure_ne_top
    have hνt : ν t ≠ ∞ := by
      rw [← hf.measure_preimage ht.nullMeasurableSet, measure_congr hts]
      exact s.measure_ne_top
    refine ⟨mk (.ofMeasurableSet t ht hνt), ?_⟩
    rw [map_preimage_mk, mk_eq_mk_iff_ae_eq, coe_preimage, coe_ofMeasurableSet]
    exact hts

/-- A measure-preserving map whose measurable preimages exhaust the finite-measure measurable
sets modulo null sets induces an isometric equivalence of the corresponding quotients. -/
noncomputable def preimageIsometryEquiv {f : α → β} (hf : MeasurePreserving f μ ν)
    (hsurj : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ t, MeasurableSet t ∧ f ⁻¹' t =ᵐ[μ] s) :
    SeparationQuotient (FiniteMeasuredSets ν) ≃ᵢ SeparationQuotient (FiniteMeasuredSets μ) where
  toEquiv := .ofBijective _ ⟨(isometry_map_preimage hf).injective, map_preimage_surjective hf hsurj⟩
  isometry_toFun := isometry_map_preimage hf

@[simp]
theorem preimageIsometryEquiv_mk {f : α → β} (hf : MeasurePreserving f μ ν)
    (hsurj : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ t, MeasurableSet t ∧ f ⁻¹' t =ᵐ[μ] s)
    (t : FiniteMeasuredSets ν) :
    preimageIsometryEquiv hf hsurj (mk t) = mk (t.preimage hf) :=
  map_preimage_mk hf t

/-- The preimage equivalence preserves and reflects order, hence preserves all existing suprema
and infima of classes, including countable unions and intersections for finite measures. -/
@[simp]
theorem preimageIsometryEquiv_le_iff {f : α → β} (hf : MeasurePreserving f μ ν)
    (hsurj : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ t, MeasurableSet t ∧ f ⁻¹' t =ᵐ[μ] s)
    (a b : SeparationQuotient (FiniteMeasuredSets ν)) :
    preimageIsometryEquiv hf hsurj a ≤ preimageIsometryEquiv hf hsurj b ↔ a ≤ b :=
  map_preimage_le_iff hf a b

/-! ### Restriction of the measure -/

/-- A measurable set of finite `μ`-measure, as a set of finite measure for the restriction of `μ`
to `A`. -/
noncomputable def restrict (s : FiniteMeasuredSets μ) (A : Set α) :
    FiniteMeasuredSets (μ.restrict A) :=
  .ofMeasurableSet s s.measurableSet
    (ne_top_of_le_ne_top s.measure_ne_top (μ.restrict_apply_le A s))

@[simp]
theorem coe_restrict (s : FiniteMeasuredSets μ) (A : Set α) : (s.restrict A : Set α) = s :=
  (rfl)

/-- Restricting the measure decreases the extended distance `μ (s ∆ t)`. -/
theorem lipschitzWith_restrict (A : Set α) :
    LipschitzWith 1 fun s : FiniteMeasuredSets μ ↦ s.restrict A :=
  .of_edist_le fun s t ↦ by
    simpa only [edist_def, coe_restrict] using μ.restrict_apply_le A _

/-- Restricting the measure induces a contraction of the metric spaces of finite-measure sets
modulo null sets. -/
theorem lipschitzWith_map_restrict (A : Set α) :
    LipschitzWith 1 (SeparationQuotient.map fun s : FiniteMeasuredSets μ ↦ s.restrict A) :=
  (lipschitzWith_restrict A).separationQuotient_map

@[simp]
theorem map_restrict_mk (A : Set α) (s : FiniteMeasuredSets μ) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets μ ↦ s.restrict A) (mk s) =
      mk (s.restrict A) :=
  map_mk (lipschitzWith_restrict A).uniformContinuous s

/-- The trace on a measurable set `A` of a measurable set of finite `μ.restrict A`-measure, as a
set of finite `μ`-measure. -/
noncomputable def ofRestrict {A : Set α} (s : FiniteMeasuredSets (μ.restrict A))
    (hA : MeasurableSet A) : FiniteMeasuredSets μ :=
  .ofMeasurableSet ((s : Set α) ∩ A) (s.measurableSet.inter hA)
    ((Measure.restrict_apply s.measurableSet).symm.trans_ne s.measure_ne_top)

@[simp, norm_cast]
theorem coe_ofRestrict {A : Set α} (s : FiniteMeasuredSets (μ.restrict A)) (hA : MeasurableSet A) :
    (s.ofRestrict hA : Set α) = (s : Set α) ∩ A :=
  (rfl)

/-- Intersection with a measurable set `A` preserves the pseudo-distance between finite-measure
sets of `μ.restrict A`, taken to finite-measure sets of `μ`. It need not be injective before
passing to the separation quotient (`TauCeti.FiniteMeasuredSets.isometry_map_ofRestrict`). -/
theorem isometry_ofRestrict {A : Set α} (hA : MeasurableSet A) :
    Isometry fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA := fun s t ↦ by
  rw [edist_def, edist_def, coe_ofRestrict, coe_ofRestrict, ← inter_symmDiff_distrib_right,
    Measure.restrict_apply (s.measurableSet.symmDiff t.measurableSet)]

/-- Intersection with a measurable set `A` induces an isometric embedding of the finite-measure
sets of `μ.restrict A` modulo null sets into those of `μ`. -/
theorem isometry_map_ofRestrict {A : Set α} (hA : MeasurableSet A) :
    Isometry
      (SeparationQuotient.map fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) :=
  (isometry_ofRestrict hA).separationQuotient_map

@[simp]
theorem map_ofRestrict_mk {A : Set α} (hA : MeasurableSet A)
    (s : FiniteMeasuredSets (μ.restrict A)) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) (mk s) =
      mk (s.ofRestrict hA) :=
  map_mk (isometry_ofRestrict hA).uniformContinuous s

/-! ### Completion of the measure -/

/-- A measurable set of finite `μ`-measure, as a set of finite measure for the completion of
`μ`. -/
def toCompletion (s : FiniteMeasuredSets μ) : FiniteMeasuredSets μ.completion :=
  ⟨s.val.toCompletion, by
    rw [MeasuredSets.coe_toCompletion, Measure.completion_apply]
    exact s.measure_ne_top⟩

@[simp]
theorem coe_toCompletion (s : FiniteMeasuredSets μ) :
    (s.toCompletion : Set (NullMeasurableSpace α μ)) = (s : Set α) :=
  s.val.coe_toCompletion

theorem isometry_toCompletion : Isometry (toCompletion (μ := μ)) := fun s t ↦
  MeasuredSets.isometry_toCompletion s.val t.val

/-- A measurable set of finite measure is inseparable from a null-measurable one exactly when the
two sets agree almost everywhere. -/
theorem inseparable_toCompletion_iff (s : FiniteMeasuredSets μ)
    (t : FiniteMeasuredSets μ.completion) :
    Inseparable s.toCompletion t ↔ (s : Set α) =ᵐ[μ] (t : Set (NullMeasurableSpace α μ)) := by
  rw [inseparable_iff, coe_toCompletion, Measure.ae_completion]
  rfl

/-- The inclusion of measurable sets into null-measurable sets induces an isometry of the metric
spaces of finite-measure sets modulo null sets. -/
theorem isometry_map_toCompletion :
    Isometry (SeparationQuotient.map (toCompletion (μ := μ))) :=
  isometry_toCompletion.separationQuotient_map

/-- Every null-measurable set of finite measure agrees almost everywhere with a measurable one. -/
theorem surjective_map_toCompletion :
    Function.Surjective (SeparationQuotient.map (toCompletion (μ := μ))) :=
  surjective_mk.forall.2 fun t ↦ by
    obtain ⟨s, hs⟩ := MeasuredSets.surjective_map_toCompletion (mk t.val)
    obtain ⟨s, rfl⟩ := surjective_mk s
    rw [map_mk MeasuredSets.isometry_toCompletion.uniformContinuous, mk_eq_mk,
      MeasuredSets.inseparable_toCompletion_iff] at hs
    let s' : FiniteMeasuredSets μ := ⟨s, (measure_congr hs).trans_ne t.measure_ne_top⟩
    exact ⟨mk s', (map_mk isometry_toCompletion.uniformContinuous s').trans
      (mk_eq_mk.2 ((inseparable_toCompletion_iff s' t).2 hs))⟩

/-- Completing the measure does not change the metric space of finite-measure sets modulo null
sets: the inclusion of measurable sets into null-measurable sets induces an isometric
equivalence. -/
noncomputable def completionIsometryEquiv (μ : Measure α) :
    SeparationQuotient (FiniteMeasuredSets μ) ≃ᵢ
      SeparationQuotient (FiniteMeasuredSets μ.completion) where
  toEquiv := .ofBijective _ ⟨isometry_map_toCompletion.injective, surjective_map_toCompletion⟩
  isometry_toFun := isometry_map_toCompletion

@[simp]
theorem completionIsometryEquiv_mk (s : FiniteMeasuredSets μ) :
    completionIsometryEquiv μ (mk s) = mk s.toCompletion :=
  map_mk isometry_toCompletion.uniformContinuous s

/-- The inverse of the completion equivalence sends the class of a null-measurable set of finite
measure to the class of any measurable set agreeing with it almost everywhere. -/
theorem completionIsometryEquiv_symm_mk (s : FiniteMeasuredSets μ.completion)
    (t : FiniteMeasuredSets μ) (hst : (s : Set (NullMeasurableSpace α μ)) =ᵐ[μ] (t : Set α)) :
    (completionIsometryEquiv μ).symm (mk s) = mk t := by
  rw [IsometryEquiv.symm_apply_eq, eq_comm, completionIsometryEquiv_mk, mk_eq_mk,
    inseparable_toCompletion_iff]
  exact hst.symm

end FiniteMeasuredSets

end TauCeti
