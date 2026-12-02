/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Topology.Algebra.SeparationQuotient.Lattice
import TauCeti.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The metric space of finite-measure sets modulo null sets

For an arbitrary measure `μ`, the measurable sets of finite measure carry the extended
pseudo-distance `μ (s ∆ t)`. They form the type `TauCeti.FiniteMeasuredSets μ`, the finite-measure
part of Mathlib's `MeasureTheory.MeasuredSets μ`. On it the extended distance of
`MeasuredSets μ` is finite, so it is turned into the real pseudo-distance `μ.real (s ∆ t)`. Two
sets are at distance zero exactly when they agree almost everywhere
(`TauCeti.FiniteMeasuredSets.inseparable_iff`), so the topological separation quotient
`SeparationQuotient (FiniteMeasuredSets μ)` is the metric space of finite-measure sets modulo null
sets (`TauCeti.FiniteMeasuredSets.mk_eq_mk_iff_ae_eq`). The distance of two classes is the real
measure `μ.real (s ∆ t)` of the symmetric difference of any representatives
(`TauCeti.FiniteMeasuredSets.dist_mk_mk`), and their extended distance is `μ (s ∆ t)`
(`TauCeti.FiniteMeasuredSets.edist_mk_mk`). For a finite measure this is the measure algebra of
`μ` with its usual metric. For an arbitrary measure only the sets of finite measure appear; these
are closed under union, intersection and difference, but not under complement.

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
`TauCeti.FiniteMeasuredSets.dist_mk_bot`).

Separability of this metric space is separability of the measure
(`TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff`). This is the condition on the
measure in the separability criterion for Bochner spaces: for `1 ≤ p < ∞` and nontrivial
`Lᵖ(μ; E)`, the space `Lᵖ(μ; E)` is separable exactly when `μ` is separable and the coefficient
space `E` is separable.

## Main declarations

* `TauCeti.FiniteMeasuredSets μ`: the measurable sets of finite `μ`-measure, with the
  pseudo-distance `μ.real (s ∆ t)`.
* `TauCeti.FiniteMeasuredSets.mk_eq_mk_iff_ae_eq`: two sets have the same class in the separation
  quotient exactly when they agree almost everywhere.
* `TauCeti.FiniteMeasuredSets.dist_mk_mk`: the distance of two classes is the measure of the
  symmetric difference of representatives.
* `TauCeti.FiniteMeasuredSets.instGeneralizedBooleanAlgebraSeparationQuotient`: the classes form a
  generalized Boolean algebra.
* `TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff`: the quotient is separable
  exactly when `μ` is separable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.2.27 and Proposition 1.2.29.
* P. R. Halmos, *Measure Theory*, Springer, 1974, Chapter VIII (measure rings).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal symmDiff

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The measurable sets of finite `μ`-measure. It carries the pseudo-distance `μ.real (s ∆ t)`
(`TauCeti.FiniteMeasuredSets.dist_def`), the restriction of the extended distance of
`MeasureTheory.MeasuredSets μ`, and the set operations `∪`, `∩` and `\` as `⊔`, `⊓` and `\`. -/
@[expose] def FiniteMeasuredSets (μ : Measure α) : Type _ := {s : MeasuredSets μ // μ s ≠ ∞}

namespace FiniteMeasuredSets

instance : SetLike (FiniteMeasuredSets μ) α where
  coe s := (s.val : Set α)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- A measurable set of finite measure, as an element of `FiniteMeasuredSets μ`. -/
def ofMeasurableSet (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : FiniteMeasuredSets μ :=
  ⟨⟨s, hs⟩, hμs⟩

@[simp]
theorem coe_ofMeasurableSet (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    (FiniteMeasuredSets.ofMeasurableSet s hs hμs : Set α) = s :=
  (rfl)

/-- The order of inclusion. -/
instance : PartialOrder (FiniteMeasuredSets μ) :=
  .ofSetLike _

@[ext]
theorem ext {s t : FiniteMeasuredSets μ} (h : (s : Set α) = t) : s = t :=
  SetLike.coe_injective h

theorem measurableSet (s : FiniteMeasuredSets μ) : MeasurableSet (s : Set α) :=
  s.val.property

theorem measure_ne_top (s : FiniteMeasuredSets μ) : μ s ≠ ∞ :=
  s.property

/-- The pseudo-distance `μ.real (s ∆ t)`. Its extended distance is that of the subtype of
`MeasureTheory.MeasuredSets μ`, which is finite on sets of finite measure. -/
noncomputable instance : PseudoMetricSpace (FiniteMeasuredSets μ) :=
  letI : PseudoEMetricSpace (FiniteMeasuredSets μ) :=
    inferInstanceAs (PseudoEMetricSpace {s : MeasuredSets μ // μ s ≠ ∞})
  PseudoEMetricSpace.toPseudoMetricSpaceOfDist (fun s t ↦ μ.real ((s : Set α) ∆ t))
    (fun _ _ ↦ measureReal_nonneg) fun s t ↦
      (ofReal_measureReal (measure_symmDiff_ne_top s.measure_ne_top t.measure_ne_top)).symm

theorem edist_def (s t : FiniteMeasuredSets μ) : edist s t = μ ((s : Set α) ∆ t) :=
  rfl

theorem dist_def (s t : FiniteMeasuredSets μ) : dist s t = μ.real ((s : Set α) ∆ t) :=
  rfl

/-- Two measurable sets of finite measure are inseparable exactly when they agree almost
everywhere. -/
@[simp]
theorem inseparable_iff {s t : FiniteMeasuredSets μ} :
    Inseparable s t ↔ (s : Set α) =ᵐ[μ] t := by
  rw [EMetric.inseparable_iff, edist_def, measure_symmDiff_eq_zero_iff]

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
theorem coe_bot : ((⊥ : FiniteMeasuredSets μ) : Set α) = ∅ :=
  (rfl)

/-- The measurable sets of finite measure form a generalized Boolean algebra under union,
intersection and difference, ordered by inclusion. -/
instance : GeneralizedBooleanAlgebra (FiniteMeasuredSets μ) :=
  SetLike.coe_injective.generalizedBooleanAlgebra _ SetLike.coe_subset_coe SetLike.coe_ssubset_coe
    coe_sup coe_inf coe_bot coe_sdiff

/-- Union is non-expansive in each variable: the extended distance between `s ∪ t` and `s' ∪ t'`
is at most the sum of the extended distances between `s` and `s'` and between `t` and `t'`. -/
theorem edist_sup_sup_le (s t s' t' : FiniteMeasuredSets μ) :
    edist (s ⊔ t) (s' ⊔ t') ≤ edist s s' + edist t t' := by
  simp only [edist_def, coe_sup]
  exact (measure_mono union_symmDiff_union_subset).trans (measure_union_le _ _)

/-- Intersection is non-expansive in each variable: the extended distance between `s ∩ t` and
`s' ∩ t'` is at most the sum of the extended distances between `s` and `s'` and between `t` and
`t'`. -/
theorem edist_inf_inf_le (s t s' t' : FiniteMeasuredSets μ) :
    edist (s ⊓ t) (s' ⊓ t') ≤ edist s s' + edist t t' := by
  simp only [edist_def, coe_inf]
  exact (measure_mono fun x ↦ by simp only [mem_symmDiff, mem_inter_iff, mem_union]; tauto).trans
    (measure_union_le _ _)

/-- Difference is non-expansive in each variable: the extended distance between `s \ t` and
`s' \ t'` is at most the sum of the extended distances between `s` and `s'` and between `t` and
`t'`. -/
theorem edist_sdiff_sdiff_le (s t s' t' : FiniteMeasuredSets μ) :
    edist (s \ t) (s' \ t') ≤ edist s s' + edist t t' := by
  simp only [edist_def, coe_sdiff]
  exact (measure_mono fun x ↦ by simp only [mem_symmDiff, mem_sdiff, mem_union]; tauto).trans
    (measure_union_le _ _)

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

/-- A measure is separable exactly when the metric space of its finite-measure sets modulo null
sets is separable. -/
theorem separableSpace_separationQuotient_iff :
    SeparableSpace (SeparationQuotient (FiniteMeasuredSets μ)) ↔ IsSeparable μ := by
  rw [← separableSpace_iff]
  exact ⟨fun _ ↦ isOpenMap_mk.separableSpace_of_isInducing isInducing_mk,
    fun _ ↦ isQuotientMap_mk.separableSpace⟩

end FiniteMeasuredSets

end TauCeti
