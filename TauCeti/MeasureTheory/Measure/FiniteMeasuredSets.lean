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
import TauCeti.MeasureTheory.Measure.SeparableMeasure

/-!
# The metric space of finite-measure sets modulo null sets

For an arbitrary measure `μ`, the measurable sets of finite measure carry the extended
pseudo-distance `μ (s ∆ t)`. They form the type `TauCeti.FiniteMeasuredSets μ`, the finite-measure
part of Mathlib's `MeasureTheory.MeasuredSets μ`, on which the extended distance of
`MeasuredSets μ` is finite and is therefore turned into the real pseudo-distance
`μ.real (s ∆ t)`. Two sets are at distance zero
exactly when they agree almost everywhere (`TauCeti.FiniteMeasuredSets.inseparable_iff`), so the
topological separation quotient `SeparationQuotient (FiniteMeasuredSets μ)` is the metric space of
finite-measure sets modulo null sets (`TauCeti.FiniteMeasuredSets.mk_eq_mk_iff_ae_eq`). The
distance of two classes is the real measure `μ.real (s ∆ t)` of the symmetric difference of any
representatives (`TauCeti.FiniteMeasuredSets.dist_mk_mk`), and their extended distance is
`μ (s ∆ t)` (`TauCeti.FiniteMeasuredSets.edist_mk_mk`). For a finite measure this is the
measure algebra of `μ` with its usual metric; for an arbitrary measure only the sets of finite
measure appear, and these are closed under union, intersection and difference but not under
complement.

The set operations make `FiniteMeasuredSets μ` a generalized Boolean algebra. Each of union,
intersection and difference changes by at most the sum of the changes in its two arguments. On
representatives this is a bound on extended distances, for instance
`μ ((s ∪ t) ∆ (s' ∪ t')) ≤ μ (s ∆ s') + μ (t ∆ t')` (`TauCeti.FiniteMeasuredSets.edist_sup_sup_le`,
`TauCeti.FiniteMeasuredSets.edist_inf_inf_le`, `TauCeti.FiniteMeasuredSets.edist_sdiff_sdiff_le`).
So the operations are jointly continuous and descend to the separation quotient. The quotient is
again a generalized Boolean algebra
(`TauCeti.FiniteMeasuredSets.instGeneralizedBooleanAlgebraSeparationQuotient`), ordered by
inclusion up to null sets (`TauCeti.FiniteMeasuredSets.mk_le_mk_iff`). On classes the same bounds
hold for the real distance (`TauCeti.FiniteMeasuredSets.dist_sup_sup_le`,
`TauCeti.FiniteMeasuredSets.dist_inf_inf_le`, `TauCeti.FiniteMeasuredSets.dist_sdiff_sdiff_le`),
and the lattice operations are continuous. The real measure `μ.real s` of a set is the distance of
its class to `⊥` (`TauCeti.FiniteMeasuredSets.dist_mk_bot`), and its measure `μ s` is the extended
distance of the set to `⊥` (`TauCeti.FiniteMeasuredSets.edist_bot`).

Separability of this metric space is separability of the measure
(`TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff`). This is the condition on the
measure in the separability criterion for the Bochner spaces: for `1 ≤ p < ∞` and nontrivial
`Lᵖ(μ; E)`, the space `Lᵖ(μ; E)` is separable exactly when `μ` is separable and the coefficient
space `E` is separable.

The quotient is natural in the measure space:

* A measure-preserving map `f` pulls finite-measure sets back to finite-measure sets
  (`TauCeti.FiniteMeasuredSets.preimage`); this preserves the set operations and the distance
  (`TauCeti.FiniteMeasuredSets.isometry_preimage`), so it induces an isometry of the quotients
  (`TauCeti.FiniteMeasuredSets.isometry_map_preimage`).
* Restriction of the measure to a set `A` is a contraction
  (`TauCeti.FiniteMeasuredSets.restrict`, `TauCeti.FiniteMeasuredSets.lipschitzWith_restrict`), and
  so is the induced map of the quotients
  (`TauCeti.FiniteMeasuredSets.lipschitzWith_map_restrict`); for
  measurable `A`, intersection with `A` embeds the quotient for `μ.restrict A` isometrically into
  the quotient for `μ` (`TauCeti.FiniteMeasuredSets.ofRestrict`,
  `TauCeti.FiniteMeasuredSets.isometry_map_ofRestrict`).
* Completing the measure does not change the quotient: the inclusion of measurable sets into
  null-measurable sets induces an isometric equivalence
  `TauCeti.FiniteMeasuredSets.completionIsometryEquiv μ` with the quotient for `μ.completion`.

Each of these maps preserves the lattice operations of the quotients. This follows from the
corresponding laws on representatives, since a uniformly continuous map of finite-measure sets
preserving union, intersection, difference or `∅` induces a map of the quotients preserving the
same operation (`TauCeti.FiniteMeasuredSets.map_sup`, `TauCeti.FiniteMeasuredSets.map_inf`,
`TauCeti.FiniteMeasuredSets.map_sdiff`, `TauCeti.FiniteMeasuredSets.map_bot`).

## Main declarations

* `TauCeti.FiniteMeasuredSets μ`: the measurable sets of finite `μ`-measure, with the
  pseudo-distance `μ.real (s ∆ t)`.
* `TauCeti.FiniteMeasuredSets.mk_eq_mk_iff_ae_eq`: two sets have the same class in the separation
  quotient exactly when they agree almost everywhere.
* `TauCeti.FiniteMeasuredSets.completionIsometryEquiv`: the isometric equivalence with the quotient
  for the completed measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.2.27 and Proposition 1.2.29.
* P. R. Halmos, *Measure Theory*, Springer, 1974, Chapter VIII (measure rings).
-/

public section

open MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal symmDiff

namespace TauCeti

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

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
theorem inseparable_iff {s t : FiniteMeasuredSets μ} :
    Inseparable s t ↔ (s : Set α) =ᵐ[μ] t := by
  rw [EMetric.inseparable_iff, edist_def, measure_symmDiff_eq_zero_iff]

/-- A measure `μ` is separable exactly when its measurable sets of finite measure, with the
pseudo-distance `μ(s ∆ t)`, form a separable space. -/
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

@[simp]
theorem edist_bot (s : FiniteMeasuredSets μ) : edist s ⊥ = μ s := by
  rw [edist_def, coe_bot, ← bot_eq_empty, symmDiff_bot]

/-- Union and intersection are jointly continuous: they are non-expansive in each variable. -/
instance : TopologicalLattice (FiniteMeasuredSets μ) where
  continuous_sup := (LipschitzWith.uncurry (f := fun s t : FiniteMeasuredSets μ ↦ s ⊔ t)
    (fun t ↦ .of_edist_le fun s s' ↦ by simpa using edist_sup_sup_le s t s' t)
    (fun s ↦ .of_edist_le fun t t' ↦ by simpa using edist_sup_sup_le s t s t')).continuous
  continuous_inf := (LipschitzWith.uncurry (f := fun s t : FiniteMeasuredSets μ ↦ s ⊓ t)
    (fun t ↦ .of_edist_le fun s s' ↦ by simpa using edist_inf_inf_le s t s' t)
    (fun s ↦ .of_edist_le fun t t' ↦ by simpa using edist_inf_inf_le s t s t')).continuous

/-- Difference is jointly continuous: it is non-expansive in each variable. -/
theorem continuous_sdiff :
    Continuous fun p : FiniteMeasuredSets μ × FiniteMeasuredSets μ ↦ p.1 \ p.2 :=
  (LipschitzWith.uncurry (f := fun s t : FiniteMeasuredSets μ ↦ s \ t)
    (fun t ↦ .of_edist_le fun s s' ↦ by simpa using edist_sdiff_sdiff_le s t s' t)
    (fun s ↦ .of_edist_le fun t t' ↦ by simpa using edist_sdiff_sdiff_le s t s t')).continuous

/-! ### The separation quotient -/

open SeparationQuotient

/-- Union descends to the classes of finite-measure sets modulo null sets. -/
noncomputable instance : Max (SeparationQuotient (FiniteMeasuredSets μ)) where
  max := lift₂ (fun s t ↦ mk (s ⊔ t)) fun _ _ _ _ hs ht ↦
    mk_eq_mk.2 ((hs.prod ht).map continuous_sup)

/-- Intersection descends to the classes of finite-measure sets modulo null sets. -/
noncomputable instance : Min (SeparationQuotient (FiniteMeasuredSets μ)) where
  min := lift₂ (fun s t ↦ mk (s ⊓ t)) fun _ _ _ _ hs ht ↦
    mk_eq_mk.2 ((hs.prod ht).map continuous_inf)

/-- Difference descends to the classes of finite-measure sets modulo null sets. -/
noncomputable instance : SDiff (SeparationQuotient (FiniteMeasuredSets μ)) where
  sdiff := lift₂ (fun s t ↦ mk (s \ t)) fun _ _ _ _ hs ht ↦
    mk_eq_mk.2 ((hs.prod ht).map continuous_sdiff)

noncomputable instance : Bot (SeparationQuotient (FiniteMeasuredSets μ)) where
  bot := mk ⊥

@[simp]
theorem mk_sup (s t : FiniteMeasuredSets μ) :
    (mk (s ⊔ t) : SeparationQuotient (FiniteMeasuredSets μ)) = mk s ⊔ mk t :=
  rfl

@[simp]
theorem mk_inf (s t : FiniteMeasuredSets μ) :
    (mk (s ⊓ t) : SeparationQuotient (FiniteMeasuredSets μ)) = mk s ⊓ mk t :=
  rfl

@[simp]
theorem mk_sdiff (s t : FiniteMeasuredSets μ) :
    (mk (s \ t) : SeparationQuotient (FiniteMeasuredSets μ)) = mk s \ mk t :=
  rfl

@[simp]
theorem mk_bot : (mk ⊥ : SeparationQuotient (FiniteMeasuredSets μ)) = ⊥ :=
  rfl

/-- The classes of finite-measure sets modulo null sets form a lattice under the operations
induced by union and intersection. -/
noncomputable instance : Lattice (SeparationQuotient (FiniteMeasuredSets μ)) :=
  Lattice.mk'
    (surjective_mk.forall₂.2 fun s t ↦ by simp only [← mk_sup, sup_comm])
    (surjective_mk.forall₃.2 fun s t u ↦ by simp only [← mk_sup, sup_assoc])
    (surjective_mk.forall₂.2 fun s t ↦ by simp only [← mk_inf, inf_comm])
    (surjective_mk.forall₃.2 fun s t u ↦ by simp only [← mk_inf, inf_assoc])
    (surjective_mk.forall₂.2 fun s t ↦ by simp only [← mk_sup, ← mk_inf, sup_inf_self])
    (surjective_mk.forall₂.2 fun s t ↦ by simp only [← mk_sup, ← mk_inf, inf_sup_self])

theorem mk_le_mk_of_le {s t : FiniteMeasuredSets μ} (h : s ≤ t) :
    (mk s : SeparationQuotient (FiniteMeasuredSets μ)) ≤ mk t := by
  rw [← sup_eq_right, ← mk_sup, sup_eq_right.2 h]

/-- The classes of finite-measure sets modulo null sets form a generalized Boolean algebra under
the operations induced by union, intersection and difference. -/
noncomputable instance instGeneralizedBooleanAlgebraSeparationQuotient :
    GeneralizedBooleanAlgebra (SeparationQuotient (FiniteMeasuredSets μ)) where
  le_sup_inf := surjective_mk.forall₃.2 fun s t u ↦ by
    simpa only [mk_sup, mk_inf] using mk_le_mk_of_le (le_sup_inf (x := s) (y := t) (z := u))
  sup_inf_sdiff := surjective_mk.forall₂.2 fun s t ↦ by
    simp only [← mk_sup, ← mk_inf, ← mk_sdiff, sup_inf_sdiff]
  inf_inf_sdiff := surjective_mk.forall₂.2 fun s t ↦ by
    simp only [← mk_inf, ← mk_sdiff, inf_inf_sdiff, mk_bot]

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

/-- The real measure `μ.real s` of a set of finite measure is the distance of its class to `⊥`. -/
@[simp]
theorem dist_mk_bot (s : FiniteMeasuredSets μ) :
    dist (mk s : SeparationQuotient (FiniteMeasuredSets μ)) ⊥ = μ.real s := by
  rw [← mk_bot, dist_mk_mk, coe_bot, ← bot_eq_empty, symmDiff_bot]

/-- A binary operation on classes that is induced by an operation on representatives satisfying
`edist (op s t) (op s' t') ≤ edist s s' + edist t t'` satisfies the same bound for the real
distance of classes. -/
private theorem dist_op_op_le
    {op : FiniteMeasuredSets μ → FiniteMeasuredSets μ → FiniteMeasuredSets μ}
    {op' : SeparationQuotient (FiniteMeasuredSets μ) → SeparationQuotient (FiniteMeasuredSets μ) →
      SeparationQuotient (FiniteMeasuredSets μ)}
    (hop : ∀ s t, op' (mk s) (mk t) = mk (op s t))
    (h : ∀ s t s' t', edist (op s t) (op s' t') ≤ edist s s' + edist t t')
    (a b a' b' : SeparationQuotient (FiniteMeasuredSets μ)) :
    dist (op' a b) (op' a' b') ≤ dist a a' + dist b b' := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  obtain ⟨s', rfl⟩ := surjective_mk a'
  obtain ⟨t', rfl⟩ := surjective_mk b'
  simp only [hop, dist_edist, edist_mk]
  exact ENNReal.toReal_le_add (h s t s' t') (edist_ne_top _ _) (edist_ne_top _ _)

/-- The union of classes modulo null sets is non-expansive in each variable: the distance between
`a ⊔ b` and `a' ⊔ b'` is at most the sum of the distances between `a` and `a'` and between `b` and
`b'`. -/
theorem dist_sup_sup_le (a b a' b' : SeparationQuotient (FiniteMeasuredSets μ)) :
    dist (a ⊔ b) (a' ⊔ b') ≤ dist a a' + dist b b' :=
  dist_op_op_le (fun _ _ ↦ rfl) edist_sup_sup_le a b a' b'

/-- The intersection of classes modulo null sets is non-expansive in each variable: the distance
between `a ⊓ b` and `a' ⊓ b'` is at most the sum of the distances between `a` and `a'` and between
`b` and `b'`. -/
theorem dist_inf_inf_le (a b a' b' : SeparationQuotient (FiniteMeasuredSets μ)) :
    dist (a ⊓ b) (a' ⊓ b') ≤ dist a a' + dist b b' :=
  dist_op_op_le (fun _ _ ↦ rfl) edist_inf_inf_le a b a' b'

/-- The difference of classes modulo null sets is non-expansive in each variable: the distance
between `a \ b` and `a' \ b'` is at most the sum of the distances between `a` and `a'` and between
`b` and `b'`. -/
theorem dist_sdiff_sdiff_le (a b a' b' : SeparationQuotient (FiniteMeasuredSets μ)) :
    dist (a \ b) (a' \ b') ≤ dist a a' + dist b b' :=
  dist_op_op_le (fun _ _ ↦ rfl) edist_sdiff_sdiff_le a b a' b'

/-- Union and intersection of classes of finite-measure sets are jointly continuous. -/
instance : TopologicalLattice (SeparationQuotient (FiniteMeasuredSets μ)) where
  continuous_sup := (LipschitzWith.uncurry (f := fun a b : SeparationQuotient _ ↦ a ⊔ b)
    (fun b ↦ .of_dist_le_mul (K := 1) fun a a' ↦ by
      simpa using dist_sup_sup_le a b a' b)
    (fun a ↦ .of_dist_le_mul (K := 1) fun b b' ↦ by
      simpa using dist_sup_sup_le a b a b')).continuous
  continuous_inf := (LipschitzWith.uncurry (f := fun a b : SeparationQuotient _ ↦ a ⊓ b)
    (fun b ↦ .of_dist_le_mul (K := 1) fun a a' ↦ by
      simpa using dist_inf_inf_le a b a' b)
    (fun a ↦ .of_dist_le_mul (K := 1) fun b b' ↦ by
      simpa using dist_inf_inf_le a b a b')).continuous

/-- A measure is separable exactly when the metric space of its finite-measure sets modulo null
sets is separable. -/
theorem separableSpace_separationQuotient_iff :
    SeparableSpace (SeparationQuotient (FiniteMeasuredSets μ)) ↔ IsSeparable μ := by
  rw [← separableSpace_iff]
  exact ⟨fun _ ↦ isOpenMap_mk.separableSpace_of_isInducing isInducing_mk,
    fun _ ↦ isQuotientMap_mk.separableSpace⟩

/-! ### Induced maps of the quotients -/

/-- An isometry of pseudo-extended metric spaces induces an isometry of their separation
quotients. -/
private theorem isometry_separationQuotientMap {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    Isometry (SeparationQuotient.map f) :=
  surjective_mk.forall₂.2 fun s t ↦ by
    simp only [map_mk hf.uniformContinuous, edist_mk, hf.edist_eq]

/-- A uniformly continuous map of finite-measure sets that preserves union induces a map of the
classes modulo null sets that preserves union. -/
protected theorem map_sup {f : FiniteMeasuredSets μ → FiniteMeasuredSets ν}
    (hf : UniformContinuous f)
    (h : ∀ s t, f (s ⊔ t) = f s ⊔ f t) (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    SeparationQuotient.map f (a ⊔ b) = SeparationQuotient.map f a ⊔ SeparationQuotient.map f b := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  simp only [← mk_sup, map_mk hf, h]

/-- A uniformly continuous map of finite-measure sets that preserves intersection induces a map of
the classes modulo null sets that preserves intersection. -/
protected theorem map_inf {f : FiniteMeasuredSets μ → FiniteMeasuredSets ν}
    (hf : UniformContinuous f)
    (h : ∀ s t, f (s ⊓ t) = f s ⊓ f t) (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    SeparationQuotient.map f (a ⊓ b) = SeparationQuotient.map f a ⊓ SeparationQuotient.map f b := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  simp only [← mk_inf, map_mk hf, h]

/-- A uniformly continuous map of finite-measure sets that preserves difference induces a map of
the classes modulo null sets that preserves difference. -/
protected theorem map_sdiff {f : FiniteMeasuredSets μ → FiniteMeasuredSets ν}
    (hf : UniformContinuous f)
    (h : ∀ s t, f (s \ t) = f s \ f t) (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    SeparationQuotient.map f (a \ b) = SeparationQuotient.map f a \ SeparationQuotient.map f b := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  simp only [← mk_sdiff, map_mk hf, h]

/-- A uniformly continuous map of finite-measure sets that sends `∅` to `∅` induces a map of the
classes modulo null sets that sends `⊥` to `⊥`. -/
protected theorem map_bot {f : FiniteMeasuredSets μ → FiniteMeasuredSets ν}
    (hf : UniformContinuous f)
    (h : f ⊥ = ⊥) : SeparationQuotient.map f ⊥ = ⊥ := by
  rw [← mk_bot, map_mk hf, h, mk_bot]

/-! ### Measure-preserving maps -/

/-- The preimage of a measurable set of finite measure under a measure-preserving map. -/
def preimage {f : α → β} (t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    FiniteMeasuredSets μ :=
  .ofMeasurableSet (f ⁻¹' t) (hf.measurable t.measurableSet)
    ((hf.measure_preimage t.measurableSet.nullMeasurableSet).trans_ne t.measure_ne_top)

@[simp]
theorem coe_preimage {f : α → β} (t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    (t.preimage hf : Set α) = f ⁻¹' t :=
  (rfl)

@[simp]
theorem preimage_sup {f : α → β} (s t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    (s ⊔ t).preimage hf = s.preimage hf ⊔ t.preimage hf :=
  ext (by simp)

@[simp]
theorem preimage_inf {f : α → β} (s t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    (s ⊓ t).preimage hf = s.preimage hf ⊓ t.preimage hf :=
  ext (by simp)

@[simp]
theorem preimage_sdiff {f : α → β} (s t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    (s \ t).preimage hf = s.preimage hf \ t.preimage hf :=
  ext (by simp)

@[simp]
theorem preimage_bot {f : α → β} (hf : MeasurePreserving f μ ν) :
    (⊥ : FiniteMeasuredSets ν).preimage hf = ⊥ :=
  ext (by simp)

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
  isometry_separationQuotientMap (isometry_preimage hf)

@[simp]
theorem map_preimage_mk {f : α → β} (hf : MeasurePreserving f μ ν) (t : FiniteMeasuredSets ν) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) (mk t) =
      mk (t.preimage hf) :=
  map_mk (isometry_preimage hf).uniformContinuous t

@[simp]
theorem map_preimage_sup {f : α → β} (hf : MeasurePreserving f μ ν)
    (a b : SeparationQuotient (FiniteMeasuredSets ν)) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) (a ⊔ b) =
      SeparationQuotient.map (fun t ↦ t.preimage hf) a ⊔
        SeparationQuotient.map (fun t ↦ t.preimage hf) b :=
  FiniteMeasuredSets.map_sup (isometry_preimage hf).uniformContinuous (preimage_sup · · hf) a b

@[simp]
theorem map_preimage_inf {f : α → β} (hf : MeasurePreserving f μ ν)
    (a b : SeparationQuotient (FiniteMeasuredSets ν)) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) (a ⊓ b) =
      SeparationQuotient.map (fun t ↦ t.preimage hf) a ⊓
        SeparationQuotient.map (fun t ↦ t.preimage hf) b :=
  FiniteMeasuredSets.map_inf (isometry_preimage hf).uniformContinuous (preimage_inf · · hf) a b

@[simp]
theorem map_preimage_sdiff {f : α → β} (hf : MeasurePreserving f μ ν)
    (a b : SeparationQuotient (FiniteMeasuredSets ν)) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) (a \ b) =
      SeparationQuotient.map (fun t ↦ t.preimage hf) a \
        SeparationQuotient.map (fun t ↦ t.preimage hf) b :=
  FiniteMeasuredSets.map_sdiff (isometry_preimage hf).uniformContinuous (preimage_sdiff · · hf) a b

@[simp]
theorem map_preimage_bot {f : α → β} (hf : MeasurePreserving f μ ν) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) ⊥ = ⊥ :=
  FiniteMeasuredSets.map_bot (isometry_preimage hf).uniformContinuous (preimage_bot hf)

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

@[simp]
theorem restrict_sup (s t : FiniteMeasuredSets μ) (A : Set α) :
    (s ⊔ t).restrict A = s.restrict A ⊔ t.restrict A :=
  (rfl)

@[simp]
theorem restrict_inf (s t : FiniteMeasuredSets μ) (A : Set α) :
    (s ⊓ t).restrict A = s.restrict A ⊓ t.restrict A :=
  (rfl)

@[simp]
theorem restrict_sdiff (s t : FiniteMeasuredSets μ) (A : Set α) :
    (s \ t).restrict A = s.restrict A \ t.restrict A :=
  (rfl)

@[simp]
theorem restrict_bot (A : Set α) : (⊥ : FiniteMeasuredSets μ).restrict A = ⊥ :=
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
  .of_edist_le <| surjective_mk.forall₂.2 fun s t ↦ by
    simpa only [map_mk (lipschitzWith_restrict A).uniformContinuous, edist_mk, ENNReal.coe_one,
      one_mul] using (lipschitzWith_restrict A).edist_le_mul s t

@[simp]
theorem map_restrict_mk (A : Set α) (s : FiniteMeasuredSets μ) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets μ ↦ s.restrict A) (mk s) =
      mk (s.restrict A) :=
  map_mk (lipschitzWith_restrict A).uniformContinuous s

@[simp]
theorem map_restrict_sup (A : Set α) (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets μ ↦ s.restrict A) (a ⊔ b) =
      SeparationQuotient.map (fun s ↦ s.restrict A) a ⊔
        SeparationQuotient.map (fun s ↦ s.restrict A) b :=
  FiniteMeasuredSets.map_sup (lipschitzWith_restrict A).uniformContinuous (restrict_sup · · A) a b

@[simp]
theorem map_restrict_inf (A : Set α) (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets μ ↦ s.restrict A) (a ⊓ b) =
      SeparationQuotient.map (fun s ↦ s.restrict A) a ⊓
        SeparationQuotient.map (fun s ↦ s.restrict A) b :=
  FiniteMeasuredSets.map_inf (lipschitzWith_restrict A).uniformContinuous (restrict_inf · · A) a b

@[simp]
theorem map_restrict_sdiff (A : Set α) (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets μ ↦ s.restrict A) (a \ b) =
      SeparationQuotient.map (fun s ↦ s.restrict A) a \
        SeparationQuotient.map (fun s ↦ s.restrict A) b :=
  FiniteMeasuredSets.map_sdiff (lipschitzWith_restrict A).uniformContinuous
    (restrict_sdiff · · A) a b

@[simp]
theorem map_restrict_bot (A : Set α) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets μ ↦ s.restrict A) ⊥ = ⊥ :=
  FiniteMeasuredSets.map_bot (lipschitzWith_restrict A).uniformContinuous (restrict_bot A)

/-- The trace on a measurable set `A` of a measurable set of finite `μ.restrict A`-measure, as a
set of finite `μ`-measure. -/
noncomputable def ofRestrict {A : Set α} (s : FiniteMeasuredSets (μ.restrict A))
    (hA : MeasurableSet A) :
    FiniteMeasuredSets μ :=
  .ofMeasurableSet ((s : Set α) ∩ A) (s.measurableSet.inter hA)
    ((Measure.restrict_apply s.measurableSet).symm.trans_ne s.measure_ne_top)

@[simp]
theorem coe_ofRestrict {A : Set α} (s : FiniteMeasuredSets (μ.restrict A)) (hA : MeasurableSet A) :
    (s.ofRestrict hA : Set α) = (s : Set α) ∩ A :=
  (rfl)

@[simp]
theorem ofRestrict_sup {A : Set α} (s t : FiniteMeasuredSets (μ.restrict A))
    (hA : MeasurableSet A) :
    (s ⊔ t).ofRestrict hA = s.ofRestrict hA ⊔ t.ofRestrict hA :=
  ext (union_inter_distrib_right _ _ _)

@[simp]
theorem ofRestrict_inf {A : Set α} (s t : FiniteMeasuredSets (μ.restrict A))
    (hA : MeasurableSet A) :
    (s ⊓ t).ofRestrict hA = s.ofRestrict hA ⊓ t.ofRestrict hA :=
  ext (inter_inter_distrib_right _ _ _)

@[simp]
theorem ofRestrict_sdiff {A : Set α} (s t : FiniteMeasuredSets (μ.restrict A))
    (hA : MeasurableSet A) :
    (s \ t).ofRestrict hA = s.ofRestrict hA \ t.ofRestrict hA :=
  ext (inf_sdiff_distrib_right _ _ _)

@[simp]
theorem ofRestrict_bot {A : Set α} (hA : MeasurableSet A) :
    (⊥ : FiniteMeasuredSets (μ.restrict A)).ofRestrict hA = ⊥ :=
  ext (empty_inter A)

/-- Intersection with a measurable set `A` preserves the pseudo-distance between finite-measure sets
of `μ.restrict A`, taken to finite-measure sets of `μ`. It need not be injective before passing to
the separation quotient (`TauCeti.FiniteMeasuredSets.isometry_map_ofRestrict`). -/
theorem isometry_ofRestrict {A : Set α} (hA : MeasurableSet A) :
    Isometry fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA := fun s t ↦ by
  rw [edist_def, edist_def, coe_ofRestrict, coe_ofRestrict, ← inter_symmDiff_distrib_right,
    Measure.restrict_apply (s.measurableSet.symmDiff t.measurableSet)]

/-- Intersection with a measurable set `A` induces an isometric embedding of the finite-measure
sets of `μ.restrict A` modulo null sets into those of `μ`. -/
theorem isometry_map_ofRestrict {A : Set α} (hA : MeasurableSet A) :
    Isometry
      (SeparationQuotient.map fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) :=
  isometry_separationQuotientMap (isometry_ofRestrict hA)

@[simp]
theorem map_ofRestrict_mk {A : Set α} (hA : MeasurableSet A)
    (s : FiniteMeasuredSets (μ.restrict A)) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) (mk s) =
      mk (s.ofRestrict hA) :=
  map_mk (isometry_ofRestrict hA).uniformContinuous s

@[simp]
theorem map_ofRestrict_sup {A : Set α} (hA : MeasurableSet A)
    (a b : SeparationQuotient (FiniteMeasuredSets (μ.restrict A))) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) (a ⊔ b) =
      SeparationQuotient.map (fun s ↦ s.ofRestrict hA) a ⊔
        SeparationQuotient.map (fun s ↦ s.ofRestrict hA) b :=
  FiniteMeasuredSets.map_sup (isometry_ofRestrict hA).uniformContinuous (ofRestrict_sup · · hA) a b

@[simp]
theorem map_ofRestrict_inf {A : Set α} (hA : MeasurableSet A)
    (a b : SeparationQuotient (FiniteMeasuredSets (μ.restrict A))) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) (a ⊓ b) =
      SeparationQuotient.map (fun s ↦ s.ofRestrict hA) a ⊓
        SeparationQuotient.map (fun s ↦ s.ofRestrict hA) b :=
  FiniteMeasuredSets.map_inf (isometry_ofRestrict hA).uniformContinuous (ofRestrict_inf · · hA) a b

@[simp]
theorem map_ofRestrict_sdiff {A : Set α} (hA : MeasurableSet A)
    (a b : SeparationQuotient (FiniteMeasuredSets (μ.restrict A))) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) (a \ b) =
      SeparationQuotient.map (fun s ↦ s.ofRestrict hA) a \
        SeparationQuotient.map (fun s ↦ s.ofRestrict hA) b :=
  FiniteMeasuredSets.map_sdiff (isometry_ofRestrict hA).uniformContinuous
    (ofRestrict_sdiff · · hA) a b

@[simp]
theorem map_ofRestrict_bot {A : Set α} (hA : MeasurableSet A) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) ⊥ = ⊥ :=
  FiniteMeasuredSets.map_bot (isometry_ofRestrict hA).uniformContinuous (ofRestrict_bot hA)

/-! ### Completion of the measure -/

/-- A measurable set of finite `μ`-measure, as a set of finite measure for the completion of
`μ`. -/
def toCompletion (s : FiniteMeasuredSets μ) : FiniteMeasuredSets μ.completion :=
  .ofMeasurableSet (s : Set α) s.measurableSet.nullMeasurableSet
    ((Measure.completion_apply μ s).trans_ne s.measure_ne_top)

@[simp]
theorem coe_toCompletion (s : FiniteMeasuredSets μ) :
    (s.toCompletion : Set (NullMeasurableSpace α μ)) = (s : Set α) :=
  (rfl)

@[simp]
theorem toCompletion_sup (s t : FiniteMeasuredSets μ) :
    (s ⊔ t).toCompletion = s.toCompletion ⊔ t.toCompletion :=
  (rfl)

@[simp]
theorem toCompletion_inf (s t : FiniteMeasuredSets μ) :
    (s ⊓ t).toCompletion = s.toCompletion ⊓ t.toCompletion :=
  (rfl)

@[simp]
theorem toCompletion_sdiff (s t : FiniteMeasuredSets μ) :
    (s \ t).toCompletion = s.toCompletion \ t.toCompletion :=
  (rfl)

@[simp]
theorem toCompletion_bot : (⊥ : FiniteMeasuredSets μ).toCompletion = ⊥ :=
  (rfl)

theorem isometry_toCompletion : Isometry (toCompletion (μ := μ)) := fun s t ↦ by
  rw [edist_def, edist_def, coe_toCompletion, coe_toCompletion]
  exact Measure.completion_apply μ _

/-- The inclusion of measurable sets into null-measurable sets induces an isometry of the metric
spaces of finite-measure sets modulo null sets. -/
theorem isometry_map_toCompletion :
    Isometry (SeparationQuotient.map (toCompletion (μ := μ))) :=
  isometry_separationQuotientMap isometry_toCompletion

/-- Every null-measurable set of finite measure agrees almost everywhere with a measurable one. -/
theorem surjective_map_toCompletion :
    Function.Surjective (SeparationQuotient.map (toCompletion (μ := μ))) :=
  surjective_mk.forall.2 fun t ↦ by
    let t' : Set α := (t : Set (NullMeasurableSpace α μ))
    have ht : NullMeasurableSet t' μ := t.measurableSet
    let s : FiniteMeasuredSets μ :=
      .ofMeasurableSet (toMeasurable μ t') (measurableSet_toMeasurable μ t')
        ((measure_toMeasurable t').trans_ne t.measure_ne_top)
    exact ⟨mk s, (map_mk isometry_toCompletion.uniformContinuous s).trans
      (mk_eq_mk_iff_ae_eq.2 ht.toMeasurable_ae_eq)⟩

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

@[simp]
theorem completionIsometryEquiv_sup (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    completionIsometryEquiv μ (a ⊔ b) =
      completionIsometryEquiv μ a ⊔ completionIsometryEquiv μ b :=
  FiniteMeasuredSets.map_sup isometry_toCompletion.uniformContinuous toCompletion_sup a b

@[simp]
theorem completionIsometryEquiv_inf (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    completionIsometryEquiv μ (a ⊓ b) =
      completionIsometryEquiv μ a ⊓ completionIsometryEquiv μ b :=
  FiniteMeasuredSets.map_inf isometry_toCompletion.uniformContinuous toCompletion_inf a b

@[simp]
theorem completionIsometryEquiv_sdiff (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    completionIsometryEquiv μ (a \ b) =
      completionIsometryEquiv μ a \ completionIsometryEquiv μ b :=
  FiniteMeasuredSets.map_sdiff isometry_toCompletion.uniformContinuous toCompletion_sdiff a b

@[simp]
theorem completionIsometryEquiv_bot :
    completionIsometryEquiv μ (⊥ : SeparationQuotient (FiniteMeasuredSets μ)) = ⊥ :=
  FiniteMeasuredSets.map_bot isometry_toCompletion.uniformContinuous toCompletion_bot

end FiniteMeasuredSets

end TauCeti
