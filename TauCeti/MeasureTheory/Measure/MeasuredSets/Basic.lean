/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Topology.Order.Lattice
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The Boolean algebra of measurable sets and the symmetric-difference distance

Mathlib's `MeasureTheory.MeasuredSets μ` is the type of measurable sets with the
pseudo-extended-metric `edist s t = μ (s ∆ t)`. Two sets are inseparable for it exactly when they
agree almost everywhere (`MeasureTheory.MeasuredSets.inseparable_iff_ae_eq`).

The set operations make `MeasuredSets μ` a Boolean algebra, ordered by inclusion. They are
compatible with the distance, for an arbitrary measure `μ`: complement preserves it, and union,
intersection and difference change by at most the sum of the changes in their two arguments, for
instance `μ ((s ∪ t) ∆ (s' ∪ t')) ≤ μ (s ∆ s') + μ (t ∆ t')`. In particular `MeasuredSets μ` is a
topological lattice, so its lattice operations descend to classes of sets modulo null sets.

## Main declarations

* `MeasureTheory.MeasuredSets.inseparable_iff_ae_eq`: inseparability is almost-everywhere equality.
* `MeasureTheory.MeasuredSets.instBooleanAlgebra`: the Boolean algebra of measurable sets.
* `MeasureTheory.MeasuredSets.edist_compl_compl`, `MeasureTheory.MeasuredSets.edist_sup_sup_le`,
  `MeasureTheory.MeasuredSets.edist_inf_inf_le` and
  `MeasureTheory.MeasuredSets.edist_sdiff_sdiff_le`: the set operations and the distance.
* `MeasureTheory.MeasuredSets.instTopologicalLattice`: union and intersection are continuous.
-/

public section

open Set
open scoped symmDiff

namespace MeasureTheory.MeasuredSets

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Two measurable sets are inseparable in `MeasuredSets μ` exactly when they agree almost
everywhere. -/
@[simp]
theorem inseparable_iff_ae_eq {s t : MeasuredSets μ} :
    Inseparable s t ↔ (s : Set α) =ᵐ[μ] t := by
  rw [EMetric.inseparable_iff, edist_def, measure_symmDiff_eq_zero_iff]

/-! ### The set operations -/

/-- The measurable sets form a Boolean algebra under the set operations, ordered by inclusion. This
is Mathlib's Boolean algebra on the subtype of measurable sets. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (MeasuredSets μ) :=
  inferInstanceAs (BooleanAlgebra (Subtype (MeasurableSet : Set α → Prop)))

instance : IsMemLE (MeasuredSets μ) α where
  le_iff_mem_imp_mem := .rfl

@[simp, norm_cast]
theorem coe_sup (s t : MeasuredSets μ) : ((s ⊔ t : MeasuredSets μ) : Set α) = (s : Set α) ∪ t :=
  (congrArg _ (MeasurableSet.sup_eq_union s t)).trans (MeasurableSet.coe_union s t)

@[simp, norm_cast]
theorem coe_inf (s t : MeasuredSets μ) : ((s ⊓ t : MeasuredSets μ) : Set α) = (s : Set α) ∩ t :=
  (congrArg _ (MeasurableSet.inf_eq_inter s t)).trans (MeasurableSet.coe_inter s t)

@[simp, norm_cast]
theorem coe_compl (s : MeasuredSets μ) : ((sᶜ : MeasuredSets μ) : Set α) = (s : Set α)ᶜ :=
  MeasurableSet.coe_compl s

@[simp, norm_cast]
theorem coe_sdiff (s t : MeasuredSets μ) : ((s \ t : MeasuredSets μ) : Set α) = (s : Set α) \ t :=
  MeasurableSet.coe_sdiff s t

@[simp, norm_cast]
theorem coe_himp (s t : MeasuredSets μ) : ((s ⇨ t : MeasuredSets μ) : Set α) = (s : Set α) ⇨ t :=
  MeasurableSet.coe_himp s t

@[simp, norm_cast]
theorem coe_symmDiff (s t : MeasuredSets μ) :
    ((s ∆ t : MeasuredSets μ) : Set α) = (s : Set α) ∆ t := by
  rw [symmDiff_def s t, coe_sup, coe_sdiff, coe_sdiff, Set.symmDiff_def]

@[simp, norm_cast]
theorem coe_top : ((⊤ : MeasuredSets μ) : Set α) = univ :=
  MeasurableSet.coe_top.trans top_eq_univ

@[simp, norm_cast]
theorem coe_bot : ((⊥ : MeasuredSets μ) : Set α) = ∅ :=
  MeasurableSet.coe_bot.trans bot_eq_empty

section Mem

variable {s t : MeasuredSets μ} {x : α}

@[simp]
theorem mem_sup : x ∈ s ⊔ t ↔ x ∈ s ∨ x ∈ t := by
  simp only [← SetLike.mem_coe, coe_sup, mem_union]

@[simp]
theorem mem_inf : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := by
  simp only [← SetLike.mem_coe, coe_inf, mem_inter_iff]

@[simp]
theorem mem_compl_iff : x ∈ sᶜ ↔ x ∉ s := by
  simp only [← SetLike.mem_coe, coe_compl, Set.mem_compl_iff]

@[simp]
theorem mem_sdiff : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := by
  simp only [← SetLike.mem_coe, coe_sdiff, Set.mem_sdiff]

@[simp]
theorem mem_himp_iff : x ∈ s ⇨ t ↔ x ∈ s → x ∈ t := by
  simp only [← SetLike.mem_coe, coe_himp, Set.mem_himp_iff]

/-- Membership in a symmetric difference. Like `Set.mem_symmDiff`, this is not a simp lemma. -/
theorem mem_symmDiff : x ∈ s ∆ t ↔ x ∈ s ∧ x ∉ t ∨ x ∈ t ∧ x ∉ s := by
  simp only [← SetLike.mem_coe, coe_symmDiff, Set.mem_symmDiff]

@[simp]
theorem mem_top : x ∈ (⊤ : MeasuredSets μ) := by
  simp only [← SetLike.mem_coe, coe_top, mem_univ]

@[simp]
theorem notMem_bot : x ∉ (⊥ : MeasuredSets μ) := by
  simp only [← SetLike.mem_coe, coe_bot, mem_empty_iff_false, not_false_eq_true]

end Mem

/-! ### Compatibility with the distance -/

/-- Complement preserves the extended distance of measurable sets. -/
@[simp]
theorem edist_compl_compl (s t : MeasuredSets μ) : edist sᶜ tᶜ = edist s t := by
  rw [edist_def, edist_def, coe_compl, coe_compl, compl_symmDiff_compl]

/-- Union is non-expansive in each variable: the extended distance between `s ∪ t` and `s' ∪ t'`
is at most the sum of the extended distances between `s` and `s'` and between `t` and `t'`. -/
theorem edist_sup_sup_le (s t s' t' : MeasuredSets μ) :
    edist (s ⊔ t) (s' ⊔ t') ≤ edist s s' + edist t t' := by
  simp only [edist_def, coe_sup]
  exact (measure_mono union_symmDiff_union_subset).trans (measure_union_le _ _)

/-- Intersection is non-expansive in each variable: the extended distance between `s ∩ t` and
`s' ∩ t'` is at most the sum of the extended distances between `s` and `s'` and between `t` and
`t'`. -/
theorem edist_inf_inf_le (s t s' t' : MeasuredSets μ) :
    edist (s ⊓ t) (s' ⊓ t') ≤ edist s s' + edist t t' := by
  rw [← edist_compl_compl, compl_inf, compl_inf, ← edist_compl_compl s, ← edist_compl_compl t]
  exact edist_sup_sup_le _ _ _ _

/-- Difference is non-expansive in each variable: the extended distance between `s \ t` and
`s' \ t'` is at most the sum of the extended distances between `s` and `s'` and between `t` and
`t'`. -/
theorem edist_sdiff_sdiff_le (s t s' t' : MeasuredSets μ) :
    edist (s \ t) (s' \ t') ≤ edist s s' + edist t t' := by
  rw [_root_.sdiff_eq, _root_.sdiff_eq, ← edist_compl_compl t]
  exact edist_inf_inf_le _ _ _ _

/-- Union and intersection are jointly continuous: they are non-expansive in each variable. -/
instance instTopologicalLattice : TopologicalLattice (MeasuredSets μ) where
  continuous_sup := (LipschitzWith.uncurry_of_edist_le_add edist_sup_sup_le).continuous
  continuous_inf := (LipschitzWith.uncurry_of_edist_le_add edist_inf_inf_le).continuous

end MeasureTheory.MeasuredSets
