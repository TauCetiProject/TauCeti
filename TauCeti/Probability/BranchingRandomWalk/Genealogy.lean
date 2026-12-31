/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.Basic
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Probability.ProductMeasure
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Order.UpperLower.Basic

/-!
# The plane genealogy of a branching random walk

Forgetting the displacements and pruning the field of natural offspring counts gives a
Bienaymé–Galton–Watson tree. The law calculation works for arbitrary families, but the
tree preserves the original addresses exactly when the occupied slots of each present
parent form a finite initial segment. Indeed, pruning numbers the children consecutively
from one, and conversion to a natural number sends an infinite count to zero.

* `MeasureTheory.Measure.fieldLaw_map_genealogy` identifies the tree law.
* `MeasureTheory.Measure.ae_isVertex_genealogy_iff` characterizes simultaneous agreement
  at all addresses by a condition on the law of a single family.

For the finite-family statement compare Random Trees in Lean, v1.1.0,
`fieldLaw_map_tree` (statement reference only). The proof here uses the product map
and the existing pruning construction directly.
https://github.com/igor-kortchemski/random-trees-lean/blob/099711584b85c3fbd80ed0601fe9f370fe074f5f/BGW/BranchingRandomWalk/Basic.lean#L355-L366
-/

public section

open MeasureTheory Set

namespace TauCeti.BranchingRandomWalk

/-- Prune the natural offspring counts, counting infinite families as zero and ignoring
gaps in the slot numbering. -/
noncomputable def genealogy (ω : Environment) : LocallyFiniteTree :=
  prune fun u ↦ (numChildren (ω u)).toNat

theorem genealogy_def (ω : Environment) :
    genealogy ω = prune fun u ↦ (numChildren (ω u)).toNat := (rfl)

/-- The genealogy uses consecutive child labels determined by the natural counts. -/
@[simp] theorem isVertex_genealogy {ω : Environment} {u : Address} :
    (genealogy ω).IsVertex u ↔ IsAddress (fun v ↦ (numChildren (ω v)).toNat) u := by
  rw [genealogy_def, LocallyFiniteTree.isVertex_prune]

/-- The root degree is the natural count of the root family. -/
@[simp] theorem rootDegree_genealogy (ω : Environment) :
    (genealogy ω).rootDegree = (numChildren (ω [])).toNat := by
  rw [genealogy_def, LocallyFiniteTree.rootDegree_prune]

/-- At each retained vertex, pruning preserves the natural offspring count. -/
theorem val_genealogy_of_isVertex {ω : Environment} {u : Address} (hu : (genealogy ω).IsVertex u) :
    (genealogy ω).val u = (numChildren (ω u)).toNat := by
  rw [genealogy_def, val_prune_apply, ite_eq_left (isVertex_genealogy.mp hu)]

private theorem measurable_degreeField :
    Measurable (fun (ω : Environment) u ↦ (numChildren (ω u)).toNat) :=
  Measurable.of_eval fun u ↦
    Measurable.of_discrete.comp (measurable_numChildren.comp (measurable_pi_apply u))

@[fun_prop]
theorem measurable_genealogy : Measurable genealogy := by
  rw [funext genealogy_def]
  exact measurable_prune.comp measurable_degreeField

/-- The pruned tree has the BGW law for the natural offspring count. This identity
does not require the original labels to agree with those of the tree. -/
theorem _root_.MeasureTheory.Measure.fieldLaw_map_genealogy (L : Measure Family) :
    (fieldLaw L).map genealogy = (L.map fun f ↦ (numChildren f).toNat).bgwLaw := by
  have hm : Measurable fun f ↦ (numChildren f).toNat :=
    Measurable.of_discrete.comp measurable_numChildren
  have hmap := TauCeti.MeasureTheory.Measure.infinitePi_map_pi' (fun _ : Address ↦ L) (fun _ ↦ hm)
  rw [fieldLaw_def, Measure.bgwLaw_def, ← hmap, Measure.map_map measurable_prune
    measurable_degreeField]
  exact congrArg (Measure.map · _) (funext genealogy_def)

/-- A family's occupied slots agree with the canonical labels from its natural count
exactly when it is finite and has no gaps. -/
theorem forall_slot_iff_lt_numChildren_toNat_iff (f : Family) :
    (∀ i, f i ≠ none ↔ i < (numChildren f).toNat) ↔
      numChildren f ≠ ⊤ ∧ IsLowerSet {i | f i ≠ none} := by
  have heq : (∀ i, f i ≠ none ↔ i < (numChildren f).toNat) ↔
      {i | f i ≠ none} = Iio (numChildren f).toNat := by simp [Set.ext_iff]
  rw [heq]
  constructor
  · intro h
    rw [numChildren_def, h]
    exact ⟨(Set.finite_Iio _).encard_lt_top.ne, IsLowerSet.Iio _⟩
  · rintro ⟨hfin, h⟩
    obtain hall | ⟨k, hk⟩ := h.eq_univ_or_Iio
    · exact (hfin (by rw [numChildren_def, hall, infinite_univ.encard_eq])).elim
    · rw [numChildren_def, hk, ← ncard_def, ncard_Iio_nat]

/-- Agreement at every address depends only on the families of present parents.
Unused coordinates may have arbitrary gaps and even infinitely many children. -/
theorem forall_isVertex_genealogy_iff (ω : Environment) :
    (∀ u, (genealogy ω).IsVertex u ↔ Present ω u) ↔
      ∀ u, Present ω u → ∀ i, ω u i ≠ none ↔ i < (numChildren (ω u)).toNat := by
  simp only [isVertex_genealogy]
  constructor
  · intro h u hu i
    simpa [h u, hu, Nat.succ_le_iff] using (h (u ++ [i + 1])).symm
  · intro h u
    induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton u i ih =>
      rw [isAddress_append_singleton, present_append_singleton, ih]
      by_cases hu : Present ω u
      · rw [h u hu]
        cases i <;> simp
      · simp [hu]

/-- Under a probability family law, pruning preserves all addresses simultaneously
almost surely if and only if a single family almost surely occupies a finite initial
segment of slots. Necessity can already be tested at the root. -/
theorem _root_.MeasureTheory.Measure.ae_isVertex_genealogy_iff (L : Measure Family)
    [IsProbabilityMeasure L] :
    (∀ᵐ ω ∂fieldLaw L, ∀ u, (genealogy ω).IsVertex u ↔ Present ω u) ↔
      ∀ᵐ f ∂L, numChildren f ≠ ⊤ ∧ IsLowerSet {i | f i ≠ none} := by
  simp_rw [forall_isVertex_genealogy_iff, ← forall_slot_iff_lt_numChildren_toNat_iff]
  constructor
  · intro h
    rw [ae_all_iff]
    intro i
    have hm : Measurable fun f ↦ (numChildren f).toNat :=
      Measurable.of_discrete.comp measurable_numChildren
    have hs := (measurableSet_slot i).iff (measurableSet_lt (measurable_const (a := i)) hm)
    have he : Measurable (fun ω : Environment ↦ ω []) := measurable_pi_apply _
    rw [← fieldLaw_map_eval L [], ae_map_iff he.aemeasurable hs]
    exact h.mono fun ω hω ↦ hω [] (present_nil ω) i
  · intro h
    refine ae_all_iff.2 fun u ↦ ?_
    have hu := ae_of_ae_map (μ := fieldLaw L) (measurable_pi_apply u).aemeasurable
      (by rwa [fieldLaw_map_eval] : ∀ᵐ f ∂(fieldLaw L).map (fun ω ↦ ω u),
        ∀ i, f i ≠ none ↔ i < (numChildren f).toNat)
    exact hu.mono fun _ hf _ ↦ hf

end TauCeti.BranchingRandomWalk
