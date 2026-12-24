/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Finpartition

/-!
# Coarsenings of a finite partition

Let `P` be a finite partition of an element of a lattice. If `P` refines `Q`, then each part of `Q`
is determined by the set of parts of `P` below it. Conversely, in a modular lattice, every partition
`R` of the finite set of parts of `P` gives a partition `P.coarsen R` that `P` refines, by joining
the parts of `P` that lie in one part of `R`.

## Main declarations

* `Finpartition.injOn_filter_le`: a part of a partition that `P` refines is determined by the set of
  parts of `P` below it.
* `Finpartition.coarsen`: the partition whose parts are the suprema of the parts of a partition of
  the set of parts of `P`.
* `Finpartition.coarsen_le_coarsen_iff`: coarsening preserves and reflects refinement.

## References

* `exists_finpartition_part_eq_biUnion` in
  `EnumerativeCombinatorics/ExponentialFormula/PartitionLatticeInterval.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, builds the partition into unions of
  blocks from a family of partitions of sets of blocks of a partition of a finset.
-/

public section

open Finset

namespace Finpartition

section Lattice

variable {α : Type*} [Lattice α] [OrderBot α] {a : α} {P Q : Finpartition a}

/-- In a finite partition, the only parts below a supremum of parts are those parts themselves. -/
theorem filter_le_sup_id_eq (P : Finpartition a) {t : Finset α}
    [DecidablePred (· ≤ t.sup id)] (ht : t ⊆ P.parts) :
    {c ∈ P.parts | c ≤ t.sup id} = t := by
  ext c
  refine mem_filter.trans ⟨fun ⟨hc, hct⟩ => ?_, fun hc => ⟨ht hc, le_sup (f := id) hc⟩⟩
  by_contra hc'
  exact P.ne_bot hc (disjoint_self.1 ((P.supIndep ht hc hc').mono_right hct))

/-- If `P` refines `Q`, then a part of `Q` is determined by the set of parts of `P` below it. -/
theorem injOn_filter_le [DecidableLE α] (h : P ≤ Q) :
    Set.InjOn (fun d => {c ∈ P.parts | c ≤ d}) (Q.parts : Set α) := by
  intro d hd d' hd' hdd'
  obtain ⟨c, hc, hcd⟩ := exists_le_of_le h hd
  have hcd' : c ≤ d' := (mem_filter.1 ((Finset.ext_iff.1 hdd' c).1 (mem_filter.2 ⟨hc, hcd⟩))).2
  exact eq_of_le_of_le_of_ne_bot hd hd' hcd hcd' (P.ne_bot hc)

end Lattice

section IsModularLattice

variable {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α] {a : α}

/-- The coarsening of a finite partition `P` of `a` along a finite partition `R` of its set of
parts: the parts of `P` that lie in one part of `R` are replaced by their supremum. -/
def coarsen (P : Finpartition a) (R : Finpartition P.parts) : Finpartition a where
  parts := R.parts.image (·.sup id)
  supIndep := by
    refine SupIndep.image (supIndep_iff_disjoint_erase.2 fun u hu => ?_)
    rw [Function.id_comp, ← sup_biUnion _ fun v => v, ← sup_eq_biUnion]
    exact P.supIndep.disjoint_sup_sup (R.le hu)
      ((sup_mono (erase_subset u _)).trans R.sup_parts.le)
      (supIndep_iff_disjoint_erase.1 R.supIndep u hu)
  sup_parts := by
    rw [sup_image, Function.id_comp, R.sup_parts_apply (f := (·.sup id))
      (fun _ _ => sup_union) sup_empty, P.sup_parts]
  bot_notMem := by
    rw [mem_image]
    rintro ⟨u, hu, hbot⟩
    obtain ⟨c, hc⟩ := R.nonempty_of_mem_parts hu
    exact P.ne_bot (R.le hu hc) (le_bot_iff.1 ((le_sup (f := id) hc).trans hbot.le))

/-- The parts of a coarsening of `P` along `R` are the suprema of the parts of `R`. -/
theorem parts_coarsen (P : Finpartition a) (R : Finpartition P.parts) :
    (P.coarsen R).parts = R.parts.image (·.sup id) :=
  (rfl)

/-- A finite partition refines its coarsenings. -/
theorem le_coarsen (P : Finpartition a) (R : Finpartition P.parts) : P ≤ P.coarsen R :=
  le_def.2 fun _ hc => by
    obtain ⟨u, hu, hcu⟩ := R.exists_mem hc
    exact ⟨u.sup id, by simpa [parts_coarsen] using ⟨u, hu, rfl⟩, le_sup (f := id) hcu⟩

/-- The coarsening of `P` along `R` has as many parts as `R`. -/
@[simp]
theorem card_parts_coarsen (P : Finpartition a) (R : Finpartition P.parts) :
    #(P.coarsen R).parts = #R.parts := by
  classical
  rw [parts_coarsen]
  refine card_image_of_injOn fun u hu v hv (huv : u.sup id = v.sup id) => ?_
  rw [← P.filter_le_sup_id_eq (R.le hu), huv, P.filter_le_sup_id_eq (R.le hv)]

/-- Two coarsenings of `P` are ordered by refinement as the partitions of the set of parts of `P`
that define them. -/
@[simp]
theorem coarsen_le_coarsen_iff {P : Finpartition a} {R R' : Finpartition P.parts} :
    P.coarsen R ≤ P.coarsen R' ↔ R ≤ R' := by
  classical
  simp only [le_def, parts_coarsen, forall_mem_image, exists_mem_image]
  refine forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => ?_
  refine ⟨fun huv => ?_, fun huv => sup_mono huv⟩
  rw [← P.filter_le_sup_id_eq (R.le hu), ← P.filter_le_sup_id_eq (R'.le hv)]
  exact monotone_filter_right _ fun _ _ hc => hc.trans huv

/-- Coarsening along coarser partitions of the set of parts of `P` gives coarser partitions. -/
@[gcongr]
theorem coarsen_mono {P : Finpartition a} {R R' : Finpartition P.parts} (h : R ≤ R') :
    P.coarsen R ≤ P.coarsen R' :=
  coarsen_le_coarsen_iff.2 h

/-- A coarsening of `P` determines the partition of the set of parts of `P` that defines it. -/
theorem coarsen_injective (P : Finpartition a) : Function.Injective P.coarsen :=
  .of_eq_imp_le fun h => coarsen_le_coarsen_iff.1 h.le

end IsModularLattice

end Finpartition
