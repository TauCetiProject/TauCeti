/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Finpartition

/-!
# Coarsenings of a finite partition

Let `P` be a finite partition of an element of a lattice. If `P` refines `Q`, then the parts of `Q`
group the parts of `P` that lie below them, which gives a partition of the finite set of parts of
`P`. Conversely, in a modular lattice, every partition `R` of the finite set of parts of `P` gives a
partition `P.coarsen R` that `P` refines, by joining the parts of `P` that lie in one part of `R`.
These two constructions are inverse to each other.

## Main declarations

* `Finpartition.groupParts`: for `P ≤ Q`, the partition of the set of parts of `P` that puts two of
  them together when they lie below the same part of `Q`.
* `Finpartition.coarsen`: the partition whose parts are the suprema of the parts of a partition of
  the set of parts of `P`.
* `Finpartition.coarsen_le_coarsen_iff`: coarsening preserves and reflects refinement.
* `Finpartition.exists_coarsen_eq_iff`: the coarsenings of `P` are the partitions that `P` refines,
  with `Finpartition.coarsen_groupParts` exhibiting each of them as a coarsening.
* `Finpartition.prod_parts_coarsen`: a product over the parts of a coarsening of `P`.
* `Finpartition.prod_filter_le_eq_prod_coarsen`: a product over the partitions that `P` refines is a
  product over the partitions of the set of parts of `P`.

## References

* `exists_finpartition_part_eq_biUnion` in
  `EnumerativeCombinatorics/ExponentialFormula/PartitionLatticeInterval.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, builds the partition into unions of
  blocks from a family of partitions of sets of blocks of a partition of a finset. The definition of
  `Finpartition.groupParts` is adapted from `inducedBlockPartition` in
  `EnumerativeCombinatorics/Definitions.lean` of the same repository, which groups the blocks inside
  a given block.
-/

public section

open Finset

namespace Finpartition

section Lattice

variable {α : Type*} [Lattice α] [OrderBot α] [DecidableEq α] [DecidableLE α] {a : α}
  {P Q : Finpartition a}

/-- For `P ≤ Q`, the partition of the set of parts of `P` that puts two of them together when they
lie below the same part of `Q`. -/
def groupParts (h : P ≤ Q) : Finpartition P.parts :=
  ofExistsUnique (Q.parts.image fun d => {c ∈ P.parts | c ≤ d})
    (forall_mem_image.2 fun _ _ => filter_subset _ _)
    (fun c hc => by
      obtain ⟨d, hd, hcd⟩ := le_def.1 h c hc
      refine ⟨_, ⟨mem_image_of_mem _ hd, mem_filter.2 ⟨hc, hcd⟩⟩, ?_⟩
      rintro _ ⟨hu, hcu⟩
      obtain ⟨d', hd', rfl⟩ := mem_image.1 hu
      rw [eq_of_le_of_le_of_ne_bot hd' hd (mem_filter.1 hcu).2 hcd (P.ne_bot hc)])
    (by
      simp only [mem_image, filter_eq_empty_iff, not_exists, not_and]
      intro d hd hempty
      obtain ⟨c, hc, hcd⟩ := exists_le_of_le h hd
      exact hempty hc hcd)

/-- The parts of `groupParts h`, for `h : P ≤ Q`, are the sets of parts of `P` below the parts of
`Q`. -/
theorem parts_groupParts (h : P ≤ Q) :
    (groupParts h).parts = Q.parts.image fun d => {c ∈ P.parts | c ≤ d} :=
  (rfl)

/-- A set `u` of parts of `P` is a part of `groupParts h`, for `h : P ≤ Q`, exactly when it is the
set of parts of `P` below some part of `Q`. -/
@[simp]
theorem mem_parts_groupParts {h : P ≤ Q} {u : Finset α} :
    u ∈ (groupParts h).parts ↔ ∃ d ∈ Q.parts, {c ∈ P.parts | c ≤ d} = u := by
  rw [parts_groupParts, mem_image]

/-- For `P ≤ Q`, the partition `groupParts h` has as many parts as `Q`. -/
@[simp]
theorem card_parts_groupParts (h : P ≤ Q) : #(groupParts h).parts = #Q.parts := by
  rw [parts_groupParts, card_image_of_injOn (injOn_filter_le h)]

/-- For `P ≤ Q`, two parts of `P` are in the same part of `groupParts h` exactly when they lie below
one part of `Q`. -/
theorem mem_part_groupParts_iff {h : P ≤ Q} {c c' : α} (hc : c ∈ P.parts) (hc' : c' ∈ P.parts) :
    c' ∈ (groupParts h).part c ↔ ∃ d ∈ Q.parts, c ≤ d ∧ c' ≤ d := by
  simp only [mem_part_iff_exists, parts_groupParts, exists_mem_image, mem_filter, hc, hc', true_and]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

/-- Grouping the parts of `P` by the parts of coarser partitions gives coarser partitions of the set
of parts of `P`. -/
@[gcongr]
theorem groupParts_mono {Q' : Finpartition a} {h : P ≤ Q} {h' : P ≤ Q'} (hQ : Q ≤ Q') :
    groupParts h ≤ groupParts h' := by
  simp only [le_def, parts_groupParts, forall_mem_image, exists_mem_image]
  intro d hd
  obtain ⟨d', hd', hdd'⟩ := le_def.1 hQ d hd
  exact ⟨d', hd', monotone_filter_right _ fun _ _ hc => hc.trans hdd'⟩

/-- Grouping the parts of `P` by the parts of `P` itself gives the partition into singletons. -/
@[simp]
theorem groupParts_self (h : P ≤ P) : groupParts h = ⊥ :=
  (eq_of_le_of_card_parts_le bot_le (by rw [card_parts_groupParts, card_bot])).symm

/-- Grouping the parts of `P` by the parts of the coarsest partition gives the coarsest partition of
the set of parts of `P`. -/
@[simp]
theorem groupParts_top (h : P ≤ ⊤) : groupParts h = ⊤ := by
  refine top_le_iff.1 (le_def.2 fun u hu => ?_)
  obtain ⟨c, hc⟩ := nonempty_of_mem_parts _ hu
  obtain ⟨d, hd, -⟩ := le_def.1 h c (Finpartition.le _ hu hc)
  obtain rfl := mem_singleton.1 (parts_top_subset a hd)
  exact ⟨_, mem_parts_groupParts.2 ⟨_, hd, rfl⟩, fun c hc =>
    mem_filter.2 ⟨Finpartition.le _ hu hc, P.le (Finpartition.le _ hu hc)⟩⟩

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

/-- An element is a part of the coarsening of `P` along `R` exactly when it is the supremum of a
part of `R`. -/
@[simp]
theorem mem_parts_coarsen {P : Finpartition a} {R : Finpartition P.parts} {d : α} :
    d ∈ (P.coarsen R).parts ↔ ∃ u ∈ R.parts, u.sup id = d := by
  rw [parts_coarsen, mem_image]

/-- A finite partition refines its coarsenings. -/
theorem le_coarsen (P : Finpartition a) (R : Finpartition P.parts) : P ≤ P.coarsen R :=
  le_def.2 fun _ hc => by
    obtain ⟨u, hu, hcu⟩ := R.exists_mem hc
    exact ⟨u.sup id, mem_parts_coarsen.2 ⟨u, hu, rfl⟩, le_sup (f := id) hcu⟩

omit [IsModularLattice α] [DecidableEq α] in
/-- Distinct sets of parts of `P` have distinct suprema. -/
theorem injOn_sup_id (P : Finpartition a) :
    Set.InjOn (·.sup id) (P.parts.powerset : Set (Finset α)) := by
  classical
  intro u hu v hv (huv : u.sup id = v.sup id)
  rw [← P.filter_le_sup_id_eq (mem_powerset.1 hu), huv, P.filter_le_sup_id_eq (mem_powerset.1 hv)]

/-- The coarsening of `P` along `R` has as many parts as `R`. -/
@[simp]
theorem card_parts_coarsen (P : Finpartition a) (R : Finpartition P.parts) :
    #(P.coarsen R).parts = #R.parts := by
  rw [parts_coarsen, card_image_of_injOn (P.injOn_sup_id.mono fun _ hu => mem_powerset.2 (R.le hu))]

/-- A product over the parts of the coarsening of `P` along `R` is the product over the parts of `R`
of the values at their suprema. -/
@[to_additive /-- A sum over the parts of the coarsening of `P` along `R` is the sum over the parts
of `R` of the values at their suprema. -/]
theorem prod_parts_coarsen {M : Type*} [CommMonoid M] (P : Finpartition a)
    (R : Finpartition P.parts) (φ : α → M) :
    ∏ d ∈ (P.coarsen R).parts, φ d = ∏ u ∈ R.parts, φ (u.sup id) := by
  rw [parts_coarsen, prod_image (P.injOn_sup_id.mono fun _ hu => mem_powerset.2 (R.le hu))]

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

/-- Two coarsenings of `P` are equal exactly when the partitions of the set of parts of `P` that
define them are. -/
@[simp]
theorem coarsen_inj {P : Finpartition a} {R R' : Finpartition P.parts} :
    P.coarsen R = P.coarsen R' ↔ R = R' :=
  P.coarsen_injective.eq_iff

/-- Coarsening `P` along the partition of its set of parts into singletons gives `P`. -/
@[simp]
theorem coarsen_bot (P : Finpartition a) : P.coarsen ⊥ = P := by
  ext d
  simp

/-- If `P` refines `Q`, then `Q` is the coarsening of `P` that joins the parts of `P` lying below
the same part of `Q`. -/
@[simp]
theorem coarsen_groupParts [DecidableLE α] {P Q : Finpartition a} (h : P ≤ Q) :
    P.coarsen (groupParts h) = Q := by
  refine Finpartition.ext ?_
  rw [parts_coarsen, parts_groupParts, image_image]
  exact (image_congr fun _ hd => sup_filter_le_eq_of_le h hd).trans image_id

/-- Coarsening `P` along the coarsest partition of its set of parts gives the coarsest partition. -/
@[simp]
theorem coarsen_top (P : Finpartition a) : P.coarsen ⊤ = ⊤ := by
  classical
  exact top_le_iff.1 ((coarsen_groupParts (le_top : P ≤ ⊤)).ge.trans (coarsen_mono le_top))

/-- Grouping the parts of `P` by the parts of its coarsening along `R` recovers `R`. -/
@[simp]
theorem groupParts_coarsen [DecidableLE α] {P : Finpartition a} {R : Finpartition P.parts}
    (h : P ≤ P.coarsen R) : groupParts h = R :=
  P.coarsen_injective (coarsen_groupParts h)

/-- For partitions `Q` and `Q'` that `P` refines, `Q` refines `Q'` exactly when the partition of the
set of parts of `P` defined by `Q` refines the one defined by `Q'`. -/
@[simp]
theorem groupParts_le_groupParts_iff [DecidableLE α] {P Q Q' : Finpartition a} {h : P ≤ Q}
    {h' : P ≤ Q'} : groupParts h ≤ groupParts h' ↔ Q ≤ Q' := by
  rw [← coarsen_le_coarsen_iff, coarsen_groupParts, coarsen_groupParts]

/-- For partitions `Q` and `Q'` that `P` refines, the partitions of the set of parts of `P` that
they define are equal exactly when `Q` and `Q'` are. -/
@[simp]
theorem groupParts_inj [DecidableLE α] {P Q Q' : Finpartition a} {h : P ≤ Q} {h' : P ≤ Q'} :
    groupParts h = groupParts h' ↔ Q = Q' := by
  rw [← coarsen_inj, coarsen_groupParts, coarsen_groupParts]

/-- The coarsenings of `P` are exactly the partitions that `P` refines; such a partition `Q` is the
coarsening of `P` along `groupParts h`, for `h : P ≤ Q`. -/
theorem exists_coarsen_eq_iff {P Q : Finpartition a} :
    (∃ R : Finpartition P.parts, P.coarsen R = Q) ↔ P ≤ Q := by
  classical
  exact ⟨fun ⟨R, hR⟩ => hR ▸ P.le_coarsen R, fun h => ⟨_, coarsen_groupParts h⟩⟩

/-- A product over the partitions that `P` refines is the product over the partitions `R` of the set
of parts of `P` of the values at the coarsenings of `P` along `R`. -/
@[to_additive /-- A sum over the partitions that `P` refines is the sum over the partitions `R` of
the set of parts of `P` of the values at the coarsenings of `P` along `R`. -/]
theorem prod_filter_le_eq_prod_coarsen [Fintype (Finpartition a)] [DecidableLE (Finpartition a)]
    {M : Type*} [CommMonoid M] (P : Finpartition a) (φ : Finpartition a → M) :
    ∏ Q with P ≤ Q, φ Q = ∏ R : Finpartition P.parts, φ (P.coarsen R) := by
  classical
  have h : ({Q | P ≤ Q} : Finset (Finpartition a)) = univ.image P.coarsen := by
    ext Q
    simp [exists_coarsen_eq_iff]
  rw [h, prod_image P.coarsen_injective.injOn]

end IsModularLattice

end Finpartition
