/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Coarsen

/-!
# Intervals of the partition lattice

Let `P ≤ Q` be finite partitions of an element of a modular lattice, for instance partitions of a
finite set, ordered by refinement. A partition `T` with `P ≤ T ≤ Q` groups the parts of `P`: two of
them are together when they lie below the same part of `T`, and then they lie below the same part
of `Q`. So `T` amounts to a choice, for every part `b` of `Q`, of a partition of the set of parts of
`P` below `b`. This makes the interval `[P, Q]` a product of partition lattices of finite sets, one
for each part of `Q`. Hence a sum over `[P, Q]` of products over the parts of `Q` factors, which is
how convolutions of multiplicative functions on partition lattices are computed.

## Main declarations

* `Finpartition.iccOrderIso`: for `P ≤ Q`, the order isomorphism from `Set.Icc P Q` onto
  `(b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}`.
* `Finpartition.bijOn_parts_iccOrderIso`, `Finpartition.sum_card_parts_iccOrderIso`: the parts of
  `T` correspond to the parts of the members of the family attached to `T`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, equation (5.11), and *Volume 1*, second
  edition, Example 3.10.4.
* The statements of `iccOrderIso`, `mem_part_iccOrderIso_iff` and `bijOn_parts_iccOrderIso`, and the
  plan of their proofs, are adapted from `exists_orderIso_Icc_inducedBlockPartition`,
  `inducedBlockPartition_part`, `bijOn_inducedBlockPartition_parts`, `inducedBlockPartition_le_iff`
  and `exists_inducedBlockPartition_eq` in
  `EnumerativeCombinatorics/ExponentialFormula/PartitionLatticeInterval.lean`, and the definition
  `inducedBlockPartition` in `EnumerativeCombinatorics/Definitions.lean`, of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, which treats partitions of a finset.
-/

public section

open Finset

namespace Finpartition

section Lattice

variable {α : Type*} [Lattice α] [OrderBot α] [DecidableLE α] {a b : α} {P Q R : Finpartition a}

/-- For `P ≤ Q ≤ R` and a part `b` of `R`, the partition of the set of parts of `P` below `b` that
puts two of them together when they lie below the same part of `Q`. -/
private def partsBelow [DecidableEq α] (hPQ : P ≤ Q) (hQR : Q ≤ R) (hb : b ∈ R.parts) :
    Finpartition {c ∈ P.parts | c ≤ b} :=
  ofExistsUnique ({d ∈ Q.parts | d ≤ b}.image fun d => {c ∈ P.parts | c ≤ d})
    (forall_mem_image.2 fun _ hd =>
      monotone_filter_right _ fun _ _ hc => hc.trans (mem_filter.1 hd).2)
    (fun c hc => by
      obtain ⟨hc, hcb⟩ := mem_filter.1 hc
      obtain ⟨d, hd, hcd⟩ := le_def.1 hPQ c hc
      have hdb := le_of_le_of_le_of_ne_bot hQR hd hb hcd hcb (P.ne_bot hc)
      refine ⟨_, ⟨mem_image_of_mem _ (mem_filter.2 ⟨hd, hdb⟩), mem_filter.2 ⟨hc, hcd⟩⟩, ?_⟩
      rintro _ ⟨hu, hcu⟩
      obtain ⟨d', hd', rfl⟩ := mem_image.1 hu
      rw [eq_of_le_of_le_of_ne_bot (mem_filter.1 hd').1 hd (mem_filter.1 hcu).2 hcd
        (P.ne_bot hc)])
    (by
      simp only [mem_image, mem_filter, filter_eq_empty_iff, not_exists, not_and]
      intro d hd h
      obtain ⟨c, hc, hcd⟩ := exists_le_of_le hPQ hd.1
      exact h hc hcd)

end Lattice

section IsModularLattice

variable {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α]
  [DecidableLE α] {a : α} {P Q : Finpartition a}

/-- For `P ≤ Q` and a family `S` of partitions, one for each part `b` of `Q`, of the set of parts of
`P` below `b`, the partition whose parts are the suprema of the parts of the members of `S`. -/
private def bindCoarsen (h : P ≤ Q) (S : (b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}) :
    Finpartition a :=
  Q.bind fun b hb => (P.ofSubset (filter_subset (· ≤ b) _)
    (sup_filter_le_eq_of_le h hb)).coarsen ((S ⟨b, hb⟩).copy (ofSubset_parts _ _ _).symm)

private theorem mem_parts_bindCoarsen {h : P ≤ Q}
    {S : (b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}} {d : α} :
    d ∈ (bindCoarsen h S).parts ↔ ∃ b, ∃ u ∈ (S b).parts, u.sup id = d := by
  simp only [bindCoarsen, mem_bind, parts_coarsen, copy_parts, mem_image, Subtype.exists]

private theorem le_bindCoarsen (h : P ≤ Q)
    (S : (b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}) : P ≤ bindCoarsen h S :=
  le_def.2 fun c hc => by
    obtain ⟨b, hb, hcb⟩ := le_def.1 h c hc
    obtain ⟨u, hu, hcu⟩ := (S ⟨b, hb⟩).exists_mem (mem_filter.2 ⟨hc, hcb⟩)
    exact ⟨u.sup id, mem_parts_bindCoarsen.2 ⟨_, u, hu, rfl⟩, le_sup (f := id) hcu⟩

private theorem bindCoarsen_mono (h : P ≤ Q)
    {S S' : (b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}} (hS : ∀ b, S b ≤ S' b) :
    bindCoarsen h S ≤ bindCoarsen h S' :=
  bind_mono fun b hb => coarsen_mono <| le_def.2 <| by
    simpa only [copy_parts] using le_def.1 (hS ⟨b, hb⟩)

/-- Joining the parts of `P` that lie below the same part of `T ∈ [P, Q]` recovers `T`. -/
private theorem bindCoarsen_partsBelow (h : P ≤ Q) {T : Finpartition a} (hPT : P ≤ T)
    (hTQ : T ≤ Q) : bindCoarsen h (fun b => partsBelow hPT hTQ b.property) = T := by
  ext d
  simp only [mem_parts_bindCoarsen, partsBelow, ofExistsUnique_parts, mem_image, mem_filter]
  constructor
  · rintro ⟨b, _, ⟨d', ⟨hd', _⟩, rfl⟩, rfl⟩
    rwa [sup_filter_le_eq_of_le hPT hd']
  · intro hd
    obtain ⟨b, hb, hdb⟩ := le_def.1 hTQ d hd
    exact ⟨⟨b, hb⟩, _, ⟨d, ⟨hd, hdb⟩, rfl⟩, sup_filter_le_eq_of_le hPT hd⟩

/-- The partition built from a family `S` induces the member `S b` on the parts of `P` below `b`. -/
private theorem partsBelow_bindCoarsen (h : P ≤ Q)
    (S : (b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}) (b : Q.parts) :
    partsBelow (le_bindCoarsen h S) (bind_le _ _) b.property = S b := by
  have hS (b : Q.parts) {u : Finset α} (hu : u ∈ (S b).parts) :
      {c ∈ P.parts | c ≤ u.sup id} = u :=
    P.filter_le_sup_id_eq (((S b).le hu).trans (filter_subset _ _))
  ext u
  simp only [mem_parts_bindCoarsen, partsBelow, ofExistsUnique_parts, mem_image, mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨b', v, hv, rfl⟩, hvb⟩, rfl⟩
    obtain ⟨c, hc⟩ := (S b').nonempty_of_mem_parts hv
    obtain ⟨hcP, hcb'⟩ := mem_filter.1 ((S b').le hv hc)
    obtain rfl : b' = b := Subtype.ext <| eq_of_le_of_le_of_ne_bot b'.property b.property hcb'
      ((le_sup (f := id) hc).trans hvb) (P.ne_bot hcP)
    rwa [hS b' hv]
  · exact fun hu => ⟨u.sup id, ⟨⟨b, u, hu, rfl⟩,
      Finset.sup_le fun c hc => (mem_filter.1 ((S b).le hu hc)).2⟩, hS b hu⟩

/-- For `T, T' ∈ [P, Q]`, `T` refines `T'` exactly when it does so on the parts of `P` below each
part of `Q`. -/
private theorem partsBelow_le_partsBelow_iff {T T' : Finpartition a} (hPT : P ≤ T) (hTQ : T ≤ Q)
    (hPT' : P ≤ T') (hTQ' : T' ≤ Q) :
    (∀ b : Q.parts, partsBelow hPT hTQ b.property ≤ partsBelow hPT' hTQ' b.property) ↔
      T ≤ T' := by
  constructor
  · intro hle
    have h := hPT.trans hTQ
    rw [← bindCoarsen_partsBelow h hPT hTQ, ← bindCoarsen_partsBelow h hPT' hTQ']
    exact bindCoarsen_mono h hle
  · simp only [le_def, partsBelow, ofExistsUnique_parts, forall_mem_image, exists_mem_image,
      mem_filter]
    rintro hle b d ⟨hd, hdb⟩
    obtain ⟨d', hd', hdd'⟩ := hle d hd
    exact ⟨d', ⟨hd', le_of_le_of_le_of_ne_bot hTQ' hd' b.property hdd' hdb (T.ne_bot hd)⟩,
      monotone_filter_right _ fun c _ hc => hc.trans hdd'⟩

/-- **The interval decomposition of the partition lattice.** For finite partitions `P ≤ Q` of an
element of a modular lattice, a partition `T` with `P ≤ T ≤ Q` corresponds to a family of
partitions, one for each part `b` of `Q`, of the set of parts of `P` below `b`: two parts of `P`
are together when they lie below the same part of `T`. -/
def iccOrderIso (h : P ≤ Q) :
    Set.Icc P Q ≃o ((b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}) where
  toFun T b := partsBelow T.property.1 T.property.2 b.property
  invFun S := ⟨bindCoarsen h S, le_bindCoarsen h S, bind_le _ _⟩
  left_inv T := Subtype.ext (bindCoarsen_partsBelow h T.property.1 T.property.2)
  right_inv S := funext (partsBelow_bindCoarsen h S)
  map_rel_iff' {T T'} :=
    partsBelow_le_partsBelow_iff T.property.1 T.property.2 T'.property.1 T'.property.2

private theorem coe_iccOrderIso_symm_apply (h : P ≤ Q)
    (S : (b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}) :
    ((iccOrderIso h).symm S).val = bindCoarsen h S :=
  rfl

/-- The member at `b` of the family attached to `T ∈ [P, Q]` has one part for each part `d` of `T`
below `b`, the set of parts of `P` below `d`. -/
theorem parts_iccOrderIso_apply (h : P ≤ Q) (T : Set.Icc P Q) (b : Q.parts) :
    (iccOrderIso h T b).parts =
      {d ∈ T.val.parts | d ≤ b.val}.image fun d => {c ∈ P.parts | c ≤ d} :=
  (rfl)

/-- The parts of the partition in `[P, Q]` attached to a family `S` are the suprema of the parts of
the members of `S`. -/
@[simp]
theorem mem_parts_iccOrderIso_symm_apply {h : P ≤ Q}
    {S : (b : Q.parts) → Finpartition {c ∈ P.parts | c ≤ b.val}} {d : α} :
    d ∈ ((iccOrderIso h).symm S).val.parts ↔ ∃ b, ∃ u ∈ (S b).parts, u.sup id = d := by
  rw [coe_iccOrderIso_symm_apply, mem_parts_bindCoarsen]

/-- For a part `c` of `P` below `b`, a part `c'` of `P` is in the same part as `c` of the member at
`b` of the family attached to `T` exactly when `c` and `c'` lie below one part of `T`. -/
theorem mem_part_iccOrderIso_iff {h : P ≤ Q} {T : Set.Icc P Q} {b : Q.parts} {c c' : α}
    (hc : c ∈ P.parts) (hc' : c' ∈ P.parts) (hcb : c ≤ b.val) :
    c' ∈ (iccOrderIso h T b).part c ↔ ∃ d ∈ T.val.parts, c ≤ d ∧ c' ≤ d := by
  simp only [mem_part_iff_exists, parts_iccOrderIso_apply, exists_mem_image, mem_filter, hc, hc',
    true_and]
  exact ⟨fun ⟨d, hd, hcd', hcd⟩ => ⟨d, hd.1, hcd, hcd'⟩, fun ⟨d, hd, hcd, hcd'⟩ => ⟨d, ⟨hd,
    le_of_le_of_le_of_ne_bot T.property.2 hd b.property hcd hcb (P.ne_bot hc)⟩, hcd', hcd⟩⟩

/-- Sending a part `d` of `T` to the set of parts of `P` below `d` is a bijection from the parts of
`T` below `b` onto the parts of the member at `b` of the family attached to `T`. -/
theorem bijOn_parts_iccOrderIso (h : P ≤ Q) (T : Set.Icc P Q) (b : Q.parts) :
    Set.BijOn (fun d => {c ∈ P.parts | c ≤ d}) ({d ∈ T.val.parts | d ≤ b.val} : Finset α)
      (iccOrderIso h T b).parts := by
  rw [parts_iccOrderIso_apply, coe_image]
  exact ((injOn_filter_le T.property.1).mono (coe_subset.2 (filter_subset _ _))).bijOn_image

/-- The member at `b` of the family attached to `T` has as many parts as `T` has below `b`. -/
theorem card_parts_iccOrderIso_apply (h : P ≤ Q) (T : Set.Icc P Q) (b : Q.parts) :
    #(iccOrderIso h T b).parts = #{d ∈ T.val.parts | d ≤ b.val} :=
  ((bijOn_parts_iccOrderIso h T b).finsetCard_eq _).symm

/-- The numbers of parts of the members of the family attached to `T` add up to the number of parts
of `T`. -/
theorem sum_card_parts_iccOrderIso (h : P ≤ Q) (T : Set.Icc P Q) :
    ∑ b, #(iccOrderIso h T b).parts = #T.val.parts := by
  obtain ⟨S, rfl⟩ := (iccOrderIso h).symm.surjective T
  simp only [OrderIso.apply_symm_apply, coe_iccOrderIso_symm_apply, bindCoarsen, card_bind,
    card_parts_coarsen, copy_parts, univ_eq_attach]

end IsModularLattice

end Finpartition
