/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.ProdSlice
public import TauCeti.Order.Partition.Interval

/-!
# Balanced partitions of a finite set of pairs

A finite partition `P` of a finite set `s` of pairs `(i, x)` has, for every first coordinate `i`, a
slice partition: the partition of the slice `{x | (i, x) ∈ s}` into the nonempty slices of the parts
of `P`. The partition `P` is balanced when all slices of each part have the same size. Then no slice
of a part is empty, so that every slice partition has as many parts as `P`, and the multiset of the
sizes of its parts does not depend on `i`. A coarsening of a balanced partition is balanced. The
balanced refinements of a balanced partition `P` are the families of balanced partitions of the
parts of `P`. If there are finitely many first coordinates, and all slices of `s` have `k` elements,
then the ordered set of balanced partitions of `s` depends, up to isomorphism, only on `k` and on
the set of first coordinates.

## Main declarations

* `Finpartition.prodSlice`: the slice partition at `i`.
* `Finpartition.IsBalanced`: all slices of each part have the same size.
* `Finpartition.IsBalanced.mono`: a coarsening of a balanced partition is balanced.
* `Finpartition.IsBalanced.parts_prodSlice`, `Finpartition.IsBalanced.map_card_parts_prodSlice`: the
  parts of the slice partitions of a balanced partition, and their sizes.
* `Finpartition.IsBalanced.iicOrderIso`: the balanced refinements of `P` are the families of
  balanced partitions of the parts of `P`.
* `Finpartition.balancedComapOrderIso`: relabeling the second coordinates, separately for each first
  coordinate, is an isomorphism of the ordered sets of balanced partitions.
* `Finpartition.nonempty_orderIso_isBalanced_of_card_prodSlice_eq`: the ordered set of balanced
  partitions of a set whose slices all have as many elements as `β` is isomorphic to that of
  `ι × β`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Example 5.5.2(d).
* The definition of balanced partitions follows `EnumerativeCombinatorics.IsBalanced` of
  `EnumerativeCombinatorics/Definitions.lean`. `Finpartition.IsBalanced.mono`, the description of
  the slices of the parts and the case of the coarsest partition follow
  `EnumerativeCombinatorics.RPartition.isBalanced_of_le`,
  `EnumerativeCombinatorics.RPartition.pairSlice_nonempty_disjoint_biUnion` and
  `EnumerativeCombinatorics.RPartition.exists_parts_eq_singleton_univ` of
  `EnumerativeCombinatorics/ExponentialFormula/RPartitionBasic.lean`.
  `Finpartition.IsBalanced.injOn_prodSlice` and `Finpartition.IsBalanced.map_card_parts_prodSlice`
  follow the end of the proof of `EnumerativeCombinatorics.expType_rPartition` of
  `EnumerativeCombinatorics/ExponentialFormula/RPartition.lean`.
  `Finpartition.IsBalanced.iicOrderIso` follows
  `EnumerativeCombinatorics.RPartition.nonempty_orderIso_Iic_pi_balancedPartition` of
  `RPartitionBasic.lean`. `Finpartition.sum_card_prodSlice_parts`,
  `Finpartition.isBalanced_comap_iff`, `Finpartition.balancedComapOrderIso` and
  `Finpartition.nonempty_orderIso_isBalanced_of_card_prodSlice_eq` follow
  `EnumerativeCombinatorics.RPartition.sum_card_pairSlice`,
  `EnumerativeCombinatorics.isBalanced_transport`,
  `EnumerativeCombinatorics.BalancedPartition.transportOrderIso` and
  `EnumerativeCombinatorics.BalancedPartition.nonempty_orderIso_rPartition` of `RPartition.lean`.
  All are by Colin Defant, in the formalization of Stanley's book by Axiom Math (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset

namespace Finpartition

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] {s : Finset (ι × α)}
  {P Q : Finpartition s} {B : Finset (ι × α)}

/-! ### Slice partitions -/

/-- The slices at `i` of the parts of a finite partition are pairwise disjoint. -/
theorem pairwiseDisjoint_prodSlice (P : Finpartition s) (i : ι) :
    (P.parts : Set (Finset (ι × α))).PairwiseDisjoint (·.prodSlice i) :=
  P.pairwiseDisjoint_apply (f := (·.prodSlice i)) (prodSlice_inter · · i) (prodSlice_empty i)

/-- The sizes of the slices at `i` of the parts of a finite partition of `s` add up to the size of
the slice of `s` at `i`. -/
theorem sum_card_prodSlice_parts (P : Finpartition s) (i : ι) :
    ∑ B ∈ P.parts, #(B.prodSlice i) = #(s.prodSlice i) := by
  rw [← card_biUnion (P.pairwiseDisjoint_prodSlice i), ← prodSlice_biUnion]
  exact congrArg (fun t => #(t.prodSlice i)) P.biUnion_parts

/-- The slice partition at `i` of a finite partition `P` of a finite set `s` of pairs: the partition
of the slice of `s` at `i` into the nonempty slices at `i` of the parts of `P`. -/
def prodSlice (P : Finpartition s) (i : ι) : Finpartition (s.prodSlice i) :=
  ofErase (P.parts.image (·.prodSlice i))
    (SupIndep.image <| by
      rw [Function.id_comp]
      exact (P.pairwiseDisjoint_prodSlice i).supIndep)
    (by
      rw [sup_image, Function.id_comp]
      exact P.sup_parts_apply (f := (·.prodSlice i)) (prodSlice_union · · i) (prodSlice_empty i))

/-- The parts of the slice partition at `i` are the nonempty slices of the parts. -/
theorem parts_prodSlice (P : Finpartition s) (i : ι) :
    (P.prodSlice i).parts = (P.parts.image (·.prodSlice i)).erase ∅ :=
  (rfl)

/-- The part of the slice partition at `i` through `x` is the slice of the part through
`(i, x)`. -/
@[simp]
theorem part_prodSlice (P : Finpartition s) (i : ι) (x : α) :
    (P.prodSlice i).part x = (P.part (i, x)).prodSlice i := by
  by_cases hx : (i, x) ∈ s
  · have hmem : x ∈ (P.part (i, x)).prodSlice i := mem_prodSlice.2 (P.mem_part hx)
    refine part_eq_of_mem _ ?_ hmem
    rw [parts_prodSlice]
    exact mem_erase.2 ⟨ne_empty_of_mem hmem, mem_image_of_mem _ (P.part_mem.2 hx)⟩
  · rw [P.part_eq_empty.2 hx, (P.prodSlice i).part_eq_empty.2 (mt mem_prodSlice.1 hx),
      prodSlice_empty]

/-- Taking the slice partition at `i` is monotone for refinement. -/
@[gcongr]
theorem prodSlice_mono (h : P ≤ Q) (i : ι) : P.prodSlice i ≤ Q.prodSlice i :=
  le_iff_forall_part_subset.2 fun x => by
    rw [part_prodSlice, part_prodSlice]
    exact prodSlice_subset_prodSlice (part_mono h _) i

/-- The slice partitions of the coarsest partition are the coarsest partitions. -/
@[simp]
theorem prodSlice_top (i : ι) : (⊤ : Finpartition s).prodSlice i = ⊤ :=
  ext_of_part fun x hx => by
    rw [part_prodSlice, part_top (mem_prodSlice.1 hx), part_top hx]

/-- The slice partitions of the partition into singletons are the partitions into singletons. -/
@[simp]
theorem prodSlice_bot (i : ι) : (⊥ : Finpartition s).prodSlice i = ⊥ :=
  ext_of_part fun x hx => by
    rw [part_prodSlice, part_bot (mem_prodSlice.1 hx), part_bot hx, prodSlice_singleton,
      ite_eq_left rfl]

/-- Taking slice partitions commutes with common refinements. -/
@[simp]
theorem prodSlice_inf (P Q : Finpartition s) (i : ι) :
    (P ⊓ Q).prodSlice i = P.prodSlice i ⊓ Q.prodSlice i :=
  ext_of_part fun x _ => by
    simp only [part_prodSlice, part_inf, prodSlice_inter]

/-! ### Balanced partitions -/

/-- A finite partition of a finite set of pairs is **balanced** when all slices of each part have
the same size. -/
def IsBalanced (P : Finpartition s) : Prop :=
  ∀ B ∈ P.parts, ∀ i j, #(B.prodSlice i) = #(B.prodSlice j)

theorem isBalanced_def : P.IsBalanced ↔ ∀ B ∈ P.parts, ∀ i j, #(B.prodSlice i) = #(B.prodSlice j) :=
  Iff.rfl

/-- Being balanced is decidable when there are finitely many first coordinates. -/
instance instDecidableIsBalanced [Fintype ι] (P : Finpartition s) : Decidable P.IsBalanced :=
  decidable_of_iff _ isBalanced_def.symm

/-- With at most one first coordinate, every finite partition is balanced. -/
theorem IsBalanced.of_subsingleton [Subsingleton ι] (P : Finpartition s) : P.IsBalanced :=
  fun _ _ i j => by rw [Subsingleton.elim i j]

/-- The coarsest partition of `s` is balanced exactly when all slices of `s` have the same size. -/
@[simp]
theorem isBalanced_top_iff :
    (⊤ : Finpartition s).IsBalanced ↔ ∀ i j, #(s.prodSlice i) = #(s.prodSlice j) := by
  refine ⟨fun h i j => ?_, fun h B hB => by rwa [mem_singleton.1 (parts_top_subset _ hB)]⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [prodSlice_empty, prodSlice_empty]
  · exact h s (by rw [parts_top hs.ne_empty, mem_singleton]) i j

/-- The coarsest partition of the set of all pairs is balanced. -/
theorem isBalanced_top_univ [Fintype ι] [Fintype α] :
    (⊤ : Finpartition (univ : Finset (ι × α))).IsBalanced :=
  isBalanced_top_iff.2 fun i j => by rw [prodSlice_univ, prodSlice_univ]

/-- Juxtaposing finite partitions of the parts of `P` gives a balanced partition exactly when all of
them are balanced. -/
@[simp]
theorem isBalanced_bind_iff {R : ∀ B ∈ P.parts, Finpartition B} :
    (P.bind R).IsBalanced ↔ ∀ B hB, (R B hB).IsBalanced :=
  ⟨fun h B hB C hC => h C (mem_bind.2 ⟨B, hB, hC⟩), fun h C hC => by
    obtain ⟨B, hB, hC⟩ := mem_bind.1 hC
    exact h B hB C hC⟩

/-- A refinement `Q` of `P` is balanced exactly when its restrictions to the parts of `P` are. -/
theorem isBalanced_iff_forall_restrict (h : Q ≤ P) :
    Q.IsBalanced ↔ ∀ B (hB : B ∈ P.parts), (Q.restrict (P.le hB)).IsBalanced := by
  rw [← isBalanced_bind_iff, bind_restrict h]

/-- Pulling back along a map that is injective on `s` and preserves first coordinates preserves and
reflects being balanced. -/
theorem isBalanced_comap_iff {β : Type*} [DecidableEq β] {f : ι × α → ι × β}
    (hf : Set.InjOn f s) (hfst : ∀ p ∈ s, (f p).1 = p.1) {R : Finpartition (s.image f)} :
    (R.comap f).IsBalanced ↔ R.IsBalanced := by
  have key : ∀ C ∈ R.parts, ∀ i, #({p ∈ s | f p ∈ C}.prodSlice i) = #(C.prodSlice i) :=
    fun C hC i => by
      rw [← card_prodSlice_image (hf.mono (coe_subset.2 (filter_subset _ _)))
        fun p hp => hfst p (mem_filter.1 hp).1, image_filter_mem_of_mem_parts hC]
  rw [isBalanced_def, isBalanced_def, parts_comap, forall_mem_image]
  exact forall₂_congr fun C hC => forall₂_congr fun i j => by rw [key C hC, key C hC]

/-- Pulling back along a map `f` that is injective on `s` and preserves first coordinates is an
isomorphism, for the refinement order, from the balanced partitions of `f '' s` onto those of
`s`. -/
def balancedComapOrderIso {β : Type*} [DecidableEq β] (f : ι × α → ι × β) (hf : Set.InjOn f s)
    (hfst : ∀ p ∈ s, (f p).1 = p.1) :
    {R : Finpartition (s.image f) // R.IsBalanced} ≃o {Q : Finpartition s // Q.IsBalanced} where
  toFun R := ⟨R.val.comap f, (isBalanced_comap_iff hf hfst).2 R.property⟩
  invFun Q := ⟨Q.val.pushforward f ((comap_bot_eq_bot_iff.2 hf).trans_le bot_le),
    (isBalanced_comap_iff hf hfst).1 (by rw [comap_pushforward]; exact Q.property)⟩
  left_inv _ := Subtype.ext <| pushforward_comap _ _
  right_inv _ := Subtype.ext <| comap_pushforward _
  map_rel_iff' := comap_le_comap_iff

@[simp]
theorem coe_balancedComapOrderIso_apply {β : Type*} [DecidableEq β] (f : ι × α → ι × β)
    (hf : Set.InjOn f s) (hfst : ∀ p ∈ s, (f p).1 = p.1)
    (R : {R : Finpartition (s.image f) // R.IsBalanced}) :
    (balancedComapOrderIso f hf hfst R : Finpartition s) = R.val.comap f :=
  (rfl)

@[simp]
theorem coe_balancedComapOrderIso_symm_apply {β : Type*} [DecidableEq β] (f : ι × α → ι × β)
    (hf : Set.InjOn f s) (hfst : ∀ p ∈ s, (f p).1 = p.1)
    (Q : {Q : Finpartition s // Q.IsBalanced}) :
    ((balancedComapOrderIso f hf hfst).symm Q : Finpartition (s.image f)) =
      Q.val.pushforward f ((comap_bot_eq_bot_iff.2 hf).trans_le bot_le) :=
  (rfl)

/-- If every slice of `s` has as many elements as `β`, then the balanced partitions of `s`, ordered
by refinement, are isomorphic to those of `ι × β`. -/
theorem nonempty_orderIso_isBalanced_of_card_prodSlice_eq {β : Type*} [Fintype ι] [Fintype β]
    [DecidableEq β] (hs : ∀ i, #(s.prodSlice i) = Fintype.card β) :
    Nonempty ({P : Finpartition s // P.IsBalanced} ≃o
      {Q : Finpartition (univ : Finset (ι × β)) // Q.IsBalanced}) := by
  have hcard (i : ι) :
      Fintype.card {p : ι × β // p.1 = i} = Fintype.card {p : s // p.val.1 = i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← card_prodSlice, prodSlice_univ, card_univ,
      ← hs i, card_prodSlice, univ_eq_attach, filter_attach (fun p : ι × α => p.1 = i),
      card_map, card_attach]
  obtain ⟨e, hfst⟩ : ∃ e : ι × β ≃ s, ∀ p, (e p).val.1 = p.1 :=
    ⟨Equiv.ofFiberEquiv fun i => Fintype.equivOfCardEq (hcard i),
      Equiv.ofFiberEquiv_map (g := fun p : s => p.val.1) _⟩
  have he : univ.image (Subtype.val ∘ e) = s := by
    rw [← image_image, image_univ_equiv, univ_eq_attach, attach_image_val]
  rw [← he]
  exact ⟨balancedComapOrderIso _ (Subtype.val_injective.comp e.injective).injOn
    fun p _ => hfst p⟩

namespace IsBalanced

/-- The slices of a part of a balanced partition are nonempty. -/
theorem prodSlice_nonempty (hP : P.IsBalanced) (hB : B ∈ P.parts) (i : ι) :
    (B.prodSlice i).Nonempty := by
  obtain ⟨⟨j, x⟩, hx⟩ := P.nonempty_of_mem_parts hB
  rw [← card_pos, hP B hB i j, card_pos]
  exact ⟨x, mem_prodSlice.2 hx⟩

/-- **A coarsening of a balanced partition is balanced.** -/
theorem mono (hP : P.IsBalanced) (h : P ≤ Q) : Q.IsBalanced := by
  have key : ∀ C ∈ Q.parts, ∀ i,
      #(C.prodSlice i) = ∑ B ∈ P.parts with B ⊆ C, #(B.prodSlice i) := fun C hC i => by
    conv_lhs => rw [← biUnion_filter_subset_eq_of_le h hC, prodSlice_biUnion]
    exact card_biUnion ((P.pairwiseDisjoint_prodSlice i).subset (filter_subset _ _))
  intro C hC i j
  rw [key C hC, key C hC]
  exact sum_congr rfl fun B hB => hP B (mem_filter.1 hB).1 i j

/-- A part of a balanced partition has as many elements as there are first coordinates, times the
size of any of its slices. -/
theorem card_part_eq_mul [Fintype ι] (hP : P.IsBalanced) (hB : B ∈ P.parts) (i : ι) :
    #B = Fintype.card ι * #(B.prodSlice i) := by
  rw [← sum_card_prodSlice, sum_const_nat fun j _ => hP B hB j i, card_univ]

/-- The parts of the slice partitions of a balanced partition are the slices of its parts. -/
theorem parts_prodSlice (hP : P.IsBalanced) (i : ι) :
    (P.prodSlice i).parts = P.parts.image (·.prodSlice i) := by
  rw [Finpartition.parts_prodSlice, erase_eq_of_notMem]
  simpa using fun B hB => (hP.prodSlice_nonempty hB i).ne_empty

/-- Different parts of a balanced partition have different slices at each first coordinate. -/
theorem injOn_prodSlice (hP : P.IsBalanced) (i : ι) :
    Set.InjOn (·.prodSlice i) (P.parts : Set (Finset (ι × α))) :=
  fun _ hB _ hC h =>
    (P.pairwiseDisjoint_prodSlice i).eq_of_le hB hC (hP.prodSlice_nonempty hB i).ne_empty h.le

/-- Every slice partition of a balanced partition has as many parts as the partition. -/
theorem card_parts_prodSlice (hP : P.IsBalanced) (i : ι) : #(P.prodSlice i).parts = #P.parts := by
  rw [hP.parts_prodSlice, card_image_of_injOn (hP.injOn_prodSlice i)]

/-- The sizes of the parts of the slice partition of a balanced partition at `i` are the sizes of
the slices of the parts at any `j`. In particular they do not depend on `i`. -/
theorem map_card_parts_prodSlice (hP : P.IsBalanced) (i j : ι) :
    (P.prodSlice i).parts.val.map card = P.parts.val.map fun B => #(B.prodSlice j) := by
  rw [hP.parts_prodSlice, image_val_of_injOn (hP.injOn_prodSlice i), Multiset.map_map]
  exact Multiset.map_congr rfl fun B hB => hP B hB i j

/-- The balanced refinements of a balanced partition `P` correspond to the families of balanced
partitions of the parts of `P`: a refinement goes to its restrictions to the parts of `P`, and a
family goes to the juxtaposition of its members. -/
def iicOrderIso (hP : P.IsBalanced) :
    Set.Iic (⟨P, hP⟩ : {Q : Finpartition s // Q.IsBalanced}) ≃o
      ((B : P.parts) → {R : Finpartition B.val // R.IsBalanced}) where
  toFun Q B := ⟨P.iicOrderIso ⟨Q.val.val, Q.property⟩ B, by
    rw [iicOrderIso_apply]
    exact (isBalanced_iff_forall_restrict Q.property).1 Q.val.property B B.property⟩
  invFun R := ⟨⟨(P.iicOrderIso.symm fun B => (R B).val).val, by
    rw [coe_iicOrderIso_symm_apply, isBalanced_bind_iff]
    exact fun B hB => (R ⟨B, hB⟩).property⟩, (P.iicOrderIso.symm fun B => (R B).val).property⟩
  left_inv Q := by
    have h := congrArg Subtype.val (P.iicOrderIso.symm_apply_apply ⟨Q.val.val, Q.property⟩)
    exact Subtype.ext (Subtype.ext h)
  right_inv R := funext fun B => Subtype.ext <|
    congrFun (P.iicOrderIso.apply_symm_apply fun B => (R B).val) B
  map_rel_iff' := P.iicOrderIso.le_iff_le

/-- A balanced refinement of `P` corresponds to the family of its restrictions to the parts of
`P`. -/
@[simp]
theorem coe_iicOrderIso_apply (hP : P.IsBalanced)
    (Q : Set.Iic (⟨P, hP⟩ : {Q : Finpartition s // Q.IsBalanced})) (B : P.parts) :
    (hP.iicOrderIso Q B : Finpartition B.val) = Q.val.val.restrict (P.le B.property) :=
  P.iicOrderIso_apply ⟨Q.val.val, Q.property⟩ B

/-- A family of balanced partitions of the parts of `P` corresponds to its juxtaposition. -/
@[simp]
theorem coe_iicOrderIso_symm_apply (hP : P.IsBalanced)
    (R : (B : P.parts) → {R : Finpartition B.val // R.IsBalanced}) :
    ((hP.iicOrderIso.symm R).val : Finpartition s) = P.bind fun B hB => (R ⟨B, hB⟩).val :=
  P.coe_iicOrderIso_symm_apply fun B => (R B).val

end IsBalanced

end Finpartition
