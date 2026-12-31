/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Setoid
public import TauCeti.Order.Setoid.Partition.Sizes
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Combinatorics.Enumerative.Bell.Setoid
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Fibre partitions and fibre profiles of maps between finite types

A map `f : α → ι` out of a finite type cuts `α` into its nonempty fibres `f ⁻¹ {i}`. This is the
**fibre partition** `TauCeti.fibrePartition f`. If `ι` is finite too, the sizes of the nonempty
fibres form a multiset `TauCeti.fibreSizes f`; the multiplicity of each `j ≠ 0` in it is the number
`a_j` of elements of `ι` with exactly `j` preimages, so it records the **profile** of `f`.

A map is the same thing as its fibre partition together with the injection sending each block to
the value of `f` on it (`Finpartition.labelledEquivMap`). In the other direction, an injective
labelling `e` of the blocks of a partition gives the map `Finpartition.labelMap e` sending each
point to the label of its block. This restricts to a bijection between the maps with fibre sizes
`μ` and the injectively labelled partitions with block sizes `μ`
(`Finpartition.labelledEquivFibreSizes`), so a map with a given profile is built by forming its
blocks first and injecting them into the target second. The number of injections depends only on
the number of blocks, which reduces the count of such maps to a count of set partitions
(`TauCeti.card_fibreSizes_eq_descFactorial_mul_card`).

## Main definitions

* `TauCeti.fibrePartition`: the partition of the source of a map into its nonempty fibres.
* `TauCeti.fibreSizes`: the multiset of the sizes of the nonempty fibres of a map.
* `TauCeti.fibreSizesPartition`: the fibre sizes of a map out of `α`, as a partition of `#α`.
* `Finpartition.labelMap`: the map sending each point to the label of its block.
* `Finpartition.labelledEquivMap`: injectively labelled partitions correspond to maps.
* `Finpartition.labelledEquivFibreSizes`: the same with prescribed block sizes and fibre sizes.

## Main results

* `TauCeti.fibrePartition_eq_blocks_ker` and `TauCeti.fibreSizes_eq_sizes_ker`: the fibre
  partition and the fibre sizes of `f` are the partition `Setoid.blocks` into the classes of the
  kernel of `f` and the multiset `Setoid.sizes` of their sizes.
* `Setoid.sizes_ker_of_surjective` and `Setoid.sizes_eq_map_quotient`: the block sizes of the kernel
  of a surjection, listed by the points of the target, and of any setoid, listed by its classes.
* `TauCeti.fibrePartition_eq_comap_bot`: the fibre partition of `f` is the pullback along `f` of
  the finest partition of its values.
* `TauCeti.map_card_parts_fibrePartition`: the block sizes of the fibre partition of `f` are the
  fibre sizes of `f`.
* `TauCeti.fibrePartition_eq_bot_iff`, `TauCeti.injective_iff_forall_mem_fibreSizes_eq_one`,
  `TauCeti.card_parts_fibrePartition_eq_card_iff` and `TauCeti.card_fibreSizes_eq_card_iff`: a map
  is injective exactly when its fibres are singletons, and surjective exactly when it has as many
  fibres as its target has elements.
* `TauCeti.exists_fibrePartition_eq_iff`: the fibre partitions of the maps `α → ι` are the
  partitions of `α` into at most `#ι` blocks.
* `TauCeti.exists_fibreSizes_eq_iff`: the fibre sizes of the maps `α → ι` are the multisets of at
  most `#ι` positive integers with sum `#α`.
* `TauCeti.card_fibrePartition_eq_descFactorial_mul_card`: the number of maps whose fibre partition
  has a given property that fixes its number `k` of blocks is `m(m - 1)⋯(m - k + 1)` times the
  number of partitions with that property.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9 and (1.96).
* AxiomMath, *EnumerativeCombinatorics* (<https://github.com/AxiomMath/EnumerativeCombinatorics>,
  commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0), by Colin Defant: the files
  `EnumerativeCombinatorics/ExponentialFormula/KerPartition.lean` and
  `EnumerativeCombinatorics/Counting/TwelvefoldWay.lean`, whose `kerPartition`,
  `kerPartition_univ_eq_iff`, `card_parts_kerPartition_univ`, `exists_kerPartition_univ_eq`,
  `sum_map_card_fiber_eq_card` and `fiberPartition` the
  corresponding material here is adapted from.
-/

public section

open Finset

namespace TauCeti

variable {α ι : Type*} [Fintype α] [DecidableEq ι]

section FibrePartition

variable [DecidableEq α]

/-- The partition of a finite type into the nonempty fibres of a map `f`. -/
def fibrePartition (f : α → ι) : Finpartition (univ : Finset α) :=
  haveI : DecidableRel (Setoid.ker f).r := fun a b => decEq (f a) (f b)
  Finpartition.ofSetoid (Setoid.ker f)

/-- The fibre partition of `f` is the partition into the classes of the kernel of `f`. -/
theorem fibrePartition_eq_blocks_ker (f : α → ι) :
    fibrePartition f = (Setoid.ker f).blocks := by
  rw [fibrePartition]
  exact (Setoid.blocks_def _).symm

/-- The fibre partition of `f` is the pullback along `f` of the finest partition of the set of
values of `f`. -/
theorem fibrePartition_eq_comap_bot (f : α → ι) :
    fibrePartition f = (⊥ : Finpartition (univ.image f)).comap f := by
  refine Finpartition.ext_of_part fun a ha => ?_
  ext b
  rw [fibrePartition, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def,
    Finpartition.part_comap_bot ha, mem_filter_univ, eq_comm]

/-- The block of a point in the fibre partition of `f` is its fibre. -/
@[simp]
theorem part_fibrePartition (f : α → ι) (a : α) :
    (fibrePartition f).part a = ({b | f b = f a} : Finset α) := by
  rw [fibrePartition_eq_comap_bot, Finpartition.part_comap_bot (mem_univ a)]

/-- The blocks of the fibre partition of `f` are the fibres of `f` through the points of the
source. -/
@[simp]
theorem mem_parts_fibrePartition {f : α → ι} {B : Finset α} :
    B ∈ (fibrePartition f).parts ↔ ∃ a, ({b | f b = f a} : Finset α) = B := by
  simp_rw [← part_fibrePartition]
  exact ⟨fun hB => by simpa using (fibrePartition f).part_surjOn hB,
    fun ⟨a, ha⟩ => ha ▸ (fibrePartition f).part_mem.2 (mem_univ a)⟩

/-- A map is constant on every block of its fibre partition. -/
theorem apply_eq_of_mem_parts_fibrePartition {f : α → ι} {B : Finset α}
    (hB : B ∈ (fibrePartition f).parts) {a b : α} (ha : a ∈ B) (hb : b ∈ B) : f a = f b := by
  obtain ⟨c, rfl⟩ := mem_parts_fibrePartition.1 hB
  exact (mem_filter_univ _).1 ha |>.trans ((mem_filter_univ _).1 hb).symm

/-- Two maps, possibly with different targets, have the same fibre partition exactly when they
identify the same pairs of points. -/
theorem fibrePartition_eq_iff {κ : Type*} [DecidableEq κ] {f : α → ι} {g : α → κ} :
    fibrePartition f = fibrePartition g ↔ ∀ a b, f a = f b ↔ g a = g b := by
  simp_rw [fibrePartition_eq_blocks_ker, Setoid.blocks_inj, Setoid.ext_iff, Setoid.ker_def]

/-- The fibre partition of `f` has as many blocks as `f` has values. -/
@[simp]
theorem card_parts_fibrePartition (f : α → ι) :
    #(fibrePartition f).parts = (Set.range f).ncard := by
  rw [fibrePartition_eq_comap_bot, Finpartition.card_parts_comap, Finpartition.card_bot,
    ← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]

/-- A map has the partition into singletons as its fibre partition exactly when it is
injective. -/
@[simp]
theorem fibrePartition_eq_bot_iff {f : α → ι} : fibrePartition f = ⊥ ↔ Function.Injective f := by
  rw [fibrePartition_eq_comap_bot, Finpartition.comap_bot_eq_bot_iff, coe_univ, Set.injOn_univ]

variable [Fintype ι]

/-- The fibre partition of a map into a finite type `ι` has at most `#ι` blocks. -/
theorem card_parts_fibrePartition_le (f : α → ι) :
    #(fibrePartition f).parts ≤ Fintype.card ι := by
  rw [card_parts_fibrePartition, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- The fibre partition of a map into a finite type `ι` has `#ι` blocks exactly when the map is
surjective. -/
theorem card_parts_fibrePartition_eq_card_iff {f : α → ι} :
    #(fibrePartition f).parts = Fintype.card ι ↔ Function.Surjective f := by
  rw [card_parts_fibrePartition, ← Nat.card_eq_fintype_card, ← Set.eq_univ_iff_ncard,
    Set.range_eq_univ]

end FibrePartition

section FibreSizes

variable [Fintype ι]

/-- The multiset of the sizes of the nonempty fibres of a map `f` between finite types. The
multiplicity of `j ≠ 0` in it is the number of elements of the target with exactly `j`
preimages. -/
def fibreSizes (f : α → ι) : Multiset ℕ :=
  (univ.val.map fun i => #{a | f a = i}).filter (· ≠ 0)

/-- The definition of the fibre sizes, as the nonzero entries of the multiset of the sizes of
all fibres. -/
theorem fibreSizes_def (f : α → ι) :
    fibreSizes f = (univ.val.map fun i => #{a | f a = i}).filter (· ≠ 0) := by
  rw [fibreSizes]

/-- The block sizes of the fibre partition of `f` are the fibre sizes of `f`. -/
@[simp]
theorem map_card_parts_fibrePartition [DecidableEq α] (f : α → ι) :
    (fibrePartition f).parts.val.map card = fibreSizes f := by
  have h : ({i | #{a | f a = i} ≠ 0} : Finset ι) = univ.image f := by
    ext i
    rw [mem_filter_univ, fiber_card_ne_zero_iff_mem_image]
  rw [fibrePartition_eq_comap_bot, Finpartition.parts_comap,
    image_val_of_injOn (Finpartition.filter_mem_injOn_parts _), Finpartition.parts_bot, map_val,
    Multiset.map_map, Multiset.map_map, fibreSizes_def, Multiset.filter_map, ← h, filter_val]
  simp [Function.comp_def]

/-- The fibre sizes of `f` are the sizes of the classes of the kernel of `f`. -/
theorem fibreSizes_eq_sizes_ker (f : α → ι) : fibreSizes f = (Setoid.ker f).sizes := by
  classical
  rw [Setoid.sizes_def, ← fibrePartition_eq_blocks_ker, map_card_parts_fibrePartition]

omit [DecidableEq ι] in
/-- The block sizes of the kernel of a surjection are the sizes of all its fibres. -/
theorem _root_.Setoid.sizes_ker_of_surjective {α : Type*} [Finite α] {g : α → ι}
    (hg : Function.Surjective g) :
    (Setoid.ker g).sizes = univ.val.map fun i => Nat.card {a // g a = i} := by
  classical
  let _ := Fintype.ofFinite α
  rw [← fibreSizes_eq_sizes_ker, fibreSizes_def, Multiset.filter_eq_self.2]
  · simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · simp only [Multiset.mem_map, forall_exists_index, and_imp]
    rintro _ i - rfl
    obtain ⟨a, rfl⟩ := hg i
    exact card_ne_zero_of_mem (mem_filter_univ a |>.2 rfl)

/-- The block sizes of a setoid on a finite type, listed by its classes. -/
theorem _root_.Setoid.sizes_eq_map_quotient {α : Type*} [Finite α] (p : Setoid α)
    [Fintype (Quotient p)] :
    p.sizes = univ.val.map fun x : Quotient p => Nat.card {a // Quotient.mk p a = x} := by
  classical
  calc
    p.sizes = (Setoid.ker (Quotient.mk p)).sizes := by rw [p.ker_mk_eq]
    _ = _ := Setoid.sizes_ker_of_surjective Quotient.mk_surjective

/-- The fibre sizes of `f` are the nonzero numbers of preimages of elements of the target. -/
@[simp]
theorem mem_fibreSizes {f : α → ι} {j : ℕ} :
    j ∈ fibreSizes f ↔ j ≠ 0 ∧ ∃ i, #{a | f a = i} = j := by
  simp [fibreSizes_def, and_comm]

/-- The fibre sizes of a map are positive. -/
theorem pos_of_mem_fibreSizes {f : α → ι} {j : ℕ} (hj : j ∈ fibreSizes f) : 0 < j :=
  Nat.pos_of_ne_zero (mem_fibreSizes.1 hj).1

/-- The multiplicity of `j ≠ 0` in the fibre sizes of `f` is the number of elements of the target
with exactly `j` preimages. -/
theorem count_fibreSizes (f : α → ι) {j : ℕ} (hj : j ≠ 0) :
    (fibreSizes f).count j = #{i | #{a | f a = i} = j} := by
  rw [fibreSizes_def, Multiset.count_filter_of_pos (p := (· ≠ 0)) hj, Multiset.count_map]
  simp only [eq_comm, card_def, filter_val]

/-- A multiset of positive integers is the multiset of fibre sizes of `f` exactly when the
multiplicity in it of each `j ≠ 0` is the number of elements of the target with exactly `j`
preimages. -/
theorem fibreSizes_eq_iff {f : α → ι} {μ : Multiset ℕ} (hμ : 0 ∉ μ) :
    fibreSizes f = μ ↔ ∀ j ≠ 0, #{i | #{a | f a = i} = j} = μ.count j := by
  refine Multiset.ext.trans (forall_congr' fun j => ?_)
  obtain rfl | hj := eq_or_ne j 0
  · simp [Multiset.count_eq_zero_of_notMem, hμ]
  · simp [count_fibreSizes f hj, hj]

/-- The fibre sizes of a map add up to the size of its source. -/
@[simp]
theorem sum_fibreSizes (f : α → ι) : (fibreSizes f).sum = Fintype.card α := by
  classical
  rw [← map_card_parts_fibrePartition, ← card_univ, ← (fibrePartition f).sum_card_parts,
    sum_map_val]

/-- The fibre sizes of a map out of `α`, as a partition of the integer `#α`. -/
def fibreSizesPartition (f : α → ι) : (Fintype.card α).Partition where
  parts := fibreSizes f
  parts_pos := pos_of_mem_fibreSizes
  parts_sum := sum_fibreSizes f

/-- The parts of `fibreSizesPartition f` are the fibre sizes of `f`. -/
@[simp]
theorem fibreSizesPartition_parts (f : α → ι) : (fibreSizesPartition f).parts = fibreSizes f := by
  rw [fibreSizesPartition]

/-- A map has as many nonempty fibres as it has values. -/
@[simp]
theorem card_fibreSizes (f : α → ι) : (fibreSizes f).card = (Set.range f).ncard := by
  classical
  rw [← map_card_parts_fibrePartition, Multiset.card_map, card_val, card_parts_fibrePartition]

/-- A map into `ι` has at most `#ι` fibre sizes. -/
theorem card_fibreSizes_le (f : α → ι) : (fibreSizes f).card ≤ Fintype.card ι := by
  rw [card_fibreSizes, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- A map into `ι` has `#ι` fibre sizes exactly when it is surjective. -/
theorem card_fibreSizes_eq_card_iff {f : α → ι} :
    (fibreSizes f).card = Fintype.card ι ↔ Function.Surjective f := by
  rw [card_fibreSizes, ← Nat.card_eq_fintype_card, ← Set.eq_univ_iff_ncard, Set.range_eq_univ]

/-- A map is injective exactly when all its fibre sizes are `1`. -/
theorem injective_iff_forall_mem_fibreSizes_eq_one {f : α → ι} :
    Function.Injective f ↔ ∀ j ∈ fibreSizes f, j = 1 := by
  classical
  rw [← fibrePartition_eq_bot_iff, Finpartition.eq_bot_iff_forall_card_eq_one,
    ← map_card_parts_fibrePartition]
  simp only [Multiset.forall_mem_map_iff, mem_val]

/-- Maps with the same multiset of values have the same fibre sizes. -/
theorem fibreSizes_eq_of_map_univ_eq {f g : α → ι} (h : univ.val.map f = univ.val.map g) :
    fibreSizes f = fibreSizes g := by
  simp_rw [fibreSizes_def, ← Function.occCount_eq_card_filter, Function.occCount_eq_count_map_univ,
    h]

/-- Maps with the same fibre partition have the same fibre sizes. -/
theorem fibreSizes_eq_of_fibrePartition_eq [DecidableEq α] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : α → ι} {g : α → κ} (h : fibrePartition f = fibrePartition g) :
    fibreSizes f = fibreSizes g := by
  rw [← map_card_parts_fibrePartition, h, map_card_parts_fibrePartition]

end FibreSizes

end TauCeti

namespace Finpartition

open TauCeti

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- The map `α → ι` sending each point to the label of its block, for a labelling `e` of the
blocks of a partition by elements of `ι`. -/
def labelMap {P : Finpartition (univ : Finset α)} (e : P.parts → ι) (a : α) : ι :=
  e (P.partOf (mem_univ a))

/-- The labelling map sends a point to the label of its block. -/
theorem labelMap_apply {P : Finpartition (univ : Finset α)} (e : P.parts → ι) (a : α) :
    labelMap e a = e (P.partOf (mem_univ a)) := by
  rw [labelMap]

/-- The labelling map sends every point of a block to the label of that block. -/
theorem labelMap_of_mem {P : Finpartition (univ : Finset α)} (e : P.parts → ι) {B : P.parts}
    {a : α} (ha : a ∈ B.val) : labelMap e a = e B := by
  rw [labelMap, (P.partOf_eq_iff _).2 ha]

/-- A labelling of the blocks of a fixed partition is determined by its labelling map. -/
theorem labelMap_injective (P : Finpartition (univ : Finset α)) :
    Function.Injective (labelMap : (P.parts → ι) → α → ι) :=
  P.partOf_surjective.injective_comp_right

/-- The labelling map takes exactly the labels as values. -/
@[simp]
theorem range_labelMap {P : Finpartition (univ : Finset α)} (e : P.parts → ι) :
    Set.range (labelMap e) = Set.range e :=
  P.partOf_surjective.range_comp e

/-- If distinct blocks have distinct labels, the fibres of the labelling map are the blocks. -/
@[simp]
theorem fibrePartition_labelMap [DecidableEq ι] {P : Finpartition (univ : Finset α)}
    {e : P.parts → ι} (he : Function.Injective e) : fibrePartition (labelMap e) = P := by
  refine ext_of_part fun a _ => ?_
  ext b
  rw [part_fibrePartition, mem_filter_univ, labelMap_apply, labelMap_apply, he.eq_iff,
    partOf_eq_iff, coe_partOf]

/-- Every map is the labelling map of its fibre partition, with each block labelled by the value
of the map on it. -/
private theorem exists_labelMap_eq [DecidableEq ι] (f : α → ι) :
    ∃ e : (fibrePartition f).parts ↪ ι, labelMap e = f := by
  choose a ha using fun B : (fibrePartition f).parts =>
    (fibrePartition f).nonempty_of_mem_parts B.property
  refine ⟨⟨fun B => f (a B), fun B C h => ?_⟩, funext fun b => ?_⟩
  · -- The blocks `B` and `C` are the fibres through `a B` and `a C`, which have the same value.
    rw [← ((fibrePartition f).partOf_eq_iff (mem_univ _)).2 (ha B),
      ← ((fibrePartition f).partOf_eq_iff (mem_univ _)).2 (ha C)]
    exact Subtype.ext (by simp only [coe_partOf, part_fibrePartition, h])
  · rw [labelMap_apply]
    exact apply_eq_of_mem_parts_fibrePartition (Subtype.property _) (ha _) (mem_partOf _ _)

/-- An injectively labelled partition is determined by its labelling map. -/
private theorem bijective_labelMap : Function.Bijective
    fun x : Σ P : Finpartition (univ : Finset α), P.parts ↪ ι => labelMap x.2 := by
  classical
  refine ⟨fun ⟨P, e⟩ ⟨Q, e'⟩ h => ?_, fun f => ?_⟩
  · dsimp only at h
    obtain rfl : P = Q := by
      rw [← fibrePartition_labelMap e.injective, h, fibrePartition_labelMap e'.injective]
    rw [DFunLike.coe_injective (labelMap_injective P h)]
  · obtain ⟨e, he⟩ := exists_labelMap_eq f
    exact ⟨⟨_, e⟩, he⟩

/-- **Fibre decomposition.** Partitions of `α` with an injective labelling of their blocks by `ι`
correspond to maps `α → ι`, by sending a labelled partition to its labelling map. The inverse
sends a map to its fibre partition, each block labelled by the value of the map on it. -/
noncomputable def labelledEquivMap :
    (Σ P : Finpartition (univ : Finset α), P.parts ↪ ι) ≃ (α → ι) :=
  Equiv.ofBijective _ bijective_labelMap

@[simp]
theorem labelledEquivMap_apply (x : Σ P : Finpartition (univ : Finset α), P.parts ↪ ι) :
    labelledEquivMap x = labelMap x.2 := by
  rw [labelledEquivMap, Equiv.ofBijective_apply]

/-- A map is the labelling map of the labelled partition that the inverse of `labelledEquivMap`
assigns to it. -/
@[simp]
theorem labelMap_labelledEquivMap_symm (f : α → ι) : labelMap (labelledEquivMap.symm f).2 = f := by
  rw [← labelledEquivMap_apply, Equiv.apply_symm_apply]

/-- The inverse of `labelledEquivMap` sends a map to its fibre partition. -/
@[simp]
theorem labelledEquivMap_symm_apply_fst [DecidableEq ι] (f : α → ι) :
    (labelledEquivMap.symm f).1 = fibrePartition f := by
  rw [← fibrePartition_labelMap (labelledEquivMap.symm f).2.injective,
    labelMap_labelledEquivMap_symm]

/-- The inverse of `labelledEquivMap` labels each block by the value of the map on it. -/
theorem labelledEquivMap_symm_apply_snd (f : α → ι) {B : (labelledEquivMap.symm f).1.parts}
    {a : α} (ha : a ∈ B.val) : (labelledEquivMap.symm f).2 B = f a := by
  rw [← labelMap_of_mem (labelledEquivMap.symm f).2 ha, labelMap_labelledEquivMap_symm]

/-- The fibre decomposition for the maps whose fibre partition has a given property `p`: they
correspond to the partitions with property `p` with an injective labelling of their blocks. -/
private noncomputable def labelledEquivSubtype [DecidableEq ι]
    (p : Finpartition (univ : Finset α) → Prop) :
    (Σ P : {P : Finpartition (univ : Finset α) // p P}, P.val.parts ↪ ι) ≃
      {f : α → ι // p (fibrePartition f)} :=
  (Equiv.subtypeSigmaEquiv _ p).symm.trans <| labelledEquivMap.subtypeEquiv fun x => by
    rw [labelledEquivMap_apply, fibrePartition_labelMap x.2.injective]

private theorem labelledEquivSubtype_apply_coe [DecidableEq ι]
    {p : Finpartition (univ : Finset α) → Prop}
    (x : Σ P : {P : Finpartition (univ : Finset α) // p P}, P.val.parts ↪ ι) :
    (labelledEquivSubtype p x : α → ι) = labelMap x.2 := by
  rw [labelledEquivSubtype, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  -- `Equiv.subtypeSigmaEquiv` has no apply lemmas: by definition, its inverse sends `x` to the
  -- pair `⟨x.1.val, x.2⟩`.
  exact labelledEquivMap_apply ⟨x.1.val, x.2⟩

section FibreSizes

variable [Fintype ι] [DecidableEq ι] {μ : Multiset ℕ}

/-- **Profile refinement** of the fibre decomposition `Finpartition.labelledEquivMap`: for every
multiset `μ`, the partitions of `α` with block sizes `μ` and an injective labelling of their blocks
by `ι` correspond to the maps `α → ι` with fibre sizes `μ`. -/
noncomputable def labelledEquivFibreSizes (μ : Multiset ℕ) :
    (Σ P : {P : Finpartition (univ : Finset α) // P.parts.val.map card = μ}, P.val.parts ↪ ι) ≃
      {f : α → ι // fibreSizes f = μ} :=
  (labelledEquivSubtype _).trans <| Equiv.subtypeEquivRight fun f => by
    rw [map_card_parts_fibrePartition]

@[simp]
theorem labelledEquivFibreSizes_apply_coe
    (x : Σ P : {P : Finpartition (univ : Finset α) // P.parts.val.map card = μ}, P.val.parts ↪ ι) :
    (labelledEquivFibreSizes μ x : α → ι) = labelMap x.2 := by
  rw [labelledEquivFibreSizes, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    labelledEquivSubtype_apply_coe]

/-- A map with fibre sizes `μ` is the labelling map of the labelled partition that the inverse of
`labelledEquivFibreSizes` assigns to it. -/
@[simp]
theorem labelMap_labelledEquivFibreSizes_symm (f : {f : α → ι // fibreSizes f = μ}) :
    labelMap ((labelledEquivFibreSizes μ).symm f).2 = f.val := by
  rw [← labelledEquivFibreSizes_apply_coe, Equiv.apply_symm_apply]

/-- The inverse of `labelledEquivFibreSizes` sends a map to its fibre partition. -/
@[simp]
theorem labelledEquivFibreSizes_symm_apply_fst (f : {f : α → ι // fibreSizes f = μ}) :
    ((labelledEquivFibreSizes μ).symm f).1.val = fibrePartition f.val := by
  rw [← fibrePartition_labelMap ((labelledEquivFibreSizes μ).symm f).2.injective,
    labelMap_labelledEquivFibreSizes_symm]

/-- The inverse of `labelledEquivFibreSizes` labels each block by the value of the map on it. -/
theorem labelledEquivFibreSizes_symm_apply_snd (f : {f : α → ι // fibreSizes f = μ})
    {B : ((labelledEquivFibreSizes μ).symm f).1.val.parts} {a : α} (ha : a ∈ B.val) :
    ((labelledEquivFibreSizes μ).symm f).2 B = f.val a := by
  rw [← labelMap_of_mem ((labelledEquivFibreSizes μ).symm f).2 ha,
    labelMap_labelledEquivFibreSizes_symm]

end FibreSizes

end Finpartition

namespace TauCeti

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- A partition of `α` is the fibre partition of a map `α → ι` exactly when it has at most `#ι`
blocks. -/
theorem exists_fibrePartition_eq_iff {P : Finpartition (univ : Finset α)} :
    (∃ f : α → ι, fibrePartition f = P) ↔ #P.parts ≤ Fintype.card ι := by
  refine ⟨?_, fun hP => ?_⟩
  · rintro ⟨f, rfl⟩
    exact card_parts_fibrePartition_le f
  -- Label the blocks of `P` injectively by elements of `ι`.
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P.parts) (β := ι)
    (by rwa [Fintype.card_coe])
  exact ⟨Finpartition.labelMap e, Finpartition.fibrePartition_labelMap e.injective⟩

omit [DecidableEq α] in
/-- A multiset `μ` consists of the fibre sizes of a map `α → ι` exactly when its entries are
positive, add up to `#α`, and number at most `#ι`. -/
theorem exists_fibreSizes_eq_iff {μ : Multiset ℕ} :
    (∃ f : α → ι, fibreSizes f = μ) ↔
      0 ∉ μ ∧ μ.sum = Fintype.card α ∧ μ.card ≤ Fintype.card ι := by
  classical
  refine ⟨?_, fun ⟨h0, hsum, hcard⟩ => ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun h => (pos_of_mem_fibreSizes h).ne rfl, sum_fibreSizes f, card_fibreSizes_le f⟩
  -- A partition with block sizes `μ` has at most `#ι` blocks, so it is a fibre partition.
  obtain ⟨p, rfl⟩ := Setoid.exists_sizes_eq_iff.2 ⟨h0, hsum.trans Nat.card_eq_fintype_card.symm⟩
  rw [Setoid.sizes_def, Multiset.card_map, card_val] at hcard
  obtain ⟨f, hf⟩ := exists_fibrePartition_eq_iff.2 hcard
  exact ⟨f, by rw [← map_card_parts_fibrePartition, hf, Setoid.sizes_def]⟩

/-- If all partitions of `α` with property `p` have `k` blocks, the maps `α → ι` whose fibre
partition has property `p` number `m(m - 1)⋯(m - k + 1)` times the number of these partitions,
where `m = #ι`: each of them has that many injective labellings of its blocks by `ι`. -/
theorem card_fibrePartition_eq_descFactorial_mul_card
    (p : Finpartition (univ : Finset α) → Prop) [DecidablePred p] {k : ℕ}
    (hp : ∀ P, p P → #P.parts = k) :
    Nat.card {f : α → ι // p (fibrePartition f)} =
      (Fintype.card ι).descFactorial k * #{P : Finpartition (univ : Finset α) | p P} := by
  -- Each partition with property `p` has `m(m - 1)⋯(m - k + 1)` injective labellings.
  have h (P : {P : Finpartition (univ : Finset α) // p P}) :
      Nat.card (P.val.parts ↪ ι) = (Fintype.card ι).descFactorial k := by
    simp [Fintype.card_embedding_eq, hp _ P.property]
  rw [← Nat.card_congr (Finpartition.labelledEquivSubtype p), Nat.card_sigma,
    Fintype.sum_congr _ _ h]
  simp [Fintype.card_subtype, mul_comm]

/-- The maps `α → ι` with fibre sizes `μ` number `m(m - 1)⋯(m - k + 1)` times the number of
partitions of `α` with block sizes `μ`, where `m = #ι` and `k` is the number of elements
of `μ`. -/
theorem card_fibreSizes_eq_descFactorial_mul_card (μ : Multiset ℕ) :
    Nat.card {f : α → ι // fibreSizes f = μ} =
      (Fintype.card ι).descFactorial μ.card *
        #{P : Finpartition (univ : Finset α) | P.parts.val.map card = μ} := by
  simp_rw [← map_card_parts_fibrePartition]
  exact card_fibrePartition_eq_descFactorial_mul_card (fun P => P.parts.val.map card = μ)
    fun P hP => by rw [← hP, Multiset.card_map, card_val]

end TauCeti
