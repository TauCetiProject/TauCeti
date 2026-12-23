/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Fibre partitions and fibre profiles of maps between finite types

A map `f : α → ι` out of a finite type cuts `α` into its nonempty fibres `f ⁻¹ {i}`. This is the
**fibre partition** `TauCeti.fibrePartition f`. If `ι` is finite too, the sizes of the nonempty
fibres form a multiset `TauCeti.fibreSizes f`; the multiplicity of `j` in it is the number `a_j` of
elements of `ι` with exactly `j` preimages, so it records the **profile** of `f`.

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
* `Finpartition.labelMap`: the map sending each point to the label of its block.
* `Finpartition.labelledEquivMap`: injectively labelled partitions correspond to maps.
* `Finpartition.labelledEquivFibreSizes`: the same with prescribed block sizes and fibre sizes.

## Main results

* `TauCeti.map_card_parts_fibrePartition`: the block sizes of the fibre partition of `f` are the
  fibre sizes of `f`.
* `TauCeti.card_fibrePartition_eq_descFactorial_mul_card`: the number of maps whose fibre partition
  has a given property that fixes its number `k` of blocks is `m(m - 1)⋯(m - k + 1)` times the
  number of partitions with that property.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9, pp. 83 and 87–88.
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

/-- The block of a point in the fibre partition of `f` is its fibre. -/
@[simp]
theorem part_fibrePartition (f : α → ι) (a : α) :
    (fibrePartition f).part a = ({b | f b = f a} : Finset α) := by
  ext b
  rw [fibrePartition, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  simp [eq_comm]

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
  refine ⟨fun h a b => ?_, fun h => Finpartition.ext_of_part fun a _ => by simp [h]⟩
  simpa using congrArg (a ∈ ·.part b) h

/-- The blocks of the fibre partition of `f` are the fibres of `f` over its values. -/
private theorem parts_fibrePartition (f : α → ι) :
    (fibrePartition f).parts = (univ.image f).image fun i => ({a | f a = i} : Finset α) := by
  ext B
  simp

omit [DecidableEq α] in
/-- Distinct values of `f` have distinct fibres. -/
private theorem injOn_fibre (f : α → ι) :
    Set.InjOn (fun i => ({a | f a = i} : Finset α)) (univ.image f : Finset ι) := by
  intro i hi j _ hij
  obtain ⟨a, -, rfl⟩ := mem_image.1 hi
  simpa using congrArg (a ∈ ·) hij

/-- The fibre partition of `f` has as many blocks as `f` has values. -/
@[simp]
theorem card_parts_fibrePartition (f : α → ι) :
    #(fibrePartition f).parts = (Set.range f).ncard := by
  rw [parts_fibrePartition, card_image_of_injOn (injOn_fibre f), ← Set.ncard_coe_finset,
    coe_image, coe_univ, Set.image_univ]

end FibrePartition

section FibreSizes

variable [Fintype ι]

/-- The multiset of the sizes of the nonempty fibres of a map `f` between finite types. The
multiplicity of `j ≠ 0` in it is the number of elements of the target with exactly `j`
preimages. -/
def fibreSizes (f : α → ι) : Multiset ℕ :=
  (univ.val.map fun i => #{a | f a = i}).filter (· ≠ 0)

/-- The definition of the fibre sizes, as the nonzero entries of the list of the sizes of all
fibres. -/
theorem fibreSizes_def (f : α → ι) :
    fibreSizes f = (univ.val.map fun i => #{a | f a = i}).filter (· ≠ 0) := by
  rw [fibreSizes]

/-- The block sizes of the fibre partition of `f` are the fibre sizes of `f`. -/
@[simp]
theorem map_card_parts_fibrePartition [DecidableEq α] (f : α → ι) :
    (fibrePartition f).parts.val.map card = fibreSizes f := by
  have h : ({i | #{a | f a = i} ≠ 0} : Finset ι) = univ.image f := by
    ext i
    simp [filter_eq_empty_iff]
  rw [parts_fibrePartition, image_val_of_injOn (injOn_fibre f), Multiset.map_map, fibreSizes_def,
    Multiset.filter_map, ← h, filter_val]
  simp only [Function.comp_def]

/-- The fibre sizes of a map are positive. -/
theorem pos_of_mem_fibreSizes {f : α → ι} {j : ℕ} (hj : j ∈ fibreSizes f) : 0 < j := by
  rw [fibreSizes_def, Multiset.mem_filter] at hj
  exact Nat.pos_of_ne_zero hj.2

/-- The multiplicity of `j ≠ 0` in the fibre sizes of `f` is the number of elements of the target
with exactly `j` preimages. -/
theorem count_fibreSizes (f : α → ι) {j : ℕ} (hj : j ≠ 0) :
    (fibreSizes f).count j = #{i | #{a | f a = i} = j} := by
  rw [fibreSizes_def, Multiset.count_filter_of_pos (p := (· ≠ 0)) hj, Multiset.count_map]
  simp only [eq_comm, card_def, filter_val]

/-- The fibre sizes of a map add up to the size of its source. -/
@[simp]
theorem sum_fibreSizes (f : α → ι) : (fibreSizes f).sum = Fintype.card α := by
  classical
  rw [← map_card_parts_fibrePartition, ← card_univ, ← (fibrePartition f).sum_card_parts,
    sum_map_val]

/-- A map has as many nonempty fibres as it has values. -/
@[simp]
theorem card_fibreSizes (f : α → ι) : (fibreSizes f).card = (Set.range f).ncard := by
  classical
  rw [← map_card_parts_fibrePartition, Multiset.card_map, card_val, card_parts_fibrePartition]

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
    Function.Injective (labelMap : (P.parts → ι) → α → ι) := fun e e' h => funext fun B => by
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts B.property
  rw [← labelMap_of_mem e ha, h, labelMap_of_mem e' ha]

/-- The labelling map takes exactly the labels as values. -/
@[simp]
theorem range_labelMap {P : Finpartition (univ : Finset α)} (e : P.parts → ι) :
    Set.range (labelMap e) = Set.range e := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun a => ⟨_, (labelMap_apply e a).symm⟩)
    (Set.range_subset_iff.2 fun B => ?_)
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts B.property
  exact ⟨a, labelMap_of_mem e ha⟩

/-- If distinct blocks have distinct labels, the fibres of the labelling map are the blocks. -/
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

/-- The inverse of `labelledEquivMap` sends a map to its fibre partition. -/
@[simp]
theorem labelledEquivMap_symm_apply_fst [DecidableEq ι] (f : α → ι) :
    (labelledEquivMap.symm f).1 = fibrePartition f := by
  rw [← fibrePartition_labelMap (labelledEquivMap.symm f).2.injective, ← labelledEquivMap_apply,
    Equiv.apply_symm_apply]

/-- The inverse of `labelledEquivMap` labels each block by the value of the map on it. -/
theorem labelledEquivMap_symm_apply_snd (f : α → ι) {B : (labelledEquivMap.symm f).1.parts}
    {a : α} (ha : a ∈ B.val) : (labelledEquivMap.symm f).2 B = f a := by
  rw [← labelMap_of_mem (labelledEquivMap.symm f).2 ha, ← labelledEquivMap_apply,
    Equiv.apply_symm_apply]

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
    (labelledEquivSubtype p x : α → ι) = labelMap x.2 :=
  labelledEquivMap_apply ⟨x.1.val, x.2⟩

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

/-- The inverse of `labelledEquivFibreSizes` sends a map to its fibre partition. -/
@[simp]
theorem labelledEquivFibreSizes_symm_apply_fst (f : {f : α → ι // fibreSizes f = μ}) :
    ((labelledEquivFibreSizes μ).symm f).1.val = fibrePartition f.val := by
  rw [← fibrePartition_labelMap ((labelledEquivFibreSizes μ).symm f).2.injective,
    ← labelledEquivFibreSizes_apply_coe, Equiv.apply_symm_apply]

/-- The inverse of `labelledEquivFibreSizes` labels each block by the value of the map on it. -/
theorem labelledEquivFibreSizes_symm_apply_snd (f : {f : α → ι // fibreSizes f = μ})
    {B : ((labelledEquivFibreSizes μ).symm f).1.val.parts} {a : α} (ha : a ∈ B.val) :
    ((labelledEquivFibreSizes μ).symm f).2 B = f.val a := by
  rw [← labelMap_of_mem ((labelledEquivFibreSizes μ).symm f).2 ha,
    ← labelledEquivFibreSizes_apply_coe, Equiv.apply_symm_apply]

end FibreSizes

end Finpartition

namespace TauCeti

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- If all partitions of `α` with property `p` have `k` blocks, the maps `α → ι` whose fibre
partition has property `p` number `m(m - 1)⋯(m - k + 1)` times the number of these partitions,
where `m = #ι`: each of them has that many injective labellings of its blocks by `ι`. -/
theorem card_fibrePartition_eq_descFactorial_mul_card
    (p : Finpartition (univ : Finset α) → Prop) [DecidablePred p] {k : ℕ}
    (hp : ∀ P, p P → #P.parts = k) :
    Nat.card {f : α → ι // p (fibrePartition f)} =
      (Fintype.card ι).descFactorial k * #{P : Finpartition (univ : Finset α) | p P} := by
  rw [← Nat.card_congr (Finpartition.labelledEquivSubtype p), Nat.card_sigma,
    Fintype.sum_congr _ (fun _ => (Fintype.card ι).descFactorial k) fun P => by
      rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_coe, hp _ P.property],
    sum_const, card_univ, Fintype.card_subtype, nsmul_eq_mul, Nat.cast_id, mul_comm]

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
