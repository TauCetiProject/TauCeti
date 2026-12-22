/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Surjections and labelled finite partitions

A surjection `f : α → ι` between finite types is the same thing as a partition of `α` into
`#ι` blocks, the fibres of `f`, together with a bijection from its blocks to `ι`. Since a
partition into `#ι` blocks has `#ι!` such labellings, sums over the maps `α → ι` of a
multiplicative weight of the fibres that vanishes on the empty set become `#ι!` times sums
over the partitions of `α` into `#ι` blocks. This is the passage from ordered to unordered set
partitions in the exponential formula of enumerative combinatorics.

## Main declarations

* `Finset.sum_surjective_prod_fiber`: for a weight `w` on finsets of `α` with `w ∅ = 0`, the sum
  of `∏ i, w (f⁻¹ {i})` over the surjections `f : α → ι` equals the sum over all maps.
* `Finpartition.labelMap`: the map `α → ι` sending each point to the label of its block, for a
  labelling of the blocks of a partition of `α` by `ι`.
* `Finpartition.labelledEquivSurjective`: partitions of `α` with a labelling of their blocks by
  `ι` correspond to surjections `α → ι`.
* `Finpartition.factorial_mul_sum_prod_parts_eq_sum_prod_fiber`: for a weight `w` on finsets of
  `α` with `w ∅ = 0`, the sum over the partitions `P` of `α` into `#ι` blocks of
  `∏ B ∈ P.parts, w B`, multiplied by `#ι!`, is the sum over all maps `f : α → ι` of
  `∏ i, w (f⁻¹ {i})`.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, §II.2, pp. 100–104 (labelled sets as sequences up to order).
-/

public section

namespace Finset

/-- Let `w` be a weight on the finsets of `α` vanishing on `∅`. The sum over the surjections
`f : α → ι` of the product of the weights of the fibres of `f` is the same sum over all maps
`α → ι`: a map that is not surjective has an empty fibre. -/
theorem sum_surjective_prod_fiber {α ι M : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] [CommSemiring M] (w : Finset α → M) (hw : w ∅ = 0) :
    ∑ f : {f : α → ι // Function.Surjective f}, ∏ i, w {a | f.val a = i} =
      ∑ f : α → ι, ∏ i, w {a | f a = i} := by
  refine sum_subtype_eq_sum_of_mem univ (fun _ _ => mem_univ _)
    (f := fun f : α → ι => ∏ i, w {a | f a = i}) fun f _ hf => ?_
  obtain ⟨i, hi⟩ := not_forall.1 hf
  refine prod_eq_zero (mem_univ i) ?_
  rw [filter_eq_empty_iff.2 fun a _ ha => hi ⟨a, ha⟩, hw]

end Finset

namespace Finpartition

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- The map `α → ι` sending each point to the label of its block, for a labelling `e` of the
blocks of a partition by `ι`. -/
def labelMap {P : Finpartition (univ : Finset α)} (e : P.parts ≃ ι) (a : α) : ι :=
  e ⟨P.part a, P.part_mem.2 (mem_univ a)⟩

/-- The labelling map sends a point to the label of its block. -/
theorem labelMap_apply {P : Finpartition (univ : Finset α)} (e : P.parts ≃ ι) (a : α) :
    labelMap e a = e ⟨P.part a, P.part_mem.2 (mem_univ a)⟩ := by
  rw [labelMap]

/-- A point has label `i` exactly when it lies in the block labelled `i`. -/
@[simp]
theorem labelMap_eq_iff {P : Finpartition (univ : Finset α)} {e : P.parts ≃ ι} {a : α}
    {i : ι} : labelMap e a = i ↔ a ∈ (e.symm i : Finset α) := by
  rw [labelMap, ← Equiv.eq_symm_apply, ← Subtype.coe_inj]
  exact P.part_eq_iff_mem (e.symm i).property

/-- The fibre of the labelling map over a label is the block carrying that label. -/
theorem filter_labelMap_eq [DecidableEq ι] {P : Finpartition (univ : Finset α)}
    (e : P.parts ≃ ι) (i : ι) :
    ({a | labelMap e a = i} : Finset α) = (e.symm i : Finset α) := by
  ext a
  simp

/-- Every label is hit by the labelling map, since blocks are nonempty. -/
theorem labelMap_surjective {P : Finpartition (univ : Finset α)} (e : P.parts ≃ ι) :
    Function.Surjective (labelMap e) := fun i => by
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts (e.symm i).property
  exact ⟨a, labelMap_eq_iff.2 ha⟩

/-- A partition of `α` into blocks labelled by `ι` is determined by its labelling map. -/
theorem sigma_eq_of_labelMap_eq {P Q : Finpartition (univ : Finset α)} (e : P.parts ≃ ι)
    (e' : Q.parts ≃ ι) (h : labelMap e = labelMap e') :
    (⟨P, e⟩ : Σ P : Finpartition (univ : Finset α), P.parts ≃ ι) = ⟨Q, e'⟩ := by
  classical
  have hblock (i : ι) : (e.symm i : Finset α) = e'.symm i := by
    rw [← filter_labelMap_eq, ← filter_labelMap_eq, h]
  obtain rfl : P = Q := Finpartition.ext <| Finset.ext fun B =>
    ⟨fun hB => by simpa [← hblock] using (e'.symm (e ⟨B, hB⟩)).property,
      fun hB => by simpa [hblock] using (e.symm (e' ⟨B, hB⟩)).property⟩
  have : e = e' := Equiv.symm_bijective.injective <| Equiv.ext fun i => Subtype.ext (hblock i)
  rw [this]

/-- The block of a point in the partition of `α` into the fibres of `f` is its fibre. -/
theorem part_ofSetoid_ker [DecidableEq ι] (f : α → ι) (a : α) :
    (ofSetoid (Setoid.ker f)).part a = ({b | f b = f a} : Finset α) := by
  ext b
  rw [mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  simp [eq_comm]

/-- Every surjection `α → ι` is the labelling map of a partition of `α` labelled by `ι`, namely
of the partition into its fibres. -/
private theorem exists_labelMap_eq [DecidableEq ι] {f : α → ι} (hf : Function.Surjective f) :
    ∃ e : (ofSetoid (Setoid.ker f)).parts ≃ ι, labelMap e = f := by
  set fib : ι → Finset α := fun i => {a | f a = i}
  have hfib_inj : Function.Injective fib := fun i j hij => by
    obtain ⟨a, rfl⟩ := hf i
    have : a ∈ fib (f a) := by simp [fib]
    rw [hij] at this
    simpa [fib] using this
  -- The partition of `α` into the fibres of `f`.
  let P := ofSetoid (Setoid.ker f)
  have hpart (a : α) : P.part a = fib (f a) := part_ofSetoid_ker f a
  have hmem (i : ι) : fib i ∈ P.parts := by
    obtain ⟨a, rfl⟩ := hf i
    exact hpart a ▸ P.part_mem.2 (mem_univ a)
  let g : ι → P.parts := fun i => ⟨fib i, hmem i⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => hfib_inj (congrArg Subtype.val hij), fun B => ?_⟩
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts B.property
    exact ⟨f a, Subtype.ext <| (hpart a).symm.trans (P.part_eq_of_mem B.property ha)⟩
  refine ⟨(Equiv.ofBijective g hg).symm, funext fun a => ?_⟩
  rw [labelMap, Equiv.symm_apply_eq, Equiv.ofBijective_apply]
  exact Subtype.ext (hpart a)

/-- The labelling map is a bijection from labelled partitions onto surjections. -/
private theorem bijective_labelMap :
    Function.Bijective fun x : Σ P : Finpartition (univ : Finset α), P.parts ≃ ι =>
      (⟨labelMap x.2, labelMap_surjective x.2⟩ : {f : α → ι // Function.Surjective f}) := by
  classical
  refine ⟨fun x y h => sigma_eq_of_labelMap_eq x.2 y.2 (congrArg Subtype.val h), fun f => ?_⟩
  obtain ⟨e, h⟩ := exists_labelMap_eq f.property
  exact ⟨⟨_, e⟩, Subtype.ext h⟩

/-- Partitions of `α` with a labelling of their blocks by `ι` correspond to surjections
`α → ι`, by sending a labelled partition to its labelling map. The inverse sends a surjection to
the partition into its fibres, each labelled by its value. -/
noncomputable def labelledEquivSurjective :
    (Σ P : Finpartition (univ : Finset α), P.parts ≃ ι) ≃ {f : α → ι // Function.Surjective f} :=
  Equiv.ofBijective _ bijective_labelMap

@[simp]
theorem labelledEquivSurjective_apply_coe (x : Σ P : Finpartition (univ : Finset α), P.parts ≃ ι) :
    (labelledEquivSurjective x : α → ι) = labelMap x.2 := by
  rw [labelledEquivSurjective, Equiv.ofBijective_apply]

/-- The inverse of `labelledEquivSurjective` sends a surjection to the partition into its
fibres. -/
@[simp]
theorem labelledEquivSurjective_symm_apply_fst [DecidableEq ι]
    (f : {f : α → ι // Function.Surjective f}) :
    (labelledEquivSurjective.symm f).1 = ofSetoid (Setoid.ker (f : α → ι)) := by
  obtain ⟨e, he⟩ := exists_labelMap_eq f.property
  have : labelledEquivSurjective.symm f = ⟨_, e⟩ :=
    (Equiv.symm_apply_eq _).2 <| Subtype.ext <| by rw [labelledEquivSurjective_apply_coe, he]
  rw [this]

/-- The inverse of `labelledEquivSurjective` labels the block of each point `a` by `f a`. -/
@[simp]
theorem labelMap_labelledEquivSurjective_symm (f : {f : α → ι // Function.Surjective f})
    (a : α) : labelMap (labelledEquivSurjective.symm f).2 a = (f : α → ι) a := by
  rw [← labelledEquivSurjective_apply_coe, Equiv.apply_symm_apply]

/-- **Ordered versus unordered set partitions.** Let `w` be a weight on the finsets of `α`
vanishing on `∅`. The sum over the partitions of `α` into `#ι` blocks of the product of the
weights of the blocks, multiplied by `#ι!`, is the sum over all maps `f : α → ι` of the product of
the weights of the fibres of `f`. Only surjective maps contribute on the right, and a surjection
is a partition into `#ι` blocks together with one of its `#ι!` labellings by `ι`. -/
theorem factorial_mul_sum_prod_parts_eq_sum_prod_fiber [Fintype ι] [DecidableEq ι] {M : Type*}
    [CommSemiring M] (w : Finset α → M) (hw : w ∅ = 0) :
    ((Fintype.card ι).factorial : M) *
        ∑ P : Finpartition (univ : Finset α) with #P.parts = Fintype.card ι, ∏ B ∈ P.parts, w B =
      ∑ f : α → ι, ∏ i, w {a | f a = i} := by
  -- Each partition with `#ι` blocks has `#ι!` labellings by `ι`.
  have hlabel (P : Finpartition (univ : Finset α)) (hP : #P.parts = Fintype.card ι) :
      ((Fintype.card ι).factorial : M) * ∏ B ∈ P.parts, w B =
        ∑ _e : P.parts ≃ ι, ∏ B ∈ P.parts, w B := by
    rw [sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hP])),
      Fintype.card_coe, hP]
  rw [mul_sum, sum_congr rfl fun P hP => hlabel P (mem_filter.1 hP).2]
  -- Partitions with a different number of blocks have no labelling by `ι`.
  rw [sum_filter_of_ne fun P _ hP => by
    obtain ⟨e, -, -⟩ := exists_ne_zero_of_sum_ne_zero hP
    rw [← Fintype.card_coe, Fintype.card_congr e],
    ← Fintype.sum_sigma' fun (P : Finpartition (univ : Finset α)) (_ : P.parts ≃ ι) =>
      ∏ B ∈ P.parts, w B]
  -- Only surjections contribute on the right, and labelled partitions correspond to them, the
  -- blocks becoming the fibres.
  rw [← sum_surjective_prod_fiber w hw]
  refine Fintype.sum_equiv labelledEquivSurjective _ _ fun x => ?_
  simp only [labelledEquivSurjective_apply_coe, filter_labelMap_eq]
  rw [← prod_coe_sort, ← x.2.symm.prod_comp]

end Finpartition
