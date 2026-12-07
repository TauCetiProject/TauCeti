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

/-!
# Surjections and labelled finite partitions

A surjection `f : α → ι` between finite types is the same thing as a partition of `α` into
`#ι` blocks, the fibres of `f`, together with a bijection from its blocks to `ι`. Since a
partition into `#ι` blocks has `#ι!` such labellings, sums over the maps `α → ι` of a
multiplicative weight of the fibres become `#ι!` times sums over the partitions of `α` into
`#ι` blocks. This is the passage from ordered to unordered set partitions in the exponential
formula of enumerative combinatorics.

## Main declarations

* `Finpartition.factorial_mul_sum_prod_parts_eq_sum_prod_fiber`: for a weight `w` on finsets of
  `α` with `w ∅ = 0`, the sum over the partitions `P` of `α` into `#ι` blocks of
  `∏ B ∈ P.parts, w B`, multiplied by `#ι!`, is the sum over all maps `f : α → ι` of
  `∏ i, w (f⁻¹ {i})`.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, §II.2, pp. 100–104 (labelled sets as sequences up to order).
-/

public section

namespace Finpartition

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- The map `α → ι` sending each point to the label of its block, for a labelling `e` of the
blocks of a partition by `ι`. -/
private def labelMap {P : Finpartition (univ : Finset α)} (e : P.parts ≃ ι) (a : α) : ι :=
  e ⟨P.part a, P.part_mem.2 (mem_univ a)⟩

/-- The fibre of the labelling map over a label is the block carrying that label. -/
private theorem filter_labelMap_eq [DecidableEq ι] {P : Finpartition (univ : Finset α)}
    (e : P.parts ≃ ι) (i : ι) :
    ({a | labelMap e a = i} : Finset α) = (e.symm i : Finset α) := by
  ext a
  rw [mem_filter, labelMap, ← Equiv.eq_symm_apply, ← Subtype.coe_inj]
  simpa using P.part_eq_iff_mem (e.symm i).property

/-- A partition of `α` into blocks labelled by `ι` is determined by its labelling map. -/
private theorem labelMap_injective {P Q : Finpartition (univ : Finset α)} (e : P.parts ≃ ι)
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

/-- Every surjection `α → ι` is the labelling map of a partition of `α` labelled by `ι`, namely
of the partition into its fibres. -/
private theorem exists_labelMap_eq [Finite ι] {f : α → ι} (hf : Function.Surjective f) :
    ∃ (P : Finpartition (univ : Finset α)) (e : P.parts ≃ ι), labelMap e = f := by
  classical
  have := Fintype.ofFinite ι
  set fib : ι → Finset α := fun i => {a | f a = i}
  have hfib_inj : Function.Injective fib := fun i j hij => by
    obtain ⟨a, rfl⟩ := hf i
    have : a ∈ fib (f a) := by simp [fib]
    rw [hij] at this
    simpa [fib] using this
  let P : Finpartition (univ : Finset α) :=
    ofExistsUnique (univ.image fib) (fun _ _ => subset_univ _)
      (fun a _ => ⟨fib (f a), ⟨mem_image_of_mem _ (mem_univ _), by simp [fib]⟩,
        fun B ⟨hB, haB⟩ => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 hB
          simp only [fib, mem_filter, mem_univ, true_and] at haB
          rw [haB]⟩)
      (fun h => by
        obtain ⟨i, -, hi⟩ := mem_image.1 h
        obtain ⟨a, rfl⟩ := hf i
        simpa [fib] using congrArg (a ∈ ·) hi)
  have hP : P.parts = univ.image fib := rfl
  have hmem (i : ι) : fib i ∈ P.parts := by rw [hP]; exact mem_image_of_mem _ (mem_univ _)
  let g : ι → P.parts := fun i => ⟨fib i, hmem i⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => hfib_inj (congrArg Subtype.val hij), fun B => ?_⟩
    obtain ⟨i, -, hi⟩ := mem_image.1 (hP ▸ B.property : (B : Finset α) ∈ univ.image fib)
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨P, (Equiv.ofBijective g hg).symm, funext fun a => ?_⟩
  rw [labelMap, Equiv.symm_apply_eq]
  refine Subtype.ext ?_
  change P.part a = fib (f a)
  exact P.part_eq_of_mem (hmem (f a)) (by simp [fib])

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
  rw [mul_sum, sum_congr rfl fun P hP => hlabel P (mem_filter.1 hP).2, sum_sigma']
  -- Maps that are not surjective have an empty fibre, so they contribute zero.
  rw [← sum_filter_of_ne (p := Function.Surjective) fun f _ hf => by
    by_contra hsurj
    obtain ⟨i, hi⟩ := not_forall.1 hsurj
    exact hf <| prod_eq_zero (mem_univ i) <| by
      rw [filter_eq_empty_iff.2 fun a _ hai => hi ⟨a, hai⟩, hw]]
  -- The labelling map is a bijection onto the surjections.
  refine sum_bij (fun x _ => labelMap x.2) (fun x _ => ?_) (fun x _ y _ h => ?_) (fun f hf => ?_)
    (fun x _ => ?_)
  · refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
    obtain ⟨a, ha⟩ := x.1.nonempty_of_mem_parts (x.2.symm i).property
    exact ⟨a, by simpa [← filter_labelMap_eq] using ha⟩
  · exact labelMap_injective x.2 y.2 h
  · obtain ⟨P, e, rfl⟩ := exists_labelMap_eq (mem_filter.1 hf).2
    have hP : #P.parts = Fintype.card ι := by
      rw [← Fintype.card_coe, Fintype.card_congr e]
    exact ⟨⟨P, e⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hP⟩, mem_univ _⟩, rfl⟩
  · simp only [filter_labelMap_eq]
    rw [← prod_coe_sort, ← x.2.symm.prod_comp]

end Finpartition
