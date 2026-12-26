/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Basic

import Mathlib.Order.CountableDenseLinearOrder

/-!
# Comparison patterns of a stack

For a point `z = (x, s)` of the cylinder `X × α` over a stack `θ₀ < ⋯ < θₖ₋₁`, the function
`i ↦ compare s (θ i x)` records whether the height `s` lies below, on or above each section over
`x`. This comparison pattern determines the cell containing the point: on section `l` it is
`i ↦ compare l i`, and on sector `j` it is `.gt` at the sections below the sector and `.lt` at
the others. In particular the pattern of a cell does not depend on the base point.

When the values lie in a dense linear order without endpoints, every cell lies over the whole
base, so every pattern that occurs over one point of the base occurs over every point
(`TauCeti.exists_forall_compare_eq`). A set of points cut out by a condition on comparison
patterns is the union of the sections and sectors whose patterns satisfy the condition
(`TauCeti.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet`). This decomposes regions bounded
by sections of the stack, such as the points strictly between two sections, into cells. Sets whose
membership only depends on the comparison pattern therefore cover the cylinder, or are pairwise
disjoint, as soon as they do so on a single fiber.

## Main declarations

* `TauCeti.mem_sectionSet_iff_forall_compare`, `TauCeti.mem_sectorSet_iff_forall_compare`: the
  comparison patterns of the sections and the sectors.
* `TauCeti.exists_forall_compare_eq`: a comparison pattern over one point of the base occurs over
  every point.
* `TauCeti.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet`: the set of points whose
  comparison pattern satisfies a condition is a union of sections and sectors.
* `TauCeti.setOf_mem_Ioo_eq_biUnion_sectionSet_union_biUnion_sectorSet` and its variants for the
  other intervals: the explicit sections and sectors making up a region between sections.
* `TauCeti.iUnion_eq_univ_of_forall_mk_mem_iUnion`,
  `TauCeti.pairwise_disjoint_of_pairwise_disjoint_preimage_mk`: lifting fiber coverings and
  disjointness.
-/

public section

open Function Set

namespace TauCeti

variable {X α : Type*} {k : ℕ} [LinearOrder α] {θ : Fin k → X → α}

/-- A point lies in sector `j` exactly when its height lies above the sections below the sector
and below all other sections. -/
theorem mem_sectorSet_iff_forall_compare {j : Fin (k + 1)} {z : X × α} :
    z ∈ sectorSet θ j ↔ ∀ i, compare z.2 (θ i z.1) = if i.castSucc < j then .gt else .lt := by
  rw [mem_sectorSet]
  refine ⟨fun hz i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · split_ifs with hi
    · exact compare_gt_iff_gt.2 (hz.1 i hi)
    · exact compare_lt_iff_lt.2 (hz.2 i (not_lt.1 hi))
  · simpa [hi, compare_gt_iff_gt] using h i
  · simpa [not_lt.2 hi, compare_lt_iff_lt] using h i

/-- If the stack is strictly increasing over the base point of `z`, then `z` lies on section `l`
exactly when its height compares with every section as `l` compares with its index. -/
theorem mem_sectionSet_iff_forall_compare {l : Fin k} {z : X × α}
    (hθ : StrictMono fun i ↦ θ i z.1) :
    z ∈ sectionSet θ l ↔ ∀ i, compare z.2 (θ i z.1) = compare l i := by
  refine ⟨fun hz i ↦ ?_, fun h ↦ ?_⟩
  · rw [← mem_sectionSet.1 hz, ← cmp_eq_compare, ← cmp_eq_compare, hθ.cmp_map_eq]
  · exact mem_sectionSet.2 (compare_eq_iff_eq.1 ((h l).trans (compare_eq_iff_eq.2 rfl))).symm

/-- **Comparison patterns lift along the base.** If the stack is strictly increasing over `x` and
over `y`, with values in a dense linear order without endpoints, every way in which a height `s`
compares with the sections over `y` is realised by some height `t` over `x`. -/
theorem exists_forall_compare_eq [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {x y : X}
    (hx : StrictMono fun i ↦ θ i x) (hy : StrictMono fun i ↦ θ i y) (s : α) :
    ∃ t, ∀ i, compare t (θ i x) = compare s (θ i y) := by
  have : Nonempty α := ⟨s⟩
  -- The sections over `y` and over `x` are in the same order, so `θ i y ↦ θ i x` is a finite
  -- partial isomorphism, which extends to `s`.
  let f : Order.PartialIso α α := ⟨Finset.univ.image fun i ↦ (θ i y, θ i x), by
    simp [hx.cmp_map_eq, hy.cmp_map_eq]⟩
  obtain ⟨t, ht⟩ := f.exists_across s
  refine ⟨t, fun i ↦ ?_⟩
  rw [← cmp_eq_compare, ← cmp_eq_compare, cmp_eq_cmp_symm,
    ← ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

/-- For a pointwise strictly increasing stack, the set of points whose comparison pattern with
the sections satisfies `Φ` is the union of the sections `l` with `Φ (compare l ·)` and the
sectors whose comparison pattern satisfies `Φ`. -/
theorem setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    (Φ : (Fin k → Ordering) → Prop) :
    {z : X × α | Φ fun i ↦ compare z.2 (θ i z.1)} =
      (⋃ l ∈ {l : Fin k | Φ fun i ↦ compare l i}, sectionSet θ l) ∪
        ⋃ j ∈ {j : Fin (k + 1) | Φ fun i ↦ if i.castSucc < j then .gt else .lt},
          sectorSet θ j := by
  ext z
  have hsec {l : Fin k} (hl : z ∈ sectionSet θ l) :
      (fun i ↦ compare z.2 (θ i z.1)) = fun i ↦ compare l i :=
    funext ((mem_sectionSet_iff_forall_compare (hθ z.1)).1 hl)
  have hsec' {j : Fin (k + 1)} (hj : z ∈ sectorSet θ j) :
      (fun i ↦ compare z.2 (θ i z.1)) = fun i ↦ if i.castSucc < j then .gt else .lt :=
    funext (mem_sectorSet_iff_forall_compare.1 hj)
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨l, hl⟩ | ⟨j, hj⟩ : (∃ l, z ∈ sectionSet θ l) ∨ ∃ j, z ∈ sectorSet θ j := by
      simpa only [mem_union, mem_iUnion] using
        (iUnion_sectionSet_union_iUnion_sectorSet fun x ↦ (hθ x).monotone).ge (mem_univ z)
    · exact .inl ⟨l, hsec hl ▸ h, hl⟩
    · exact .inr ⟨j, hsec' hj ▸ h, hj⟩
  · rintro (⟨l, h, hl⟩ | ⟨j, h, hj⟩)
    · exact (hsec hl).symm ▸ h
    · exact (hsec' hj).symm ▸ h

/-! ### Regions between sections -/

/-- For a pointwise strictly increasing stack, the points strictly between sections `i` and `i'`
form the sections strictly between them and the sectors above `i` and below `i'`. -/
theorem setOf_mem_Ioo_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i i' : Fin k) :
    {z : X × α | z.2 ∈ Ioo (θ i z.1) (θ i' z.1)} =
      (⋃ l ∈ Ioo i i', sectionSet θ l) ∪ ⋃ j ∈ Ioc i.castSucc i'.castSucc, sectorSet θ j := by
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, mem_ofPred_eq, mem_Ioo,
    mem_Ioc] using setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet hθ
      fun c ↦ c i = .gt ∧ c i' = .lt

/-- For a pointwise strictly increasing stack, the points between sections `i` and `i'`, inclusive,
form the sections between them, inclusive, and the sectors above `i` and below `i'`. -/
theorem setOf_mem_Icc_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i i' : Fin k) :
    {z : X × α | z.2 ∈ Icc (θ i z.1) (θ i' z.1)} =
      (⋃ l ∈ Icc i i', sectionSet θ l) ∪ ⋃ j ∈ Ioc i.castSucc i'.castSucc, sectorSet θ j := by
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, mem_ofPred_eq, mem_Icc,
    mem_Ioc] using setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet hθ
      fun c ↦ c i ≠ .lt ∧ c i' ≠ .gt

/-- For a pointwise strictly increasing stack, the points at or above section `i` and strictly below
section `i'` form the sections from `i` up to but excluding `i'`, and the sectors in between. -/
theorem setOf_mem_Ico_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i i' : Fin k) :
    {z : X × α | z.2 ∈ Ico (θ i z.1) (θ i' z.1)} =
      (⋃ l ∈ Ico i i', sectionSet θ l) ∪ ⋃ j ∈ Ioc i.castSucc i'.castSucc, sectorSet θ j := by
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, mem_ofPred_eq, mem_Ico,
    mem_Ioc] using setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet hθ
      fun c ↦ c i ≠ .lt ∧ c i' = .lt

/-- For a pointwise strictly increasing stack, the points strictly above section `i` and at or below
section `i'` form the sections above `i` up to and including `i'`, and the sectors in between. -/
theorem setOf_mem_Ioc_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i i' : Fin k) :
    {z : X × α | z.2 ∈ Ioc (θ i z.1) (θ i' z.1)} =
      (⋃ l ∈ Ioc i i', sectionSet θ l) ∪ ⋃ j ∈ Ioc i.castSucc i'.castSucc, sectorSet θ j := by
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, mem_ofPred_eq,
    mem_Ioc] using setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet hθ
      fun c ↦ c i = .gt ∧ c i' ≠ .gt

/-- For a pointwise strictly increasing stack, the points strictly below section `i` form the
sections and the sectors below it. -/
theorem setOf_mem_Iio_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i : Fin k) :
    {z : X × α | z.2 ∈ Iio (θ i z.1)} =
      (⋃ l ∈ Iio i, sectionSet θ l) ∪ ⋃ j ∈ Iic i.castSucc, sectorSet θ j := by
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, mem_ofPred_eq, mem_Iio,
    mem_Iic] using setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet hθ fun c ↦ c i = .lt

/-- For a pointwise strictly increasing stack, the points at or below section `i` form the sections
up to and including `i` and the sectors below it. -/
theorem setOf_mem_Iic_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i : Fin k) :
    {z : X × α | z.2 ∈ Iic (θ i z.1)} =
      (⋃ l ∈ Iic i, sectionSet θ l) ∪ ⋃ j ∈ Iic i.castSucc, sectorSet θ j := by
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, mem_ofPred_eq,
    mem_Iic] using setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet hθ fun c ↦ c i ≠ .gt

/-- For a pointwise strictly increasing stack, the points strictly above section `i` form the
sections and the sectors above it. -/
theorem setOf_mem_Ioi_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i : Fin k) :
    {z : X × α | z.2 ∈ Ioi (θ i z.1)} =
      (⋃ l ∈ Ioi i, sectionSet θ l) ∪ ⋃ j ∈ Ioi i.castSucc, sectorSet θ j := by
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, mem_ofPred_eq,
    mem_Ioi] using setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet hθ fun c ↦ c i = .gt

/-- For a pointwise strictly increasing stack, the points at or above section `i` form the sections
from `i` upwards and the sectors above it. -/
theorem setOf_mem_Ici_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i : Fin k) :
    {z : X × α | z.2 ∈ Ici (θ i z.1)} =
      (⋃ l ∈ Ici i, sectionSet θ l) ∪ ⋃ j ∈ Ioi i.castSucc, sectorSet θ j := by
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, mem_ofPred_eq, mem_Ici,
    mem_Ioi] using setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet hθ fun c ↦ c i ≠ .lt

/-! ### Lifting fiber coverings -/

section Lift

variable [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {κ : Type*} {A : κ → Set (X × α)}

/-- **Lifting fiber coverings.** Let the stack be pointwise strictly increasing, with values in a
dense linear order without endpoints, and let `A c` be sets of points whose membership only depends
on how the height compares with every section. If they cover the fiber over one point `x` of the
base, then they cover the cylinder. -/
theorem iUnion_eq_univ_of_forall_mk_mem_iUnion (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    (hA : ∀ c z w, (∀ i, compare z.2 (θ i z.1) = compare w.2 (θ i w.1)) → z ∈ A c → w ∈ A c)
    {x : X} (hx : ∀ t, (x, t) ∈ ⋃ c, A c) : ⋃ c, A c = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨t, ht⟩ := exists_forall_compare_eq (hθ x) (hθ z.1) z.2
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hx t)
  exact mem_iUnion.2 ⟨c, hA c (x, t) z ht hc⟩

/-- **Lifting fiber disjointness.** Let the stack be pointwise strictly increasing, with values in
a dense linear order without endpoints, and let `A c` be sets of points whose membership only
depends on how the height compares with every section. If they are pairwise disjoint on the fiber
over one point `x` of the base, then they are pairwise disjoint. -/
theorem pairwise_disjoint_of_pairwise_disjoint_preimage_mk (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    (hA : ∀ c z w, (∀ i, compare z.2 (θ i z.1) = compare w.2 (θ i w.1)) → z ∈ A c → w ∈ A c)
    {x : X} (hx : Pairwise (Disjoint on fun c ↦ Prod.mk x ⁻¹' A c)) :
    Pairwise (Disjoint on A) := by
  refine fun c c' hcc' ↦ disjoint_left.2 fun z hz hz' ↦ ?_
  obtain ⟨t, ht⟩ := exists_forall_compare_eq (hθ x) (hθ z.1) z.2
  have ht' := fun i ↦ (ht i).symm
  exact disjoint_left.1 (hx hcc') (hA c z (x, t) ht' hz) (hA c' z (x, t) ht' hz')

end Lift

end TauCeti
