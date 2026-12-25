/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Compare
public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Index

/-!
# Comparing indexed roots across the base of a delineation

Let `D` be a delineation of a family `P k x` of real polynomials over `X`. An indexed root
expression is a member `k` with an index `b : Fin #(D.rootIndices k)`, denoting the `b`-th
distinct real root `y ↦ (P k y).roots.toFinset.orderEmbOfFin _ b` of the member, in increasing
order. By `TauCeti.Delineation.orderEmbOfFin_roots_toFinset` it is the stack root at the fixed
position `D.rootOrderEmb k b`, so everything about indexed roots that only involves their order
is decided by the stack positions, uniformly over the base:

* two indexed root expressions compare in the same way at every point of the base, as their
  positions do;
* every pattern of comparisons of a height with all indexed root expressions that occurs over one
  point of the base occurs over every point (`TauCeti.Delineation.exists_forall_compare_eq`);
* a region cut out by comparisons with indexed root expressions, such as the points strictly
  between two of them, is the union of an explicit set of sections and sectors of `D`, read off
  from the positions;
* sets each cut out by comparisons with indexed root expressions that cover the fiber over one
  point cover the cylinder, and if they are pairwise disjoint on that fiber they are pairwise
  disjoint.

These are the statements used to lift a covering of one sample fiber by regions between indexed
root expressions to the whole cylinder over a delineated base, as in the cylindrical algebraic
coverings of Ábrahám, Davenport, England and Kremer, *Deciding the consistency of non-linear real
arithmetic constraints with a conflict driven search using cylindrical algebraic coverings*.

## Main declarations

* `TauCeti.Delineation.orderEmbOfFin_roots_toFinset_lt_iff`,
  `TauCeti.Delineation.orderEmbOfFin_roots_toFinset_eq_iff`: order and equality of indexed root
  expressions are those of their positions.
* `TauCeti.Delineation.exists_forall_compare_eq`: comparison patterns lift along the base.
* `TauCeti.Delineation.sectionSet_rootOrderEmb`: the graph of an indexed root expression is a
  section.
* `TauCeti.Delineation.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet`: a region cut out by
  comparisons with indexed root expressions is a union of sections and sectors.
* `TauCeti.Delineation.setOf_mem_Ioo_eq` and its variants for the other intervals: the explicit
  sections and sectors making up a region between indexed root expressions.
* `TauCeti.Delineation.iUnion_eq_univ_of_forall_mk_mem_iUnion`,
  `TauCeti.Delineation.pairwise_disjoint_of_pairwise_disjoint_preimage_mk`: lifting fiber
  coverings and disjointness.
-/

public section

open Finset Function Polynomial

namespace TauCeti.Delineation

variable {X ι : Type*} [TopologicalSpace X] {P : ι → X → ℝ[X]} (D : Delineation P)

/-! ### Order between indexed root expressions -/

/-- At every point of the base, one indexed root expression lies below another exactly when its
position in the stack is lower. In particular, if it lies below at one point, then it lies below at
every point. -/
theorem orderEmbOfFin_roots_toFinset_lt_iff {k k' : ι} {b : Fin #(D.rootIndices k)}
    {b' : Fin #(D.rootIndices k')} (x : X) :
    (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b <
        (P k' x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k' x) b' ↔
      D.rootOrderEmb k b < D.rootOrderEmb k' b' := by
  rw [D.orderEmbOfFin_roots_toFinset, D.orderEmbOfFin_roots_toFinset,
    (D.strictMono_root x).lt_iff_lt]

/-- At every point of the base, two indexed root expressions are equal exactly when they have the
same position in the stack. In particular, if they agree at one point, then they agree at every
point. -/
theorem orderEmbOfFin_roots_toFinset_eq_iff {k k' : ι} {b : Fin #(D.rootIndices k)}
    {b' : Fin #(D.rootIndices k')} (x : X) :
    (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b =
        (P k' x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k' x) b' ↔
      D.rootOrderEmb k b = D.rootOrderEmb k' b' := by
  rw [D.orderEmbOfFin_roots_toFinset, D.orderEmbOfFin_roots_toFinset,
    (D.strictMono_root x).injective.eq_iff]

/-! ### Comparison patterns -/

/-- **Comparison patterns lift along the base.** For points `x` and `y` of the base and a height
`s`, some height `t` compares with every indexed root expression over `x` as `s` compares with it
over `y`. -/
theorem exists_forall_compare_eq (x y : X) (s : ℝ) :
    ∃ t : ℝ, ∀ (k : ι) (b : Fin #(D.rootIndices k)),
      compare t ((P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b) =
        compare s ((P k y).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k y) b) := by
  obtain ⟨t, ht⟩ := TauCeti.exists_forall_compare_eq (D.strictMono_root x) (D.strictMono_root y) s
  exact ⟨t, fun k b ↦ by simp only [D.orderEmbOfFin_roots_toFinset, ht]⟩

/-- The set of points whose comparison pattern with the indexed root expressions satisfies `Φ` is
the union of the sections and the sectors of `D` whose comparison patterns with the root positions
satisfy `Φ`. -/
theorem setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (Φ : ((k : ι) → Fin #(D.rootIndices k) → Ordering) → Prop) :
    {z : X × ℝ | Φ fun k b ↦
        compare z.2 ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ {l : Fin D.count | Φ fun k b ↦ compare l (D.rootOrderEmb k b)},
          sectionSet D.root l) ∪
        ⋃ j ∈ {j : Fin (D.count + 1) | Φ fun k b ↦
            if (D.rootOrderEmb k b).castSucc < j then .gt else .lt},
          sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root
    fun c ↦ Φ fun k b ↦ c (D.rootOrderEmb k b)

/-! ### Regions between indexed root expressions -/

/-- The section at the position of an indexed root expression is its graph. -/
theorem sectionSet_rootOrderEmb {k : ι} (b : Fin #(D.rootIndices k)) :
    sectionSet D.root (D.rootOrderEmb k b) = {z : X × ℝ |
      (P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b = z.2} := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_sectionSet, D.orderEmbOfFin_roots_toFinset]

/-- The points strictly between two indexed root expressions form the sections strictly between
their positions and the sectors above the lower position and below the upper one. -/
theorem setOf_mem_Ioo_eq {k k' : ι} (b : Fin #(D.rootIndices k)) (b' : Fin #(D.rootIndices k')) :
    {z : X × ℝ | z.2 ∈ Set.Ioo
        ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)
        ((P k' z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k' z.1) b')} =
      (⋃ l ∈ Set.Ioo (D.rootOrderEmb k b) (D.rootOrderEmb k' b'), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioc (D.rootOrderEmb k b).castSucc (D.rootOrderEmb k' b').castSucc,
          sectorSet D.root j := by
  have := D.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet
    fun c ↦ c k b = .gt ∧ c k' b' = .lt
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, Set.mem_ofPred_eq, Set.mem_Ioo,
    Set.mem_Ioc] using this

/-- The points between two indexed root expressions, inclusive, form the sections between their
positions, inclusive, and the sectors above the lower position and below the upper one. -/
theorem setOf_mem_Icc_eq {k k' : ι} (b : Fin #(D.rootIndices k)) (b' : Fin #(D.rootIndices k')) :
    {z : X × ℝ | z.2 ∈ Set.Icc
        ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)
        ((P k' z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k' z.1) b')} =
      (⋃ l ∈ Set.Icc (D.rootOrderEmb k b) (D.rootOrderEmb k' b'), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioc (D.rootOrderEmb k b).castSucc (D.rootOrderEmb k' b').castSucc,
          sectorSet D.root j := by
  have := D.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet
    fun c ↦ c k b ≠ .lt ∧ c k' b' ≠ .gt
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, Set.mem_ofPred_eq, Set.mem_Icc,
    Set.mem_Ioc] using this

/-- The points at or above one indexed root expression and strictly below another form the sections
from the lower position up to but excluding the upper one, and the sectors in between. -/
theorem setOf_mem_Ico_eq {k k' : ι} (b : Fin #(D.rootIndices k)) (b' : Fin #(D.rootIndices k')) :
    {z : X × ℝ | z.2 ∈ Set.Ico
        ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)
        ((P k' z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k' z.1) b')} =
      (⋃ l ∈ Set.Ico (D.rootOrderEmb k b) (D.rootOrderEmb k' b'), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioc (D.rootOrderEmb k b).castSucc (D.rootOrderEmb k' b').castSucc,
          sectorSet D.root j := by
  have := D.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet
    fun c ↦ c k b ≠ .lt ∧ c k' b' = .lt
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, Set.mem_ofPred_eq, Set.mem_Ico,
    Set.mem_Ioc] using this

/-- The points strictly above one indexed root expression and at or below another form the sections
above the lower position up to and including the upper one, and the sectors in between. -/
theorem setOf_mem_Ioc_eq {k k' : ι} (b : Fin #(D.rootIndices k)) (b' : Fin #(D.rootIndices k')) :
    {z : X × ℝ | z.2 ∈ Set.Ioc
        ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)
        ((P k' z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k' z.1) b')} =
      (⋃ l ∈ Set.Ioc (D.rootOrderEmb k b) (D.rootOrderEmb k' b'), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioc (D.rootOrderEmb k b).castSucc (D.rootOrderEmb k' b').castSucc,
          sectorSet D.root j := by
  have := D.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet
    fun c ↦ c k b = .gt ∧ c k' b' ≠ .gt
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, Set.mem_ofPred_eq, Set.mem_Ioc,
    Set.mem_Ioc] using this

/-- The points strictly below an indexed root expression form the sections and the sectors below
its position. -/
theorem setOf_mem_Iio_eq {k : ι} (b : Fin #(D.rootIndices k)) :
    {z : X × ℝ | z.2 ∈
        Set.Iio ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ Set.Iio (D.rootOrderEmb k b), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Iic (D.rootOrderEmb k b).castSucc, sectorSet D.root j := by
  have := D.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet fun c ↦ c k b = .lt
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Iic] using this

/-- The points at or below an indexed root expression form the sections up to and including its
position and the sectors below it. -/
theorem setOf_mem_Iic_eq {k : ι} (b : Fin #(D.rootIndices k)) :
    {z : X × ℝ | z.2 ∈
        Set.Iic ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ Set.Iic (D.rootOrderEmb k b), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Iic (D.rootOrderEmb k b).castSucc, sectorSet D.root j := by
  have := D.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet fun c ↦ c k b ≠ .gt
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_Iic] using this

/-- The points strictly above an indexed root expression form the sections and the sectors above
its position. -/
theorem setOf_mem_Ioi_eq {k : ι} (b : Fin #(D.rootIndices k)) :
    {z : X × ℝ | z.2 ∈
        Set.Ioi ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ Set.Ioi (D.rootOrderEmb k b), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioi (D.rootOrderEmb k b).castSucc, sectorSet D.root j := by
  have := D.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet fun c ↦ c k b = .gt
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioi] using this

/-- The points at or above an indexed root expression form the sections from its position upwards
and the sectors above it. -/
theorem setOf_mem_Ici_eq {k : ι} (b : Fin #(D.rootIndices k)) :
    {z : X × ℝ | z.2 ∈
        Set.Ici ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ Set.Ici (D.rootOrderEmb k b), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioi (D.rootOrderEmb k b).castSucc, sectorSet D.root j := by
  have := D.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet fun c ↦ c k b ≠ .lt
  simpa only [compare_gt_iff_gt, compare_lt_iff_lt, ne_eq, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt, not_le, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Ioi] using this

/-! ### Lifting fiber coverings -/

/-- **Lifting fiber coverings.** Let `A c` be sets of points each cut out by comparisons of the
height with the indexed root expressions, in the sense that membership only depends on how the
height compares with every indexed root expression. If they cover the fiber over one point `x` of
the base, then they cover the cylinder. -/
theorem iUnion_eq_univ_of_forall_mk_mem_iUnion {κ : Type*} {A : κ → Set (X × ℝ)}
    (hA : ∀ c z w, (∀ (k : ι) (b : Fin #(D.rootIndices k)),
      compare z.2 ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b) =
        compare w.2 ((P k w.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k w.1) b)) →
      z ∈ A c → w ∈ A c)
    {x : X} (hx : ∀ t, (x, t) ∈ ⋃ c, A c) : ⋃ c, A c = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨t, ht⟩ := D.exists_forall_compare_eq x z.1 z.2
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (hx t)
  exact Set.mem_iUnion.2 ⟨c, hA c (x, t) z ht hc⟩

/-- **Lifting fiber disjointness.** Let `A c` be sets of points each cut out by comparisons of the
height with the indexed root expressions, in the sense that membership only depends on how the
height compares with every indexed root expression. If they are pairwise disjoint on the fiber
over one point `x` of the base, then they are pairwise disjoint. -/
theorem pairwise_disjoint_of_pairwise_disjoint_preimage_mk {κ : Type*} {A : κ → Set (X × ℝ)}
    (hA : ∀ c z w, (∀ (k : ι) (b : Fin #(D.rootIndices k)),
      compare z.2 ((P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b) =
        compare w.2 ((P k w.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k w.1) b)) →
      z ∈ A c → w ∈ A c)
    {x : X} (hx : Pairwise (Disjoint on fun c ↦ Prod.mk x ⁻¹' A c)) :
    Pairwise (Disjoint on A) := by
  refine fun c c' hcc' ↦ Set.disjoint_left.2 fun z hz hz' ↦ ?_
  obtain ⟨t, ht⟩ := D.exists_forall_compare_eq x z.1 z.2
  have ht' := fun k b ↦ (ht k b).symm
  exact Set.disjoint_left.1 (hx hcc') (hA c z (x, t) ht' hz) (hA c' z (x, t) ht' hz')

end TauCeti.Delineation
