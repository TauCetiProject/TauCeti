/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Compare
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Root.Basic

/-!
# Comparing the indexed roots of Lazard fibres across the base

Let `D` be a Lazard delineation of a family `F k` over `S ⊆ ℝⁿ`. The `b`-th distinct real root of
the Lazard fibre of a member over `x ∈ S`, in increasing order, is the stack root at the fixed
position `D.rootOrderEmb k b` (`TauCeti.LazardDelineation.orderEmbOfFin_roots_toFinset`). So
everything about these *indexed roots* that only involves their order is decided by the stack
positions, uniformly over the base, and this file states the resulting forms of the general facts
about stacks in
`TauCeti.Geometry.RealAlgebraic.Stack.Compare`. They are the counterparts of the statements about
ordinary delineations in `TauCeti.Geometry.RealAlgebraic.Stack.Root.Compare`, and hold also where
ordinary fibres vanish identically or the degrees of the Lazard fibres drop:

* two indexed roots compare in the same way at every point of the base, as their positions do;
* every pattern of comparisons of a height with all indexed roots that occurs over one point of the
  base occurs over every point;
* a region cut out by comparisons with indexed roots is the union of an explicit set of sections
  and sectors;
* regions cut out by comparisons with indexed roots that cover the fibre over one point cover the
  cylinder, and if they are pairwise disjoint on that fibre they are pairwise disjoint.

The last statement lifts a covering of one sample fibre to the cylinder over a base on which the
family is Lazard delineated.

## Main declarations

* `TauCeti.LazardDelineation.orderEmbOfFin_roots_toFinset_lt_iff`,
  `TauCeti.LazardDelineation.orderEmbOfFin_roots_toFinset_eq_iff`: order and equality of indexed
  roots are those of their positions.
* `TauCeti.LazardDelineation.exists_forall_compare_eq`: comparison patterns lift along the base.
* `TauCeti.LazardDelineation.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet`: a region cut out
  by comparisons with indexed roots is a union of sections and sectors.
* `TauCeti.LazardDelineation.setOf_mem_Ioo_eq_biUnion_sectionSet_union_biUnion_sectorSet` and its
  variants for the other intervals: the sections and sectors making up a region between indexed
  roots.
* `TauCeti.LazardDelineation.iUnion_eq_univ_of_forall_mk_mem_iUnion`,
  `TauCeti.LazardDelineation.pairwise_disjoint_of_pairwise_disjoint_preimage_mk`: lifting coverings
  and disjointness of a fibre.

## References

* E. Ábrahám, J. H. Davenport, M. England, G. Kremer, *Deciding the consistency of non-linear real
  arithmetic constraints with a conflict driven search using cylindrical algebraic coverings*.
-/

public section

open Finset Function MvPolynomial

namespace TauCeti.LazardDelineation

variable {ι : Type*} {n : ℕ} {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
  (D : LazardDelineation F S)

/-! ### Order between indexed roots -/

/-- At every point of the base, one indexed root lies below another exactly when its
position in the stack is lower. In particular, if it lies below at one point, then it lies below at
every point. -/
theorem orderEmbOfFin_roots_toFinset_lt_iff {k k' : ι} {b : Fin #(D.rootIndices k)}
    {b' : Fin #(D.rootIndices k')} (x : S) :
    ((F k).lazardFiber x.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b <
        ((F k').lazardFiber x.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k' x) b' ↔
      D.rootOrderEmb k b < D.rootOrderEmb k' b' := by
  rw [D.orderEmbOfFin_roots_toFinset, D.orderEmbOfFin_roots_toFinset,
    (D.strictMono_root x).lt_iff_lt]

/-- At every point of the base, two indexed roots are equal exactly when they have the
same position in the stack. In particular, if they agree at one point, then they agree at every
point. -/
theorem orderEmbOfFin_roots_toFinset_eq_iff {k k' : ι} {b : Fin #(D.rootIndices k)}
    {b' : Fin #(D.rootIndices k')} (x : S) :
    ((F k).lazardFiber x.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b =
        ((F k').lazardFiber x.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k' x) b' ↔
      D.rootOrderEmb k b = D.rootOrderEmb k' b' := by
  rw [D.orderEmbOfFin_roots_toFinset, D.orderEmbOfFin_roots_toFinset,
    (D.strictMono_root x).injective.eq_iff]

/-! ### Comparison patterns -/

/-- **Comparison patterns lift along the base.** For points `x` and `y` of the base and a height
`s`, some height `t` compares with every indexed root over `x` as `s` compares with it
over `y`. -/
theorem exists_forall_compare_eq (x y : S) (s : ℝ) :
    ∃ t : ℝ, ∀ (k : ι) (b : Fin #(D.rootIndices k)),
      compare t (((F k).lazardFiber x.val).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k x) b) =
        compare s (((F k).lazardFiber y.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k y) b) := by
  obtain ⟨t, ht⟩ := TauCeti.exists_forall_compare_eq (D.strictMono_root x) (D.strictMono_root y) s
  exact ⟨t, fun k b ↦ by simp only [D.orderEmbOfFin_roots_toFinset, ht]⟩

/-- The set of points whose comparison pattern with the indexed roots satisfies `Φ` is
the union of the sections and the sectors of `D` whose comparison patterns with the root positions
satisfy `Φ`. -/
theorem setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (Φ : ((k : ι) → Fin #(D.rootIndices k) → Ordering) → Prop) :
    {z : S × ℝ | Φ fun k b ↦
        compare z.2 (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ {l : Fin D.count | Φ fun k b ↦ compare l (D.rootOrderEmb k b)},
          sectionSet D.root l) ∪
        ⋃ j ∈ {j : Fin (D.count + 1) | Φ fun k b ↦
            if (D.rootOrderEmb k b).castSucc < j then .gt else .lt},
          sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root
    fun c ↦ Φ fun k b ↦ c (D.rootOrderEmb k b)

/-! ### Regions between indexed roots -/

/-- The points strictly between two indexed roots form the sections strictly between
their positions and the sectors above the lower position and below the upper one. -/
theorem setOf_mem_Ioo_eq_biUnion_sectionSet_union_biUnion_sectorSet
    {k k' : ι} (b : Fin #(D.rootIndices k)) (b' : Fin #(D.rootIndices k')) :
    {z : S × ℝ | z.2 ∈ Set.Ioo
        (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)
        (((F k').lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k' z.1) b')} =
      (⋃ l ∈ Set.Ioo (D.rootOrderEmb k b) (D.rootOrderEmb k' b'), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioc (D.rootOrderEmb k b).castSucc (D.rootOrderEmb k' b').castSucc,
          sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_mem_Ioo_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root _ _

/-- The points between two indexed roots, inclusive, form the sections between their
positions, inclusive, and the sectors above the lower position and below the upper one. -/
theorem setOf_mem_Icc_eq_biUnion_sectionSet_union_biUnion_sectorSet
    {k k' : ι} (b : Fin #(D.rootIndices k)) (b' : Fin #(D.rootIndices k')) :
    {z : S × ℝ | z.2 ∈ Set.Icc
        (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)
        (((F k').lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k' z.1) b')} =
      (⋃ l ∈ Set.Icc (D.rootOrderEmb k b) (D.rootOrderEmb k' b'), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioc (D.rootOrderEmb k b).castSucc (D.rootOrderEmb k' b').castSucc,
          sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_mem_Icc_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root _ _

/-- The points at or above one indexed root and strictly below another form the sections
from the lower position up to but excluding the upper one, and the sectors in between. -/
theorem setOf_mem_Ico_eq_biUnion_sectionSet_union_biUnion_sectorSet
    {k k' : ι} (b : Fin #(D.rootIndices k)) (b' : Fin #(D.rootIndices k')) :
    {z : S × ℝ | z.2 ∈ Set.Ico
        (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)
        (((F k').lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k' z.1) b')} =
      (⋃ l ∈ Set.Ico (D.rootOrderEmb k b) (D.rootOrderEmb k' b'), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioc (D.rootOrderEmb k b).castSucc (D.rootOrderEmb k' b').castSucc,
          sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_mem_Ico_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root _ _

/-- The points strictly above one indexed root and at or below another form the sections
above the lower position up to and including the upper one, and the sectors in between. -/
theorem setOf_mem_Ioc_eq_biUnion_sectionSet_union_biUnion_sectorSet
    {k k' : ι} (b : Fin #(D.rootIndices k)) (b' : Fin #(D.rootIndices k')) :
    {z : S × ℝ | z.2 ∈ Set.Ioc
        (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b)
        (((F k').lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k' z.1) b')} =
      (⋃ l ∈ Set.Ioc (D.rootOrderEmb k b) (D.rootOrderEmb k' b'), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioc (D.rootOrderEmb k b).castSucc (D.rootOrderEmb k' b').castSucc,
          sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_mem_Ioc_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root _ _

/-- The points strictly below an indexed root form the sections and the sectors below
its position. -/
theorem setOf_mem_Iio_eq_biUnion_sectionSet_union_biUnion_sectorSet
    {k : ι} (b : Fin #(D.rootIndices k)) :
    {z : S × ℝ | z.2 ∈
        Set.Iio (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ Set.Iio (D.rootOrderEmb k b), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Iic (D.rootOrderEmb k b).castSucc, sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_mem_Iio_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root _

/-- The points at or below an indexed root form the sections up to and including its
position and the sectors below it. -/
theorem setOf_mem_Iic_eq_biUnion_sectionSet_union_biUnion_sectorSet
    {k : ι} (b : Fin #(D.rootIndices k)) :
    {z : S × ℝ | z.2 ∈
        Set.Iic (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ Set.Iic (D.rootOrderEmb k b), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Iic (D.rootOrderEmb k b).castSucc, sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_mem_Iic_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root _

/-- The points strictly above an indexed root form the sections and the sectors above
its position. -/
theorem setOf_mem_Ioi_eq_biUnion_sectionSet_union_biUnion_sectorSet
    {k : ι} (b : Fin #(D.rootIndices k)) :
    {z : S × ℝ | z.2 ∈
        Set.Ioi (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ Set.Ioi (D.rootOrderEmb k b), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioi (D.rootOrderEmb k b).castSucc, sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_mem_Ioi_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root _

/-- The points at or above an indexed root form the sections from its position upwards
and the sectors above it. -/
theorem setOf_mem_Ici_eq_biUnion_sectionSet_union_biUnion_sectorSet
    {k : ι} (b : Fin #(D.rootIndices k)) :
    {z : S × ℝ | z.2 ∈
        Set.Ici (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k z.1) b)} =
      (⋃ l ∈ Set.Ici (D.rootOrderEmb k b), sectionSet D.root l) ∪
        ⋃ j ∈ Set.Ioi (D.rootOrderEmb k b).castSucc, sectorSet D.root j := by
  simp only [D.orderEmbOfFin_roots_toFinset]
  exact TauCeti.setOf_mem_Ici_eq_biUnion_sectionSet_union_biUnion_sectorSet D.strictMono_root _

/-! ### Lifting fibre coverings -/

/-- **Lifting fibre coverings.** Let `A c` be sets of points each cut out by comparisons of the
height with the indexed roots, in the sense that membership only depends on how the
height compares with every indexed root. If they cover the fibre over one point `x` of
the base, then they cover the cylinder. -/
theorem iUnion_eq_univ_of_forall_mk_mem_iUnion {κ : Type*} {A : κ → Set (S × ℝ)}
    (hA : ∀ c z w, (∀ (k : ι) (b : Fin #(D.rootIndices k)),
      compare z.2 (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k z.1) b) =
        compare w.2 (((F k).lazardFiber w.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k w.1) b)) →
      z ∈ A c → w ∈ A c)
    {x : S} (hx : ∀ t, (x, t) ∈ ⋃ c, A c) : ⋃ c, A c = Set.univ :=
  TauCeti.iUnion_eq_univ_of_forall_mk_mem_iUnion D.strictMono_root
    (fun c z w h ↦ hA c z w fun k b ↦ by simp only [D.orderEmbOfFin_roots_toFinset, h]) hx

/-- **Lifting fibre disjointness.** Let `A c` be sets of points each cut out by comparisons of the
height with the indexed roots, in the sense that membership only depends on how the
height compares with every indexed root. If they are pairwise disjoint on the fibre
over one point `x` of the base, then they are pairwise disjoint. -/
theorem pairwise_disjoint_of_pairwise_disjoint_preimage_mk {κ : Type*} {A : κ → Set (S × ℝ)}
    (hA : ∀ c z w, (∀ (k : ι) (b : Fin #(D.rootIndices k)),
      compare z.2 (((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k z.1) b) =
        compare w.2 (((F k).lazardFiber w.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k w.1) b)) →
      z ∈ A c → w ∈ A c)
    {x : S} (hx : Pairwise (Disjoint on fun c ↦ Prod.mk x ⁻¹' A c)) :
    Pairwise (Disjoint on A) :=
  TauCeti.pairwise_disjoint_of_pairwise_disjoint_preimage_mk D.strictMono_root
    (fun c z w h ↦ hA c z w fun k b ↦ by simp only [D.orderEmbOfFin_roots_toFinset, h]) hx

end TauCeti.LazardDelineation
