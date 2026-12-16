/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import TauCeti.ModelTheory.SetTheory.Recursion
public import TauCeti.SetTheory.ZFC.Rank

/-!
# Ranks and ordinals of a transitive model of ZF

Let `M` be a transitive set satisfying ZF, with the inherited membership. The rank of a set,
written as a von Neumann ordinal, is defined by the `∈`-recursion
`(rank y).toZFSet = C ∪ ⋃₀ C`, where `C` is the set of the ranks of the elements of `y`
(`ZFSet.toZFSet_rank_eq_union_sUnion`). The step `C ↦ C ∪ ⋃₀ C` of this recursion is definable
over every transitive set, and a transitive model of ZF is closed under it, so by the internal
recursion theorem `ZFSet.IsTransitive.apply_mem_of_recursion` the model contains the rank of each
of its elements, and the graph of the rank is definable over `M`.

This identifies the ordinals of `M`: they are exactly the ordinals smaller than the rank of `M`
(`ZFSet.IsTransitive.toZFSet_mem_iff`), that is, the ordinals of `M` form the von Neumann ordinal
`(rank M).toZFSet` (`ZFSet.IsTransitive.sep_isOrdinal_eq`). An ordinal of `M` is its own rank,
which is smaller than the rank of `M`. Conversely an ordinal smaller than the rank of `M` is at
most the rank of some element of `M`, so it is that rank or one of its elements, and belongs to `M`
by transitivity. Ordinals are compared with a model through their ranks in this way, for instance
to show that a generic extension, whose sets all have rank smaller than that of the ground, has the
same ordinals as the ground.

The recursion theorem also gives the *rank slices* of `M`: the elements of `M` of rank smaller than
that of an element `y` of `M` form the set `M ∩ V_(rank y)`, computed by the `∈`-recursion
`M ∩ V_(rank y) = {x ∈ M | ∃ z ∈ y, x ⊆ M ∩ V_(rank z)}`, whose step is definable over `M` and,
by Power Set, maps elements of `M` to elements of `M`
(`ZFSet.IsTransitive.inter_vonNeumann_rank_mem`). These slices bound recursions that run on the
ranks of several sets at once, such as the recursion defining forcing for pairs of names.

## Main declarations

* `ZFSet.IsTransitive.toZFSet_rank_mem`: a transitive model of ZF contains the rank of each of
  its elements.
* `ZFSet.IsTransitive.definable_eq_toZFSet_rank`: the graph of the rank is definable over it.
* `ZFSet.IsTransitive.toZFSet_mem_iff`, `ZFSet.IsTransitive.mem_iff_mem_toZFSet_rank`,
  `ZFSet.IsTransitive.sep_isOrdinal_eq`: its ordinals are exactly the ordinals smaller than its
  rank.
* `ZFSet.IsTransitive.inter_vonNeumann_rank_mem`,
  `ZFSet.IsTransitive.definable_eq_inter_vonNeumann_rank`,
  `ZFSet.IsTransitive.inter_vonNeumann_mem`: its rank slices `M ∩ V_α` belong to it, with a
  definable graph.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 12 (absoluteness
  of the rank function for transitive models, and the ordinals of a transitive model of ZF form
  an ordinal).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4
  (absoluteness of functions defined by recursion, such as the rank, for transitive models).
-/

public section

universe u

open FirstOrder Language

namespace ZFSet

variable {M : ZFSet.{u}} (hM : M.IsTransitive)
include hM

/-- The elements of `M` of rank smaller than that of `y` are the elements of `M` included in one of
the corresponding sets for the elements of `y`: the `∈`-recursion computing the slices `M ∩ V_α`
of the von Neumann hierarchy cut by `M`. -/
private theorem inter_vonNeumann_rank_eq_sep (y : ZFSet.{u}) : M ∩ V_ (rank y) =
      M.sep fun x ↦ ∃ c ∈ range fun z : y ↦ M ∩ V_ (rank z.val), x ⊆ c := by
  ext x
  simp only [mem_inter, mem_vonNeumann, mem_sep, mem_range, Subtype.exists, exists_prop,
    exists_exists_and_eq_and]
  refine and_congr_right fun hxM ↦ ?_
  -- An element `x` of `M` is included in `M ∩ V_β` exactly when its rank is at most `β`.
  have hsub (β : Ordinal.{u}) : x ⊆ M ∩ V_ β ↔ rank x ≤ β := by
    rw [← subset_vonNeumann]
    exact ⟨fun h t ht ↦ (mem_inter.1 (h ht)).2,
      fun h t ht ↦ mem_inter.2 ⟨hM.mem_trans ht hxM, h ht⟩⟩
  simp only [hsub, lt_rank_iff]

/-- In a transitive set, the graph of the step `C ↦ C ∪ ⋃₀ C` of the recursion computing ranks,
taken as a function of an ignored argument `v 0` and of `C = v 1`, is definable over the set. -/
private theorem definable_eq_union_sUnion :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 3 → M | (v 2 : ZFSet.{u}) = (v 1 : ZFSet.{u}) ∪ ⋃₀ (v 1 : ZFSet.{u})} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M | ∀ w : M,
      (w : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔ ((w : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∨
        ∃ c : M, (c : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧ (w : ZFSet.{u}) ∈ (c : ZFSet.{u}))} := by
    refine Set.Definable.ofPred_forall (L := Language.set) ?_
    refine (definable_mem Set.univ _ _).ofPred_iff ?_
    rw [Set.ofPred_or]
    exact (definable_mem Set.univ _ _).union (Set.Definable.ofPred_exists
      ((definable_mem Set.univ _ _).inter (definable_mem Set.univ _ _)))
  convert hdef using 1
  ext v
  have hsub : (v 1 : ZFSet.{u}) ∪ ⋃₀ (v 1 : ZFSet.{u}) ⊆ M := fun w hw ↦ by
    rcases mem_union.1 hw with hw | hw
    · exact hM.mem_trans hw (v 1).prop
    · obtain ⟨c, hc, hwc⟩ := mem_sUnion.1 hw
      exact hM.mem_trans hwc (hM.mem_trans hc (v 1).prop)
  simp only [Set.mem_ofPred_eq, hM.coe_eq_iff_forall_mem (v 2) hsub, mem_union, mem_sUnion,
    Subtype.exists, exists_prop, hM.exists_mem_and_iff_exists_mem (v 1).prop]

/-- In a transitive set, the graph of the step `C ↦ {x ∈ M | ∃ c ∈ C, x ⊆ c}` of the recursion
computing the slices `M ∩ V_α`, taken as a function of an ignored argument `v 0` and of `C = v 1`,
is definable over the set. -/
private theorem definable_eq_sep_exists_subset :
    (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      (v 2 : ZFSet.{u}) = M.sep fun x ↦ ∃ c ∈ (v 1 : ZFSet.{u}), x ⊆ c} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M | ∀ t : M,
      (t : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔
        ∃ c : M, (c : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧ (t : ZFSet.{u}) ⊆ (c : ZFSet.{u})} :=
    Set.Definable.ofPred_forall (L := Language.set) ((definable_mem Set.univ _ _).ofPred_iff
      (Set.Definable.ofPred_exists ((definable_mem Set.univ _ _).inter
        (hM.definable_subset Set.univ _ _))))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq, hM.coe_eq_iff_forall_mem (v 2) sep_subset, mem_sep,
    SetLike.coe_mem, true_and, Subtype.exists, exists_prop,
    hM.exists_mem_and_iff_exists_mem (v 1).prop]

variable [M ⊨ Theory.zf]

/-- **Ranks in a transitive model of ZF.** A transitive model `M` of ZF contains the rank, as a
von Neumann ordinal, of each of its elements. -/
theorem IsTransitive.toZFSet_rank_mem {y : ZFSet.{u}} (hy : y ∈ M) : (rank y).toZFSet ∈ M :=
  hM.apply_mem_of_recursion toZFSet_rank_eq_union_sUnion (definable_eq_union_sUnion hM)
    (fun _ _ _ hC ↦ hM.union_mem hC (hM.sUnion_mem hC)) hy

/-- In a transitive model of ZF, the graph of the rank, as a von Neumann ordinal, is definable
over the model. -/
theorem IsTransitive.definable_eq_toZFSet_rank :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = (rank (v 0 : ZFSet.{u})).toZFSet} :=
  hM.definable_eq_apply_of_recursion toZFSet_rank_eq_union_sUnion (definable_eq_union_sUnion hM)
    (fun _ _ _ hC ↦ hM.union_mem hC (hM.sUnion_mem hC))

/-- **The ordinals of a transitive model of ZF.** An ordinal belongs to a transitive model `M` of
ZF, as a von Neumann ordinal, exactly when it is smaller than the rank of `M`. -/
theorem IsTransitive.toZFSet_mem_iff (o : Ordinal.{u}) : o.toZFSet ∈ M ↔ o < rank M := by
  refine ⟨fun h ↦ Ordinal.rank_toZFSet o ▸ rank_lt_of_mem h, fun h ↦ ?_⟩
  -- The ordinal `o` is at most the rank of some `y ∈ M`, which `M` contains.
  obtain ⟨y, hy, hoy⟩ := lt_rank_iff.1 h
  rcases hoy.eq_or_lt with rfl | hoy
  · exact hM.toZFSet_rank_mem hy
  · exact hM.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 hoy) (hM.toZFSet_rank_mem hy)

/-- **The ordinals of a transitive model of ZF.** A von Neumann ordinal `x` belongs to a
transitive model `M` of ZF exactly when it belongs to the rank of `M`, as a von Neumann
ordinal. -/
theorem IsTransitive.mem_iff_mem_toZFSet_rank {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    x ∈ M ↔ x ∈ (rank M).toZFSet := by
  rw [← hx.toZFSet_rank_eq, hM.toZFSet_mem_iff, Ordinal.toZFSet_mem_toZFSet_iff]

/-- **The ordinals of a transitive model of ZF form an ordinal.** The von Neumann ordinals that
belong to a transitive model `M` of ZF are exactly the elements of the rank of `M`, as a von
Neumann ordinal. -/
theorem IsTransitive.sep_isOrdinal_eq : M.sep IsOrdinal = (rank M).toZFSet := by
  ext x
  rw [mem_sep]
  refine ⟨fun ⟨hxM, hx⟩ ↦ (hM.mem_iff_mem_toZFSet_rank hx).1 hxM, fun hx ↦ ?_⟩
  have hx' : x.IsOrdinal := (isOrdinal_toZFSet _).mem hx
  exact ⟨(hM.mem_iff_mem_toZFSet_rank hx').2 hx, hx'⟩

/-- In a transitive model of ZF, the step `C ↦ {x ∈ M | ∃ c ∈ C, x ⊆ c}` maps elements of `M` to
elements of `M`: it separates the subsets of `⋃₀ C` in `M`. -/
private theorem sep_exists_subset_mem {C : ZFSet.{u}} (hC : C ∈ M) :
    (M.sep fun x ↦ ∃ c ∈ C, x ⊆ c) ∈ M := by
  have hsep : (M.sep fun x ↦ ∃ c ∈ C, x ⊆ c) =
      (M ∩ powerset (⋃₀ C)).sep fun x ↦ ∃ c ∈ C, x ⊆ c := by
    ext x
    simp only [mem_sep, mem_inter, mem_powerset]
    exact ⟨fun ⟨hxM, c, hc, hxc⟩ ↦ ⟨⟨hxM, fun t ht ↦ mem_sUnion_of_mem (hxc ht) hc⟩, c, hc, hxc⟩,
      fun ⟨⟨hxM, _⟩, h⟩ ↦ ⟨hxM, h⟩⟩
  rw [hsep]
  refine hM.sep_mem_of_definable (hM.definable_exists_mem hC ?_)
    (hM.inter_powerset_mem (hM.sUnion_mem hC))
  exact hM.definable_subset Set.univ _ _

/-- **Rank slices of a transitive model of ZF.** For each element `y` of a transitive model `M` of
ZF, the elements of `M` of rank smaller than that of `y` form an element of `M`. -/
theorem IsTransitive.inter_vonNeumann_rank_mem {y : ZFSet.{u}} (hy : y ∈ M) :
    M ∩ V_ (rank y) ∈ M :=
  hM.apply_mem_of_recursion (F := fun y ↦ M ∩ V_ (rank y)) (inter_vonNeumann_rank_eq_sep hM)
    (definable_eq_sep_exists_subset hM) (fun _ _ _ hC ↦ sep_exists_subset_mem hM hC) hy

/-- In a transitive model `M` of ZF, the graph of `y ↦ M ∩ V_ (rank y)`, which sends `y` to the
elements of `M` of rank smaller than that of `y`, is definable over `M`. -/
theorem IsTransitive.definable_eq_inter_vonNeumann_rank :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = M ∩ V_ (rank (v 0 : ZFSet.{u}))} :=
  hM.definable_eq_apply_of_recursion (F := fun y ↦ M ∩ V_ (rank y))
    (inter_vonNeumann_rank_eq_sep hM)
    (definable_eq_sep_exists_subset hM) (fun _ _ _ hC ↦ sep_exists_subset_mem hM hC)

/-- **The von Neumann hierarchy of a transitive model of ZF.** For an ordinal `o` smaller than
the rank of a transitive model `M` of ZF, the elements of `M` of rank smaller than `o` form an
element of `M`, the set `V_o` as computed in `M`. -/
theorem IsTransitive.inter_vonNeumann_mem {o : Ordinal.{u}} (ho : o < rank M) : M ∩ V_ o ∈ M := by
  -- The ordinal `o` belongs to `M`, as a von Neumann ordinal, and is its own rank.
  have h := hM.inter_vonNeumann_rank_mem ((hM.toZFSet_mem_iff o).2 ho)
  rwa [Ordinal.rank_toZFSet] at h

end ZFSet
