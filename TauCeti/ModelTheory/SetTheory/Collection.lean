/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Rank

/-!
# Collection in a transitive model of ZF

Let `M` be a transitive set satisfying ZF, with the inherited membership. This file proves the
Collection principle in `M` for relations definable over `M`
(`ZFSet.IsTransitive.exists_mem_forall_exists_mem_of_definable`): for an element `a` of `M` and a
relation `R` definable over `M`, some element `b` of `M` contains, for each `x ∈ a` related by `R`
to some element of `M`, an element related to `x`. Unlike Replacement, the relation need not be
functional: it is the form in which a construction choosing, for each `x ∈ a`, one of possibly
many witnesses in `M` is shown to stay inside `M`, such as the collection of candidate names for
Replacement in a generic extension.

The proof is the usual reduction to Replacement through ranks. For `x ∈ a`, let `F x` be the least
rank of an element of `M` related to `x`, as a von Neumann ordinal, and `∅` when there is none. The
graph of `F` is definable over `M`, since the graph of the rank is
(`ZFSet.IsTransitive.definable_eq_toZFSet_rank`): an element `t` of `M` belongs to `F x` exactly
when some element of `M` is related to `x` and `t` belongs to the rank of each of them. By
Replacement in `M` (`ZFSet.IsTransitive.range_mem_of_definable`) the values of `F` on `a` form an
element `C` of `M`, each of rank smaller than that of `C`, and the rank slice `M ∩ V_(rank C)`,
an element of `M` (`ZFSet.IsTransitive.inter_vonNeumann_rank_mem`), contains a witness of least
rank for each `x ∈ a` that has a witness.

## Main declarations

* `ZFSet.IsTransitive.exists_mem_forall_exists_mem_of_definable`: Collection in a transitive model
  of ZF for a relation definable over it.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003): the Collection Principle,
  derived from Replacement by collecting, for each `x`, the witnesses of least rank.
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4
  (absoluteness of the rank function for transitive models, which makes the least rank of a
  witness definable over the model).
-/

public section

universe u

open FirstOrder Language

namespace ZFSet

variable {M : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}

/-- The ranks of the elements of `M` related by `R` to `x`. -/
private def witnessRanks (M : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) (x : ZFSet.{u}) :
    Set Ordinal.{u} :=
  {o | ∃ y ∈ M, R x y ∧ rank y = o}

/-- Membership in `witnessRanks M R x`, unfolded. -/
private theorem mem_witnessRanks {o : Ordinal.{u}} :
    o ∈ witnessRanks M R x ↔ ∃ y ∈ M, R x y ∧ rank y = o :=
  Iff.rfl

/-- If some element of `M` is related by `R` to `x`, one of them has the least rank. -/
private theorem exists_rank_eq_sInf_witnessRanks (h : ∃ y ∈ M, R x y) :
    ∃ y ∈ M, R x y ∧ rank y = sInf (witnessRanks M R x) :=
  mem_witnessRanks.1 <| csInf_mem <| by
    obtain ⟨y, hy, hR⟩ := h
    exact ⟨rank y, mem_witnessRanks.2 ⟨y, hy, hR, rfl⟩⟩

/-- If no element of `M` is related by `R` to `x`, the least rank of one is the junk value `0`. -/
private theorem sInf_witnessRanks_of_not (h : ¬∃ y ∈ M, R x y) : sInf (witnessRanks M R x) = 0 := by
  rw [show witnessRanks M R x = ∅ from Set.eq_empty_of_forall_notMem fun _ ho ↦
    h (by obtain ⟨y, hy, hR, -⟩ := mem_witnessRanks.1 ho; exact ⟨y, hy, hR⟩), Ordinal.sInf_empty]

/-- The elements of the least rank of a set of `M` related by `R` to `x`, as a von Neumann
ordinal, are the sets that belong to the rank of every set of `M` related to `x`, provided there
is one such set; when there is none the least rank is `0`, which has no elements. -/
private theorem mem_toZFSet_sInf_witnessRanks_iff {t : ZFSet.{u}} :
    t ∈ (sInf (witnessRanks M R x)).toZFSet ↔
      (∃ y ∈ M, R x y) ∧ ∀ y ∈ M, R x y → t ∈ (rank y).toZFSet := by
  refine ⟨fun ht ↦ ?_, fun ⟨hS, h⟩ ↦ ?_⟩
  · by_cases hS : ∃ y ∈ M, R x y
    · exact ⟨hS, fun y hy hR ↦ Ordinal.toZFSet_subset_toZFSet_iff.2
        (csInf_le' (mem_witnessRanks.2 ⟨y, hy, hR, rfl⟩)) ht⟩
    · rw [sInf_witnessRanks_of_not hS, Ordinal.toZFSet_zero] at ht
      exact absurd ht (notMem_empty t)
  · obtain ⟨y, hy, hR, he⟩ := exists_rank_eq_sInf_witnessRanks hS
    rw [← he]
    exact h y hy hR

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- In a transitive model of ZF, the least rank of a set of `M` related by `R` to `x`, as a von
Neumann ordinal, is an element of `M`: it is the rank of an element of `M`, or `∅`. -/
private theorem toZFSet_sInf_witnessRanks_mem (x : ZFSet.{u}) :
    (sInf (witnessRanks M R x)).toZFSet ∈ M := by
  by_cases hS : ∃ y ∈ M, R x y
  · obtain ⟨y, hy, -, he⟩ := exists_rank_eq_sInf_witnessRanks hS
    rw [← he]
    exact hM.toZFSet_rank_mem hy
  · rw [sInf_witnessRanks_of_not hS, Ordinal.toZFSet_zero]
    exact hM.empty_mem

/-- In a transitive model of ZF, for a relation `R` definable over `M`, the graph of the function
sending `x` to the least rank of a set of `M` related by `R` to `x`, as a von Neumann ordinal, is
definable over `M`. -/
private theorem definable_eq_toZFSet_sInf_witnessRanks
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)}) :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      (v 1 : ZFSet.{u}) = (sInf (witnessRanks M R (v 0))).toZFSet} := by
  have hR' {β : Type} (i j : β) :
      (Set.univ : Set M).Definable Language.set {w : β → M | R (w i) (w j)} := by
    simpa using hR.preimage_comp ![i, j]
  have hrank {β : Type} (i j : β) : (Set.univ : Set M).Definable Language.set
      {w : β → M | (w j : ZFSet.{u}) = (rank (w i : ZFSet.{u})).toZFSet} := by
    simpa using hM.definable_eq_toZFSet_rank.preimage_comp ![i, j]
  -- An element `t` of `M` belongs to the least rank exactly when some element of `M` is related
  -- to `v 0`, and `t` belongs to the rank `r` of every element `y` of `M` related to `v 0`.
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∀ t : M,
      (t : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ↔ (∃ y : M, R (v 0) y) ∧ ∀ y : M, R (v 0) y →
        ∀ r : M, (r : ZFSet.{u}) = (rank (y : ZFSet.{u})).toZFSet →
          (t : ZFSet.{u}) ∈ (r : ZFSet.{u})} :=
    Set.Definable.ofPred_forall ((definable_mem _ _ _).ofPred_iff
      ((Set.Definable.ofPred_exists (hR' _ _)).inter
        (Set.Definable.ofPred_forall ((hR' _ _).ofPred_imp
          (Set.Definable.ofPred_forall ((hrank _ _).ofPred_imp (definable_mem _ _ _)))))))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [hM.coe_eq_iff_forall_mem (v 1) fun z hz ↦
    hM.mem_trans hz (toZFSet_sInf_witnessRanks_mem hM _)]
  refine forall_congr' fun t ↦ iff_congr Iff.rfl ?_
  rw [mem_toZFSet_sInf_witnessRanks_iff]
  refine and_congr ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩, fun ⟨y, h⟩ ↦ ⟨y, y.prop, h⟩⟩
    ⟨fun h y hy r hr ↦ hr ▸ h y y.prop hy, fun h y hy hR ↦ ?_⟩
  exact h ⟨y, hy⟩ hR ⟨_, hM.toZFSet_rank_mem hy⟩ rfl

/-- **Collection in a transitive model of ZF.** Let `M` be a transitive model of ZF, `a` an
element of `M`, and `R` a relation definable over `M`. Some element `b` of `M` contains, for each
`x ∈ a` related by `R` to an element of `M`, an element related to `x`. -/
theorem IsTransitive.exists_mem_forall_exists_mem_of_definable
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)})
    {a : ZFSet.{u}} (ha : a ∈ M) :
    ∃ b ∈ M, ∀ x ∈ a, (∃ y ∈ M, R x y) → ∃ y ∈ b, R x y := by
  -- The least ranks of the witnesses, for the elements of `a`, form an element `C` of `M`.
  set F : ZFSet.{u} → ZFSet.{u} := fun x ↦ (sInf (witnessRanks M R x)).toZFSet with hF
  have hC : (range fun z : a ↦ F z) ∈ M :=
    hM.range_mem_of_definable (definable_eq_toZFSet_sInf_witnessRanks hM hR) ha
      fun z _ ↦ toZFSet_sInf_witnessRanks_mem hM z
  refine ⟨M ∩ V_ (rank (range fun z : a ↦ F z)), hM.inter_vonNeumann_rank_mem hC,
    fun x hx hS ↦ ?_⟩
  -- A witness of least rank for `x` has rank smaller than that of `C`.
  obtain ⟨y, hy, hR, he⟩ := exists_rank_eq_sInf_witnessRanks hS
  have hlt := rank_lt_of_mem (mem_range.2 ⟨⟨x, hx⟩, rfl⟩ : F x ∈ range fun z : a ↦ F z)
  rw [hF, Ordinal.rank_toZFSet, ← he] at hlt
  exact ⟨y, mem_inter.2 ⟨hy, mem_vonNeumann.2 hlt⟩, hR⟩

end ZFSet
