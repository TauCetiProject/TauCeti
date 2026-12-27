/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Sublattice
public import Mathlib.Order.UpperLower.CompleteLattice
import TauCeti.Order.UpperLower.Grade

/-!
# The lattice of finite lower sets

The finite lower sets of a preorder `α` form a sublattice `TauCeti.finiteLowerSets α` of
`LowerSet α`, written `J_f(α)` in the combinatorial literature. It is a distributive lattice with
least element `∅` in which every principal ideal is finite, whatever `α` is; if `α` is finite it is
all of `LowerSet α`. For a partial order `α` it is graded by the number of elements.

For `α = ℕ × ℕ` this is Young's lattice.

## Main definitions

* `TauCeti.finiteLowerSets`: the sublattice of finite lower sets.
* `TauCeti.finiteLowerSets.instGradeMinOrderNat`: its grading by the number of elements.

## Main results

* `TauCeti.finiteLowerSets.finite_Iic`: the principal ideals of `finiteLowerSets α` are finite.
* `TauCeti.finiteLowerSets.coe_covBy_coe`: covers among finite lower sets are covers among lower
  sets.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.4, Proposition 3.4.3
  and Proposition 3.4.5.
* The definition of `finiteLowerSets`, its least element and the finiteness of its principal ideals
  are adapted from `finiteLowerSets`, `instOrderBotFiniteLowerSets` and
  `finite_Icc_finiteLowerSets` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, files
  `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics/Poset/Lattice/Distributive.lean`, by Colin Defant (Apache-2.0).
-/

public section

namespace TauCeti

section Preorder

variable (α : Type*) [Preorder α]

/-- The lattice of finite lower sets of a preorder, as a sublattice of the lattice of all lower
sets. -/
def finiteLowerSets : Sublattice (LowerSet α) where
  carrier := {s | (s : Set α).Finite}
  supClosed' s hs t ht := by
    simpa only [Set.mem_ofPred_eq, LowerSet.coe_sup] using Set.Finite.union hs ht
  infClosed' s hs t _ := by
    simpa only [Set.mem_ofPred_eq, LowerSet.coe_inf] using Set.Finite.inter_of_left hs t

variable {α}

/-- A lower set belongs to `finiteLowerSets α` exactly when it is finite. -/
@[simp]
theorem mem_finiteLowerSets {s : LowerSet α} : s ∈ finiteLowerSets α ↔ (s : Set α).Finite :=
  Iff.rfl

variable (α) in
/-- In a finite preorder every lower set is finite. -/
@[simp]
theorem finiteLowerSets_eq_top [Finite α] : finiteLowerSets α = ⊤ :=
  SetLike.ext fun s ↦ by simp [Set.toFinite]

variable (α) in
/-- A lower set contained in a finite lower set is finite. -/
theorem isLowerSet_finiteLowerSets : IsLowerSet (finiteLowerSets α : Set (LowerSet α)) :=
  fun _ _ hts hs ↦ mem_finiteLowerSets.2 <|
    (mem_finiteLowerSets.1 hs).subset (LowerSet.coe_subset_coe.2 hts)

namespace finiteLowerSets

/-- The elements of `finiteLowerSets α` are finite sets. -/
theorem finite_coe (s : finiteLowerSets α) : ((s : LowerSet α) : Set α).Finite :=
  mem_finiteLowerSets.1 s.property

/-- The empty lower set is the least finite lower set. -/
instance instOrderBot : OrderBot (finiteLowerSets α) :=
  Subtype.orderBot (mem_finiteLowerSets.2 (by simp))

/-- The least element of `finiteLowerSets α` is the empty lower set. -/
@[simp, norm_cast]
theorem coe_bot : ((⊥ : finiteLowerSets α) : LowerSet α) = ⊥ := (rfl)

/-- A finite lower set contains only finitely many lower sets: the principal ideals of
`finiteLowerSets α` are finite, for every preorder `α`. -/
theorem finite_Iic (s : finiteLowerSets α) : (Set.Iic s).Finite :=
  ((finite_coe s).finite_subsets.preimage
    (SetLike.coe_injective.comp Subtype.coe_injective).injOn).subset
    fun _ ht ↦ LowerSet.coe_subset_coe.2 (Subtype.coe_le_coe.2 ht)

/-- Covers among finite lower sets are covers among all lower sets. -/
@[simp, norm_cast]
theorem coe_covBy_coe {s t : finiteLowerSets α} : (s : LowerSet α) ⋖ t ↔ s ⋖ t :=
  Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ finiteLowerSets α)) <| by
    simpa only [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype] using!
      (isLowerSet_finiteLowerSets α).ordConnected

end finiteLowerSets

end Preorder

namespace finiteLowerSets

variable {α : Type*} [PartialOrder α]

/-- The finite lower sets of a partial order are graded by their number of elements. -/
noncomputable instance instGradeMinOrderNat : GradeMinOrder ℕ (finiteLowerSets α) :=
  .liftRight (fun s ↦ (finite_coe s).toFinset)
    (fun s t h ↦ Set.Finite.toFinset_ssubset_toFinset.2 <|
      LowerSet.coe_ssubset_coe.2 (Subtype.coe_lt_coe.2 h))
    (fun s t h ↦ by
      simpa [← Finset.coe_covBy_coe] using h)
    (fun s h ↦ by simp [h.eq_bot])

/-- The grade of a finite lower set is its number of elements. -/
@[simp]
theorem grade_eq (s : finiteLowerSets α) : grade ℕ s = ((s : LowerSet α) : Set α).ncard :=
  (Set.ncard_eq_toFinset_card _ (finite_coe s)).symm

end finiteLowerSets

end TauCeti
