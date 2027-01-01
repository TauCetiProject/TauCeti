/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.ClassEquation
public import TauCeti.Algebra.Group.Conj
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.GroupTheory.Index.Basic

/-!
# The class equation for a list of nonconjugate elements

The class equation `Group.sum_card_conj_classes_eq_card` says that the conjugacy classes of a
finite group `G` partition it. Combined with the orbit-stabilizer theorem
`ConjClasses.ncard_carrier_mk`, which identifies the size of the class of `x` with the index of
its centralizer, it gives a **mass criterion** for a candidate list of class representatives.

Let `l` be a list of pairwise nonconjugate elements of `G`. Their classes are distinct, hence
disjoint, so the centralizer indices `[G : C_G(x)]` for `x ∈ l` sum to at most `|G|`; and the sum
equals `|G|` exactly when the classes of the entries of `l` cover `G`.

This is how a complete list of conjugacy-class representatives of a large finite group is
certified in practice: the group order and the order of each centralizer are computed
separately, and the identity `∑ x ∈ l, |G| / |C_G(x)| = |G|` then proves that no class was
missed, without enumerating the group. `Subgroup.index_mul_card` converts centralizer orders into
the indices used here.

For a group too large to enumerate, neither hypothesis of the mass criterion is checked by
listing elements. Two reductions replace such a listing.

* Pairwise nonconjugacy follows from a *class invariant* that takes distinct values on the entries
  of the list (`List.pairwise_not_isConj_of_nodup_map`). Element orders (`IsConj.orderOf_eq`), the
  invariants of a power (`IsConj.pow`), the invariants of an image under a homomorphism
  (`MonoidHom.map_isConj`) and the values of a class function such as a character
  (`TauCeti.ClassFunction.eq_of_isConj`) are such invariants, and a tuple of invariants is again
  one.
* Lower bounds on the class sizes of the entries suffice in place of the exact centralizer
  indices: if they sum to at least `|G|`, the list meets every class and each bound is exact. For
  a single entry, `Subgroup.index_centralizer_eq_ncard_of_card_le_card_mul_ncard` computes the
  class size from a subgroup of the centralizer and a set of exhibited conjugates.

## Main statements

* `List.sum_index_centralizer_le_card`: the centralizer indices of a pairwise nonconjugate list
  sum to at most the order of the group.
* `List.sum_index_centralizer_eq_card_iff`: they sum to exactly the order of the group if and only
  if every element of the group is conjugate to an entry of the list.
* `List.sum_index_centralizer_eq_card_of_card_le_sum` and
  `List.index_centralizer_eq_of_card_le_sum`: lower bounds on the class sizes of a pairwise
  nonconjugate list that sum to at least the order of the group give the mass criterion, and are
  then the exact class sizes.
* `TauCeti.sum_inv_natCard_centralizer_out_eq_one`: the reciprocals of the centralizer orders
  of chosen conjugacy-class representatives sum to one in a division semiring when the group order
  is invertible; `TauCeti.sum_inv_natCard_centralizer_out_eq_one_rat` is the rational case.
-/

public section

open scoped BigOperators

variable {G : Type*} [Group G]

namespace List

/-- For a pairwise nonconjugate list, the sum of the centralizer indices of its entries is the
sum of the sizes of the distinct conjugacy classes those entries represent. -/
private theorem sum_index_centralizer_eq_sum_card_carrier [DecidableEq (ConjClasses G)]
    (l : List G) (hl : l.Pairwise fun x y => ¬ IsConj x y) :
    (l.map fun x => (Subgroup.centralizer {x}).index).sum =
      ∑ C ∈ (l.map ConjClasses.mk).toFinset, C.carrier.ncard := by
  have hnodup : (l.map ConjClasses.mk).Nodup :=
    List.Pairwise.map ConjClasses.mk
      (fun x y hxy hmk => hxy (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)) hl
  rw [List.sum_toFinset _ hnodup, List.map_map]
  simp only [Function.comp_def, ConjClasses.ncard_carrier_mk]

/-- **The centralizer indices of pairwise nonconjugate elements sum to at most `|G|`.** Their
conjugacy classes are distinct, hence disjoint, and the class of `x` has `[G : C_G(x)]`
elements. -/
theorem sum_index_centralizer_le_card [Finite G] (l : List G)
    (hl : l.Pairwise fun x y => ¬ IsConj x y) :
    (l.map fun x => (Subgroup.centralizer {x}).index).sum ≤ Nat.card G := by
  classical
  have := Fintype.ofFinite (ConjClasses G)
  rw [sum_index_centralizer_eq_sum_card_carrier l hl, ← Group.sum_card_conj_classes_eq_card,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **The mass criterion for conjugacy-class representatives.** A list of pairwise nonconjugate
elements of a finite group meets every conjugacy class if and only if the centralizer indices
of its entries sum to the order of the group. -/
theorem sum_index_centralizer_eq_card_iff [Finite G] (l : List G)
    (hl : l.Pairwise fun x y => ¬ IsConj x y) :
    (l.map fun x => (Subgroup.centralizer {x}).index).sum = Nat.card G ↔
      ∀ g : G, ∃ x ∈ l, IsConj x g := by
  classical
  have := Fintype.ofFinite (ConjClasses G)
  set S := (l.map ConjClasses.mk).toFinset
  have hcover : (∀ g : G, ∃ x ∈ l, IsConj x g) ↔ ∀ C, C ∈ S := by
    rw [ConjClasses.forall_isConj]
    refine forall_congr' fun g => ?_
    simp only [S, List.mem_toFinset, List.mem_map, ConjClasses.mk_eq_mk_iff_isConj]
  rw [hcover, sum_index_centralizer_eq_sum_card_carrier l hl,
    ← Group.sum_card_conj_classes_eq_card, finsum_eq_sum_of_fintype,
    ← Finset.sum_sdiff (Finset.subset_univ S), right_eq_add, Finset.sum_eq_zero_iff]
  -- Every class has positive size, so the classes missed by `l` contribute zero only when there
  -- are none.
  refine ⟨fun h => ConjClasses.forall_isConj.mpr fun g => by_contra fun hg => ?_,
    fun h C hC => absurd (h C) (Finset.mem_sdiff.mp hC).2⟩
  have hg' := h _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg⟩)
  rw [ConjClasses.ncard_carrier_mk] at hg'
  exact Subgroup.index_ne_zero_of_finite hg'

/-- **The mass criterion from lower bounds on class sizes.** If `n x` is a lower bound for the
size of the class of each entry `x` of a pairwise nonconjugate list, and these bounds sum to at
least `|G|`, then the centralizer indices of the entries sum to `|G|`. By
`List.sum_index_centralizer_eq_card_iff` the list therefore meets every conjugacy class. -/
theorem sum_index_centralizer_eq_card_of_card_le_sum [Finite G] (l : List G)
    (hl : l.Pairwise fun x y => ¬ IsConj x y) {n : G → ℕ}
    (hn : ∀ x ∈ l, n x ≤ (Subgroup.centralizer {x}).index)
    (hsum : Nat.card G ≤ (l.map n).sum) :
    (l.map fun x => (Subgroup.centralizer {x}).index).sum = Nat.card G :=
  (l.sum_index_centralizer_le_card hl).antisymm (hsum.trans (sum_le_sum hn))

/-- **Lower bounds on class sizes that sum to the group order are exact.** If `n x` is a lower
bound for the size of the class of each entry `x` of a pairwise nonconjugate list, and these
bounds sum to at least `|G|`, then the class of each entry `x` has exactly `n x` elements. -/
theorem index_centralizer_eq_of_card_le_sum [Finite G] (l : List G)
    (hl : l.Pairwise fun x y => ¬ IsConj x y) {n : G → ℕ}
    (hn : ∀ x ∈ l, n x ≤ (Subgroup.centralizer {x}).index)
    (hsum : Nat.card G ≤ (l.map n).sum) {x : G} (hx : x ∈ l) :
    (Subgroup.centralizer {x}).index = n x := by
  by_contra hne
  have hlt := sum_lt_sum n (fun x => (Subgroup.centralizer {x}).index) hn
    ⟨x, hx, lt_of_le_of_ne (hn x hx) (Ne.symm hne)⟩
  exact (hlt.trans_le (l.sum_index_centralizer_le_card hl)).not_ge hsum

end List

namespace TauCeti

/-- **The reciprocal-centralizer class equation.** If the group order is invertible in a
 division semiring, the reciprocals of the centralizer orders of the chosen conjugacy-class
 representatives of a finite group sum to one. -/
theorem sum_inv_natCard_centralizer_out_eq_one {k : Type*} [DivisionSemiring k]
    (G : Type*) [Group G] [Finite G] (hG : IsUnit (Nat.card G : k)) :
    ∑ᶠ C : ConjClasses G, (Nat.card (Subgroup.centralizer {C.out}) : k)⁻¹ = 1 := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [finsum_eq_sum_of_fintype]
  calc
    ∑ C : ConjClasses G, (Nat.card (Subgroup.centralizer {C.out}) : k)⁻¹ =
        ∑ C : ConjClasses G, (Nat.card G : k)⁻¹ * (C.carrier.ncard : k) := by
      apply Finset.sum_congr rfl
      intro C _
      have hindex : C.carrier.ncard = (Subgroup.centralizer {C.out}).index :=
        calc
          C.carrier.ncard = (ConjClasses.mk C.out).carrier.ncard :=
            congrArg (fun D : ConjClasses G ↦ D.carrier.ncard) (ConjClasses.mk_out C).symm
          _ = (Subgroup.centralizer {C.out}).index := ConjClasses.ncard_carrier_mk C.out
      rw [← Subgroup.inv_natCard_mul_index (Subgroup.centralizer {C.out}) hG, ← hindex]
    _ = (Nat.card G : k)⁻¹ * (∑ C : ConjClasses G, (C.carrier.ncard : k)) := by
      rw [Finset.mul_sum]
    _ = 1 := by
      rw [← Nat.cast_sum, show ∑ C : ConjClasses G, C.carrier.ncard = Nat.card G by
        simpa [finsum_eq_sum_of_fintype] using Group.sum_card_conj_classes_eq_card G,
        inv_mul_cancel₀ hG.ne_zero]

/-- The rational reciprocal-centralizer identity, with no separate unit hypothesis. -/
theorem sum_inv_natCard_centralizer_out_eq_one_rat (G : Type*) [Group G] [Finite G] :
    ∑ᶠ C : ConjClasses G, (Nat.card (Subgroup.centralizer {C.out}) : ℚ)⁻¹ = 1 := by
  apply sum_inv_natCard_centralizer_out_eq_one
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.card_pos.ne')

end TauCeti
