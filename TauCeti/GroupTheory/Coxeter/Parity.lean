/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Coxeter.Basic

/-!
# The parity of the length and the order of a quotient of a Coxeter group

Let `(W, S)` be a Coxeter system. The length of an element of `W` has the parity of every word in
the simple reflections that represents it, because the parity of the length is a homomorphism
`CoxeterSystem.lengthParity` from `W` to the group with two elements. This file records that fact
for words and draws two consequences from it.

* An element of odd length has even order, possibly infinite
  (`CoxeterSystem.even_orderOf_of_odd_length`).
* A homomorphism from `W` that sends an element of odd length to one has an image of order
  dividing half the order of `W` (`CoxeterSystem.two_mul_natCard_range_dvd_natCard`). Stated for
  generators (`CoxeterSystem.two_mul_natCard_closure_range_dvd_natCard`): if a family of elements
  of a group satisfies the Coxeter relations of `W` and one further relation whose word has odd
  length, then twice the order of the subgroup it generates divides the order of `W`.

The orders are `Nat.card`, which is zero for an infinite group, so that the divisibility statements
hold without a finiteness hypothesis and have content when `W` is finite.

## Main results

* `CoxeterSystem.lengthParity_wordProd`: the parity homomorphism on the product of a word.
* `CoxeterSystem.length_wordProd_mod_two`, `CoxeterSystem.odd_length_wordProd_iff`,
  `CoxeterSystem.even_length_wordProd_iff`: the length of the product of a word has the parity of
  the length of the word.
* `CoxeterSystem.even_orderOf_of_odd_length`: an element of odd length has even order.
* `CoxeterSystem.two_mul_natCard_range_dvd_natCard`: the image of a homomorphism that sends an
  element of odd length to one has order dividing half the order of the Coxeter group.
* `CoxeterSystem.two_mul_natCard_closure_range_dvd_natCard`: the same for the subgroup generated
  by a family satisfying the Coxeter relations and a relation of odd length.
-/

public section

namespace CoxeterSystem

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### The parity of the length of the product of a word -/

/-- The parity homomorphism sends the product of a word in the simple reflections to the parity
of the length of the word. -/
theorem lengthParity_wordProd (ω : List B) :
    cs.lengthParity (cs.wordProd ω) = Multiplicative.ofAdd (ω.length : ZMod 2) := by
  simp [wordProd, map_list_prod, lengthParity_comp_simple, ← ofAdd_nsmul]

/-- The length of the product of a word in the simple reflections has the parity of the length of
the word. -/
theorem length_wordProd_mod_two (ω : List B) :
    cs.length (cs.wordProd ω) % 2 = ω.length % 2 := by
  have h := cs.lengthParity_wordProd ω
  rw [lengthParity_eq_ofAdd_length] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp (Multiplicative.ofAdd.injective h)

/-- The product of a word in the simple reflections has odd length exactly when the word has odd
length. -/
@[simp]
theorem odd_length_wordProd_iff (ω : List B) :
    Odd (cs.length (cs.wordProd ω)) ↔ Odd ω.length := by
  rw [Nat.odd_iff, Nat.odd_iff, length_wordProd_mod_two]

/-- The product of a word in the simple reflections has even length exactly when the word has even
length. -/
@[simp]
theorem even_length_wordProd_iff (ω : List B) :
    Even (cs.length (cs.wordProd ω)) ↔ Even ω.length := by
  rw [Nat.even_iff, Nat.even_iff, length_wordProd_mod_two]

/-! ### Elements of odd length -/

/-- **An element of odd length in a Coxeter group has even order.** The order is `orderOf`, which
is zero for an element of infinite order. -/
theorem even_orderOf_of_odd_length {w : W} (hw : Odd (cs.length w)) : Even (orderOf w) := by
  have h : orderOf (cs.lengthParity w) = 2 := by
    rw [lengthParity_eq_ofAdd_length, ZMod.natCast_eq_one_iff_odd.mpr hw,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  exact even_iff_two_dvd.mpr (h ▸ orderOf_map_dvd cs.lengthParity w)

/-- **A homomorphism from a Coxeter group that sends an element of odd length to one has an image
of order dividing half the order of the group**: twice the order of its range divides the order of
the Coxeter group. -/
theorem two_mul_natCard_range_dvd_natCard (f : W →* G) {w : W} (hw : Odd (cs.length w))
    (hfw : f w = 1) : 2 * Nat.card f.range ∣ Nat.card W := by
  rw [← Subgroup.card_ker_mul_card_range f]
  refine Nat.mul_dvd_mul_right ?_ _
  have h := orderOf_dvd_natCard (⟨w, f.mem_ker.mpr hfw⟩ : f.ker)
  rw [Subgroup.orderOf_mk] at h
  exact (even_iff_two_dvd.mp (cs.even_orderOf_of_odd_length hw)).trans h

include cs in
/-- **A family satisfying the Coxeter relations and a relation of odd length generates a subgroup
of order dividing half the order of the Coxeter group.** If the elements `f i` of a group satisfy
the relations `(f i * f j) ^ M i j = 1` of the Coxeter matrix, and the product of the `f i` along
some word of odd length is one, then twice the order of the subgroup generated by the `f i`
divides the order of the Coxeter group. -/
theorem two_mul_natCard_closure_range_dvd_natCard {f : B → G} (hf : M.IsLiftable f) {ω : List B}
    (hω : Odd ω.length) (h : (ω.map f).prod = 1) :
    2 * Nat.card (Subgroup.closure (Set.range f)) ∣ Nat.card W := by
  have hf' : cs.lift ⟨f, hf⟩ ∘ cs.simple = f := funext fun i ↦ cs.lift_apply_simple hf i
  have hω' : cs.lift ⟨f, hf⟩ (cs.wordProd ω) = 1 := by
    rw [wordProd, map_list_prod, List.map_map, hf', h]
  rw [← hf', ← cs.range_eq_closure_range_comp_simple]
  exact cs.two_mul_natCard_range_dvd_natCard _ ((cs.odd_length_wordProd_iff ω).mpr hω) hω'

end CoxeterSystem
