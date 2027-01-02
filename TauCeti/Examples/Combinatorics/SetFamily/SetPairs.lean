/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import TauCeti.Combinatorics.SetFamily.SetPairs
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Finset.Powerset

/-!
# Examples of set pairs

These examples exercise Bollobás's set-pairs inequality `Finset.sum_inv_choose_le_one`, its
corollary `Finset.card_le_choose_of_card_le`, and Frankl's skew set-pairs theorem
`Finset.card_le_choose_of_skew` (with its form `Fintype.card_le_choose_of_skew` for a finite
linearly ordered index type).

* The splittings of a set `U` of `a + b` elements: the pairs `(S, U \ S)` with `S` an
  `a`-element subset of `U`. Two distinct `a`-element subsets `S`, `T` of `U` satisfy
  `S ∩ (U \ T) ≠ ∅` (`Finset.inter_sdiff_nonempty_of_mem_powersetCard`), so the
  splittings satisfy the hypotheses of Bollobás's inequality, with equality: they are
  `C(a + b, a)` pairs, each of weight `1 / C(a + b, a)`
  (`TauCeti.Examples.SetPairs.sum_inv_choose_le_one_sharp`), and they attain the bound of its
  corollary (`TauCeti.Examples.SetPairs.card_le_choose_of_card_le_sharp`). Listed in any linear
  order they satisfy those of the skew theorem as well, and attain its bound `C(a + b, a)`
  (`TauCeti.Examples.SetPairs.card_le_choose_of_skew_sharp`).
* Taking for `B` the complement of `A` in a finite ground type turns the hypotheses of Bollobás's
  inequality into the condition that no member contains another, and the inequality into the
  Lubell–Yamamoto–Meshalkin inequality (Mathlib's
  `Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose`).
* The weighted inequality needs the condition for all `i ≠ j`. The pairs `({x}, ∅)` and
  `(∅, {x})` satisfy it for `i < j` but not for `i > j`, and their weights add up to
  `1 + 1 = 2 > 1` (`TauCeti.Examples.SetPairs.not_sum_inv_choose_le_one_singleton_empty`).
  Their sizes are at most `1` and `1`, so they satisfy the hypotheses of the skew theorem, whose
  bound `C(1 + 1, 1) = 2` they attain.
* For `k = l = 1` the pairs `({1}, {2})` and `({2}, {1})` satisfy the hypotheses of the skew
  theorem, and `2 = C(2, 1)`.
* For `k = 0` every `A i` is empty and meets no `B j`, so there is at most `1 = C(l, 0)` pair.

## References

* J. Matoušek, *Thirty-three Miniatures*, Student Mathematical Library 53, AMS (2010),
  Miniature 33.
* J. O'Neill and J. Verstraëte, *Bollobás-type inequalities on set k-tuples*, arXiv:1812.00537,
  Theorem 1.
-/

public section

open Finset

namespace TauCeti.Examples.SetPairs

variable {β : Type*} [DecidableEq β]

/-! ### The splittings of a set of `a + b` elements -/

section Splittings

variable {U : Finset β} {a b : ℕ}

/-- **Bollobás's inequality is sharp.** The splittings `(S, U \ S)` of a set `U` of `a + b`
elements, with `S` ranging over the `a`-element subsets of `U`, satisfy the hypotheses of
`Finset.sum_inv_choose_le_one`, and their weights `1 / C(#S + #(U \ S), #S)` add up to exactly
`1`. -/
theorem sum_inv_choose_le_one_sharp {𝕜 : Type*} [DivisionSemiring 𝕜] [CharZero 𝕜]
    (hU : #U = a + b) :
    (∀ S ∈ powersetCard a U, Disjoint S (U \ S)) ∧
      (∀ S ∈ powersetCard a U, ∀ T ∈ powersetCard a U, S ≠ T → (S ∩ (U \ T)).Nonempty) ∧
      ∑ S ∈ powersetCard a U, ((#S + #(U \ S)).choose #S : 𝕜)⁻¹ = 1 := by
  refine ⟨fun S _ ↦ disjoint_sdiff, fun S hS T hT ↦ inter_sdiff_nonempty_of_mem_powersetCard hS hT,
    ?_⟩
  rw [sum_congr rfl fun S hS ↦ by
    rw [card_sdiff_of_mem_powersetCard hU hS, (mem_powersetCard.mp hS).2]]
  simp [card_powersetCard, hU, (Nat.choose_pos (Nat.le_add_right a b)).ne']

/-- **The bound `C(a + b, a)` of Bollobás's inequality is attained.** The splittings `(S, U \ S)`
of a set `U` of `a + b` elements have sides of at most `a` and at most `b` elements, satisfy the
hypotheses of `Finset.card_le_choose_of_card_le`, and there are exactly `C(a + b, a)` of them. -/
theorem card_le_choose_of_card_le_sharp (hU : #U = a + b) :
    (∀ S ∈ powersetCard a U, #S ≤ a) ∧ (∀ S ∈ powersetCard a U, #(U \ S) ≤ b) ∧
      (∀ S ∈ powersetCard a U, Disjoint S (U \ S)) ∧
      (∀ S ∈ powersetCard a U, ∀ T ∈ powersetCard a U, S ≠ T → (S ∩ (U \ T)).Nonempty) ∧
      #(powersetCard a U) = (a + b).choose a :=
  ⟨fun S hS ↦ (mem_powersetCard.mp hS).2.le, fun S hS ↦ (card_sdiff_of_mem_powersetCard hU hS).le,
    fun S _ ↦ disjoint_sdiff, fun S hS T hT ↦ inter_sdiff_nonempty_of_mem_powersetCard hS hT,
    by rw [card_powersetCard, hU]⟩

/-- **The skew set-pairs theorem is sharp.** Listed in any linear order, by an equivalence `e` of a
finite linearly ordered type `ι` with the `k`-element subsets of a set `U` of `k + l` elements, the
splittings `(e i, U \ e i)` satisfy the hypotheses of `Fintype.card_le_choose_of_skew`, and there
are exactly `C(k + l, k)` of them. -/
theorem card_le_choose_of_skew_sharp {ι : Type*} [Fintype ι] [LinearOrder ι] {k l : ℕ}
    (hU : #U = k + l) (e : ι ≃ powersetCard k U) :
    (∀ i, #(e i : Finset β) ≤ k) ∧ (∀ i, #(U \ e i) ≤ l) ∧
      (∀ i, Disjoint (e i : Finset β) (U \ e i)) ∧
      (∀ i j, i < j → ((e i : Finset β) ∩ (U \ e j)).Nonempty) ∧
      Fintype.card ι = (k + l).choose k := by
  obtain ⟨hA, hB, -, hmeet, hcard⟩ := card_le_choose_of_card_le_sharp hU
  refine ⟨fun i ↦ hA _ (e i).property, fun i ↦ hB _ (e i).property, fun i ↦ disjoint_sdiff,
    fun i j hij ↦ hmeet _ (e i).property _ (e j).property
      (Subtype.coe_ne_coe.mpr (e.injective.ne hij.ne)), ?_⟩
  rw [Fintype.card_congr e, Fintype.card_coe, hcard]

end Splittings

/-! ### The Lubell–Yamamoto–Meshalkin inequality -/

-- For an antichain `𝒜` of subsets of a finite type, the pairs `(A, Aᶜ)` with `A ∈ 𝒜` satisfy the
-- hypotheses of Bollobás's inequality, which then reads `∑ A ∈ 𝒜, 1 / C(n, #A) ≤ 1`: this is
-- the Lubell–Yamamoto–Meshalkin inequality
-- `Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose`.
example {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {𝒜 : Finset (Finset α)} (h𝒜 : IsAntichain (· ⊆ ·) (SetLike.coe 𝒜)) :
    ∑ A ∈ 𝒜, ((Fintype.card α).choose #A : 𝕜)⁻¹ ≤ 1 := by
  have := sum_inv_choose_le_one (𝕜 := 𝕜) 𝒜 id compl (fun A _ ↦ disjoint_compl_right)
    fun A hA B hB hAB ↦ ?_
  · simpa [card_compl, Nat.add_sub_cancel' (card_le_univ _)] using this
  · obtain ⟨x, hxA, hxB⟩ := not_subset.mp (h𝒜 hA hB hAB)
    exact ⟨x, mem_inter.mpr ⟨hxA, mem_compl.mpr hxB⟩⟩

/-! ### The symmetric and the skew condition -/

/-- **The weighted inequality needs the symmetric condition.** The pairs `({x}, ∅)` and
`(∅, {x})`, indexed by `Fin 2`, consist of disjoint sets, and the first side of the pair `0` meets
the second side of the pair `1`, so they satisfy the skew condition. They violate the symmetric
condition of `Finset.sum_inv_choose_le_one`, since the first side of the pair `1`, which is empty,
does not meet the second side of the pair `0`, and their weights `1 / C(1, 1)` and `1 / C(1, 0)`
add up to `2`, more than `1`. -/
theorem not_sum_inv_choose_le_one_singleton_empty {𝕜 : Type*} [DivisionSemiring 𝕜] [PartialOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (x : β) :
    (∀ i, Disjoint (![{x}, ∅] i : Finset β) (![∅, {x}] i)) ∧
      (∀ i j : Fin 2, i < j → ((![{x}, ∅] i : Finset β) ∩ ![∅, {x}] j).Nonempty) ∧
      ¬((![{x}, ∅] 1 : Finset β) ∩ ![∅, {x}] 0).Nonempty ∧
      ¬∑ i : Fin 2, ((#(![{x}, ∅] i : Finset β) + #(![∅, {x}] i : Finset β)).choose
        #(![{x}, ∅] i : Finset β) : 𝕜)⁻¹ ≤ 1 := by
  simp [Fin.forall_fin_two, Fin.sum_univ_two, one_add_one_eq_two]

-- The pairs `({x}, ∅)` and `(∅, {x})` have sides of at most `1` element, so together with
-- `TauCeti.Examples.SetPairs.not_sum_inv_choose_le_one_singleton_empty` they satisfy the
-- hypotheses of the skew set-pairs theorem with `k = l = 1`, and attain its bound
-- `C(1 + 1, 1) = 2`.
example (x : β) :
    (∀ i, #(![{x}, ∅] i : Finset β) ≤ 1) ∧ (∀ i, #(![∅, {x}] i : Finset β) ≤ 1) ∧
      Fintype.card (Fin 2) = (1 + 1).choose 1 := by
  simp [Fin.forall_fin_two]

-- For `k = l = 1` the pairs `({1}, {2})` and `({2}, {1})` satisfy the hypotheses of the skew
-- set-pairs theorem, and they are `2 = C(1 + 1, 1)` pairs.
example :
    (∀ i, #(![{1}, {2}] i : Finset ℕ) ≤ 1) ∧ (∀ i, #(![{2}, {1}] i : Finset ℕ) ≤ 1) ∧
      (∀ i, Disjoint (![{1}, {2}] i : Finset ℕ) (![{2}, {1}] i)) ∧
      (∀ i j : Fin 2, i < j → ((![{1}, {2}] i : Finset ℕ) ∩ ![{2}, {1}] j).Nonempty) ∧
      Fintype.card (Fin 2) = (1 + 1).choose 1 := by
  decide

/-! ### The case `k = 0` -/

-- For `k = 0` every `A i` is empty and cannot meet any `B j`, so the skew set-pairs theorem
-- allows at most `C(0 + l, 0) = 1` pair.
example {ι : Type*} [Fintype ι] [LinearOrder ι] (A B : ι → Finset β) {l : ℕ}
    (hA : ∀ i, #(A i) ≤ 0) (hB : ∀ i, #(B i) ≤ l) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hmeet : ∀ i j, i < j → (A i ∩ B j).Nonempty) :
    Fintype.card ι ≤ 1 := by
  simpa using Fintype.card_le_choose_of_skew A B hA hB hdisj hmeet

-- Indeed, the empty sets `A i` force the index type to have at most one element directly.
example {ι : Type*} [Fintype ι] [LinearOrder ι] (A B : ι → Finset β) (hA : ∀ i, A i = ∅)
    (hmeet : ∀ i j, i < j → (A i ∩ B j).Nonempty) :
    Fintype.card ι ≤ 1 :=
  Fintype.card_le_one_iff.mpr fun i j ↦ by
    by_contra hij
    obtain h | h := lt_or_gt_of_ne hij
    · simpa [hA] using hmeet i j h
    · simpa [hA] using hmeet j i h

end TauCeti.Examples.SetPairs
