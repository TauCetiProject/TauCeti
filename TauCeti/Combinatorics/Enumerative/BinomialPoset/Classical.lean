/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.KrullDimension
public import TauCeti.Combinatorics.Enumerative.BinomialPoset
import TauCeti.Order.Chain.Infinite
import TauCeti.Order.Grade.Height
import TauCeti.Order.Grade.MaxChain

/-!
# The classical definition of binomial posets

`TauCeti.IsBinomialPoset P B` is stated for a poset `P` with a given grading by `ℕ`, and measures
the length of an interval by the grades of its ends. Classically no grading is given: a locally
finite poset with a least element is *binomial* if it has an infinite chain, all maximal chains of
an interval have the same number of elements, and any two intervals of length `n` have the same
number `B n` of maximal chains. Here the length of an interval `[s, t]` is the length of its longest
chains, `Order.krullDim (Set.Icc s t)`, where a chain of `n + 1` elements has length `n`.

This file proves that the two definitions agree. The grading in question is unique
(`GradeMinOrder.subsingleton_nat`), and the grade of an element is its height
(`TauCeti.grade_eq_height`), so being binomial does not depend on a choice of grading.

## Main results

* `TauCeti.isBinomialPoset_iff_krullDim`: for a graded poset, `TauCeti.IsBinomialPoset` expressed
  without the grading.
* `TauCeti.exists_isBinomialPoset_iff`: a poset has a grading for which it is binomial exactly when
  it is binomial in the classical sense, with the same factorial function.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Definition 3.18.2.
* The classical conditions are those of `EnumerativeCombinatorics.IsBinomialPoset` in
  `EnumerativeCombinatorics/Definitions.lean` of `AxiomMath/EnumerativeCombinatorics` (Colin Defant,
  Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Set

namespace TauCeti

variable {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] {B : ℕ → ℕ}

/-- A graded poset is binomial with factorial function `B` exactly when it has an infinite chain and
every interval of length `n` has `B n` maximal chains. The right side does not mention the
grading: the length of an interval is its Krull dimension, the length of its longest chains. -/
theorem isBinomialPoset_iff_krullDim [GradeMinOrder ℕ P] :
    IsBinomialPoset P B ↔ (∃ C : Set P, IsChain (· ≤ ·) C ∧ C.Infinite) ∧
      ∀ (s t : P) (n : ℕ), Order.krullDim (Icc s t) = n → Nat.card (Flag (Icc s t)) = B n := by
  rw [← nonempty_nat_orderEmbedding_iff]
  refine ⟨fun h ↦ ⟨h.infinite_chain, fun s t n hn ↦ ?_⟩, fun ⟨hchain, h⟩ ↦
    ⟨hchain, fun s t hst ↦ h s t _ (krullDim_Icc_eq_grade_sub_grade hst)⟩⟩
  have hst : s ≤ t := nonempty_Icc.1 <| nonempty_coe_sort.1 <|
    Order.krullDim_ne_bot_iff.1 (hn ▸ WithBot.natCast_ne_bot n)
  rw [krullDim_Icc_eq_grade_sub_grade hst] at hn
  rw [h.card_flag s t hst, Nat.cast_injective hn]

/-- **The classical definition of a binomial poset** (Stanley, Definition 3.18.2). A locally finite
poset with a least element has a grading for which it is binomial with factorial function `B`
exactly when it has an infinite chain, every maximal chain of an interval `[s, t]` of length `n` has
`n + 1` elements, and every interval of length `n` has `B n` maximal chains. The length of an
interval is its Krull dimension, the length of its longest chains. -/
theorem exists_isBinomialPoset_iff :
    (∃ _ : GradeMinOrder ℕ P, IsBinomialPoset P B) ↔
      (∃ C : Set P, IsChain (· ≤ ·) C ∧ C.Infinite) ∧
      (∀ s t : P, s ≤ t → ∀ C : Set (Icc s t), IsMaxChain (· ≤ ·) C →
        (C.ncard : WithBot ℕ∞) = Order.krullDim (Icc s t) + 1) ∧
      ∀ (s t : P) (n : ℕ), Order.krullDim (Icc s t) = n → Nat.card (Flag (Icc s t)) = B n := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨hchain, hgraded, hcard⟩ ↦ ?_⟩
  · obtain ⟨hchain, hcard⟩ := isBinomialPoset_iff_krullDim.1 h
    refine ⟨hchain, fun s t hst C hC ↦ ?_, hcard⟩
    rw [hC.ncard_eq_of_Icc hst, krullDim_Icc_eq_grade_sub_grade hst, Nat.cast_add_one]
  · -- The principal ideals of `P` are the intervals `[⊥, t]`, so their chains give a grading.
    obtain ⟨g⟩ : Nonempty (GradeMinOrder ℕ P) := by
      refine (nonempty_gradeMinOrder_iff finite_Iic).2 fun t ↦ ?_
      rw [← Icc_bot]
      exact fun C D hC hD ↦ Nat.cast_injective (R := WithBot ℕ∞) <|
        (hgraded ⊥ t bot_le C hC).trans (hgraded ⊥ t bot_le D hD).symm
    exact ⟨g, isBinomialPoset_iff_krullDim.2 ⟨hchain, hcard⟩⟩

end TauCeti
