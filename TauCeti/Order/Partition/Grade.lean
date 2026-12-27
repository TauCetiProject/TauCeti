/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import TauCeti.Order.Partition.Setoid

import TauCeti.Order.Grade.MaxChain
import TauCeti.Order.Partition.Cover

/-!
# The grading of the partition lattice

The partitions of a finite set `s`, ordered by refinement, are graded by the number of points of `s`
minus the number of parts: the partition into singletons has grade `0`, and merging two parts raises
the grade by one. The same holds for the equivalence relations on a finite type, with classes in
place of parts, and the correspondence between partitions and equivalence relations matches the two
gradings.

The number of parts itself is not a grade, since it decreases along refinement.

The ranks of the partition lattices of finitely many finite sets determine the number of elements of
the maximal chains of their product.

## Main declarations

* `Finpartition.instGradeMinOrderNat`: the grading of the partitions of a finite set, with
  `Finpartition.grade_eq` its value.
* `Setoid.instGradeMinOrderNat`: the grading of the equivalence relations on a finite type, with
  `Setoid.grade_eq` its value.
* `Finpartition.grade_top`, `Setoid.grade_top`: the rank of the partition lattice of `n` points is
  `n - 1`.
* `IsMaxChain.ncard_eq_of_pi_finpartition`: the maximal chains of a product of partition lattices
  have one element more than the sum of the ranks of the factors.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.10.4.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, §5.5, the properties of types following
  Definition 5.5.1, for products of partition lattices.
* `IsMaxChain.ncard_eq_of_pi_finpartition` follows the statement of `isGradedOfRank_pi_finpartition`
  in `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The partitions of a finite set `s` are graded by the number of points of `s` minus the number
of parts. -/
instance instGradeMinOrderNat : GradeMinOrder ℕ (Finpartition s) where
  grade P := #s - #P.parts
  grade_strictMono P Q h := by
    have := card_parts_strictAnti h
    have := P.card_parts_le_card
    dsimp only at *
    omega
  covBy_grade P Q h := by
    have := (covBy_iff_le_and_card.1 h).2
    have := P.card_parts_le_card
    rw [Nat.covBy_iff_add_one_eq]
    omega
  isMin_grade P h := by
    rw [h.eq_bot, card_bot, Nat.sub_self]
    exact isMin_bot

/-- The grade of a partition of `s` is the number of points of `s` minus the number of parts. -/
theorem grade_eq (P : Finpartition s) : grade ℕ P = #s - #P.parts :=
  (rfl)

/-- The grade of a partition of `s` and its number of parts add up to the number of points
of `s`. -/
theorem grade_add_card_parts (P : Finpartition s) : grade ℕ P + #P.parts = #s := by
  rw [grade_eq, Nat.sub_add_cancel P.card_parts_le_card]

/-- The partition lattice of a finite set `s` has rank `#s - 1`. -/
@[simp]
theorem grade_top : grade ℕ (⊤ : Finpartition s) = #s - 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [grade_eq]
  · rw [grade_eq, parts_top hs.ne_empty, card_singleton]

end Finpartition

/-- Every maximal chain of a finite product of the partition lattices of finite sets `s i` has
`∑ i, (#(s i) - 1) + 1` elements. The sets may be empty: the empty set has one partition, and its
summand is `0`. -/
theorem IsMaxChain.ncard_eq_of_pi_finpartition {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] {s : ∀ i, Finset (α i)} {C : Set (∀ i, Finpartition (s i))}
    (hC : IsMaxChain (· ≤ ·) C) : C.ncard = ∑ i, (#(s i) - 1) + 1 :=
  hC.ncard_eq_sum_add_one fun i D hD => by
    rw [hD.ncard_eq_grade_add_one (isGreatest_top_iff.2 hD.top_mem), Finpartition.grade_top]

namespace Setoid

variable {α : Type*} [Finite α]

/-- The equivalence relations on a finite type are graded by the number of points minus the number
of classes. -/
noncomputable instance instGradeMinOrderNat : GradeMinOrder ℕ (Setoid α) := by
  classical
  letI := Fintype.ofFinite α
  exact GradeMinOrder.liftRight Finpartition.equivSetoid.symm (OrderIso.strictMono _)
    (fun _ _ => (apply_covBy_apply_iff _).2) fun _ => (OrderIso.isMin_apply _).2

/-- The grade of an equivalence relation on a finite type is the number of points minus the number
of classes. -/
theorem grade_eq (r : Setoid α) : grade ℕ r = Nat.card α - Nat.card (Quotient r) := by
  classical
  let := Fintype.ofFinite α
  -- The grading is lifted from partitions, so this holds by the definition of the instance.
  have h : grade ℕ r = grade ℕ (Finpartition.equivSetoid.symm r) := rfl
  rw [h, Finpartition.grade_eq, Finpartition.equivSetoid_symm_apply, card_parts_blocks, card_univ,
    ← Nat.card_eq_fintype_card]

/-- The grade of an equivalence relation on a finite type and its number of classes add up to the
number of points. -/
theorem grade_add_card_quotient (r : Setoid α) :
    grade ℕ r + Nat.card (Quotient r) = Nat.card α := by
  rw [grade_eq, Nat.sub_add_cancel (Nat.card_le_card_of_surjective _ Quotient.mk_surjective)]

end Setoid

namespace Finpartition

/-- The correspondence between partitions of a finite type and equivalence relations preserves the
grade. -/
@[simp]
theorem grade_equivSetoid {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (univ : Finset α)) : grade ℕ (equivSetoid P) = grade ℕ P := by
  rw [Setoid.grade_eq, grade_eq, card_quotient_equivSetoid, card_univ, Nat.card_eq_fintype_card]

/-- The correspondence between partitions of a finite set `s` and equivalence relations on `s`
preserves the grade. -/
@[simp]
theorem grade_equivSetoidCoe {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) :
    grade ℕ (equivSetoidCoe s P) = grade ℕ P := by
  rw [Setoid.grade_eq, grade_eq, card_quotient_equivSetoidCoe, Nat.card_eq_fintype_card,
    Fintype.card_coe]

end Finpartition

namespace Setoid

/-- The lattice of equivalence relations on a finite type `α` has rank `Nat.card α - 1`. -/
@[simp]
theorem grade_top {α : Type*} [Finite α] : grade ℕ (⊤ : Setoid α) = Nat.card α - 1 := by
  classical
  let := Fintype.ofFinite α
  rw [← OrderIso.map_top Finpartition.equivSetoid, Finpartition.grade_equivSetoid,
    Finpartition.grade_top, card_univ, Nat.card_eq_fintype_card]

end Setoid
