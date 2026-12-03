/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Order.SymmetricChainDecomposition.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Order.SymmetricChainDecomposition.Sperner

/-!
# Peck orders

Let `α` be a finite partial order graded by `ℕ`, and write `N k = #{x : α | grade ℕ x = k}` for
the size of level `k`. Following Stanley, `α` is *Peck of total rank `R`* if every element has
grade at most `R` and

* its rank numbers are *symmetric*: `N (R - k) = N k` for `k ≤ R`;
* its rank numbers are *unimodal*: `N` is monotone on `[0, R / 2]`;
* it is *strongly Sperner*: for `k ≤ R + 1`, a set containing no chain of `k + 1` elements has at
  most `∑ j ∈ Icc 1 k, N ((R + 1 - j) / 2)` elements.

By symmetry and unimodality, the numbers `N ((R + 1 - j) / 2)` for `j = 1, …, k` are the sizes of
`k` largest levels, so the bound in the last clause is the total size of the `k` largest levels.

Peck orders are the conclusion of the linear-algebraic criteria of Stanley (an order-raising
operator whose powers are bijective between opposite levels) and of Proctor (a representation of
`sl₂` compatible with the grading), which apply for instance to Young's lattice of partitions in
an `m × n` box. This file contains the definition and its first consequences:

* the **Sperner property**: an antichain has at most `N (R / 2)` elements, so the middle level is
  a largest level;
* the upper half of **unimodality**: `N` is antitone from `R / 2` on.

A finite graded order with a symmetric chain decomposition of total rank `R` is Peck of total
rank `R`.

## Main definitions

* `TauCeti.IsPeck α R`: the finite graded order `α` is Peck of total rank `R`.

## Main results

* `TauCeti.IsPeck.card_le_of_isAntichain`: the Sperner property of a Peck order.
* `TauCeti.IsPeck.card_filter_grade_eq_le_card_filter_grade_eq_half`: the middle level of a Peck
  order is a largest level.
* `TauCeti.IsPeck.antitoneOn_card_filter_grade_eq`: the rank numbers of a Peck order are antitone
  from the middle level on.
* `Finpartition.IsSymmetricChainDecomposition.isPeck`: an order with a symmetric chain
  decomposition of total rank `R` is Peck of total rank `R`.

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*, SIAM J.
  Algebraic Discrete Methods 1 (1980), 168–184.
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapters 4 and 6.
* K. Engel, *Sperner Theory*, Cambridge University Press, 1997.
-/

public section

open Finset

namespace TauCeti

variable (α : Type*) [PartialOrder α] [GradeOrder ℕ α] [Fintype α]

/-- A finite `ℕ`-graded order `α` is *Peck of total rank `R`* if every element has grade at most
`R`, its rank numbers `N k = #{x : α | grade ℕ x = k}` are symmetric (`N (R - k) = N k` for
`k ≤ R`) and unimodal (monotone on `[0, R / 2]`), and it is strongly Sperner: for `k ≤ R + 1`, a
set containing no chain of `k + 1` elements has at most as many elements as the `k` largest levels
together, `∑ j ∈ Icc 1 k, N ((R + 1 - j) / 2)`. -/
structure IsPeck (R : ℕ) : Prop where
  /-- Every element has grade at most `R`. -/
  grade_le (x : α) : grade ℕ x ≤ R
  /-- The rank numbers are symmetric about `R / 2`. -/
  card_filter_grade_eq_sub {k : ℕ} (hk : k ≤ R) :
    #{x : α | grade ℕ x = R - k} = #{x : α | grade ℕ x = k}
  /-- The rank numbers are monotone up to the middle level `R / 2`. -/
  monotoneOn_card_filter_grade_eq :
    MonotoneOn (fun k ↦ #{x : α | grade ℕ x = k}) (Set.Iic (R / 2))
  /-- The strongly Sperner property: for `k ≤ R + 1`, a set containing no chain of `k + 1`
  elements has at most as many elements as the `k` largest levels together. -/
  card_le_sum_of_forall_isChain {k : ℕ} (hk : k ≤ R + 1) {s : Finset α}
    (hs : ∀ t ⊆ s, IsChain (· ≤ ·) (t : Set α) → #t ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2}

namespace IsPeck

variable {α} {R : ℕ} (h : IsPeck α R)
include h

/-- **Sperner property.** In a Peck order of total rank `R`, no antichain has more elements than
the middle level `R / 2`. -/
theorem card_le_of_isAntichain {s : Finset α} (hs : IsAntichain (· ≤ ·) (s : Set α)) :
    #s ≤ #{x : α | grade ℕ x = R / 2} := by
  simpa using h.card_le_sum_of_forall_isChain (k := 1) (by omega) fun t hts ht ↦
    card_le_one.2 fun x hx y hy ↦
      subsingleton_of_isChain_of_isAntichain ht (hs.subset (coe_subset.2 hts)) hx hy

/-- In a Peck order of total rank `R`, the middle level `R / 2` is a largest level. -/
theorem card_filter_grade_eq_le_card_filter_grade_eq_half (k : ℕ) :
    #{x : α | grade ℕ x = k} ≤ #{x : α | grade ℕ x = R / 2} :=
  h.card_le_of_isAntichain <| .of_strictMonoOn_antitoneOn (f := grade ℕ)
    (grade_strictMono.strictMonoOn _) fun x hx y hy _ ↦ by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      rw [hx, hy]

/-- **Unimodality of the rank numbers, upper half.** In a Peck order of total rank `R`, the size
of level `k` is antitone in `k` for `k ≥ R / 2`. -/
theorem antitoneOn_card_filter_grade_eq :
    AntitoneOn (fun k ↦ #{x : α | grade ℕ x = k}) (Set.Ici (R / 2)) := by
  intro k hk l _ hkl
  simp only [Set.mem_Ici] at hk
  dsimp only
  rcases lt_or_ge R l with hl | hl
  · -- Levels above the total rank are empty.
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx ↦ ?_)).trans_le (Nat.zero_le _)
    have := h.grade_le x
    omega
  rcases hk.eq_or_lt with rfl | hk
  · exact h.card_filter_grade_eq_le_card_filter_grade_eq_half l
  -- Above the middle, reflect `k ≤ l` to `R - l ≤ R - k ≤ R / 2` and use the lower half.
  rw [← h.card_filter_grade_eq_sub hl, ← h.card_filter_grade_eq_sub (hkl.trans hl)]
  exact h.monotoneOn_card_filter_grade_eq (by simp only [Set.mem_Iic]; omega)
    (by simp only [Set.mem_Iic]; omega) (by omega)

end IsPeck

end TauCeti

namespace Finpartition.IsSymmetricChainDecomposition

variable {α : Type*} [PartialOrder α] [GradeOrder ℕ α] [Fintype α] [DecidableEq α]
  {P : Finpartition (univ : Finset α)} {R : ℕ}

/-- A finite graded order with a symmetric chain decomposition of total rank `R` is Peck of total
rank `R`. -/
theorem isPeck (hP : P.IsSymmetricChainDecomposition R) : TauCeti.IsPeck α R where
  grade_le := hP.grade_le
  card_filter_grade_eq_sub := hP.card_filter_grade_eq_sub
  monotoneOn_card_filter_grade_eq := hP.monotoneOn_card_filter_grade_eq
  card_le_sum_of_forall_isChain _ := hP.card_le_sum_of_forall_isChain

end Finpartition.IsSymmetricChainDecomposition
