/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Antichain
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Order.SymmetricChainDecomposition.Basic

import TauCeti.Order.SymmetricChainDecomposition.Sperner

/-!
# Peck orders

`TauCeti.IsPeck` combines rank symmetry, rank unimodality, and the strong Sperner property for a
finite `GradeOrder`. The rank numbers count the fibers of `grade ℕ`. The parameter `R` bounds
the grades and specifies the reflection `i ↦ R - i`; the levels at `0` and `R` may be empty.
The two-element chain `Finset (Fin 1)` gives a witness in `TauCeti.isPeck_finset_fin_one`.

Peck orders are the conclusion of the linear-algebraic criteria of Stanley (an order-raising
operator whose powers are bijective between opposite levels) and of Proctor (a representation of
`sl₂` compatible with the grading), which apply for instance to Young's lattice of partitions in
an `m × n` box. Writing `N k = #{x : α | grade ℕ x = k}`, this file also proves the first
consequences of the definition:

* the **Sperner property**: an antichain has at most `N (R / 2)` elements;
* the middle level is a largest level, and the upper half of **unimodality**: `N` is antitone
  from `R / 2` on.

A finite graded order with a symmetric chain decomposition of total rank `R` is Peck with rank
bound `R`.

## Main results

* `TauCeti.IsPeck.card_le_of_isAntichain`: the Sperner property of a Peck order.
* `TauCeti.IsPeck.card_filter_grade_eq_le_card_filter_grade_eq_half`: the middle level of a Peck
  order is a largest level.
* `TauCeti.IsPeck.antitoneOn_card_filter_grade_eq`: the rank numbers of a Peck order are antitone
  from the middle level on.
* `TauCeti.IsPeck.eq_of_forall_grade_le`: a Peck order with an element of grade `0` has its
  largest grade as rank bound.
* `Finpartition.IsSymmetricChainDecomposition.isPeck`: an order with a symmetric chain
  decomposition of total rank `R` is Peck with rank bound `R`.

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*, SIAM J.
  Algebraic Discrete Methods 1 (1980), 168–184.
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapters 4 and 6.
* K. Engel, *Sperner Theory*, Cambridge University Press, 1997.
-/

public section

open Finset Order
open scoped BigOperators

namespace TauCeti

/-- A finite `ℕ`-graded preorder is Peck with rank bound `R` if all grades are at most `R`,
the rank numbers are symmetric under `i ↦ R - i` and unimodal, and for each `k ≤ R + 1` a
family containing no chain of more than `k` elements is at most as large as the `k` largest levels
together. The levels at `0` and `R` need not be inhabited. -/
structure IsPeck (α : Type*) [Preorder α] [Fintype α] [GradeOrder ℕ α] (R : ℕ) : Prop where
  /-- All elements have grade at most `R`. -/
  grade_le (x : α) : grade ℕ x ≤ R
  /-- The levels `R - i` and `i` have equal cardinalities when `i ≤ R`. -/
  rank_symmetric {i : ℕ} (hi : i ≤ R) :
    #{x : α | grade ℕ x = R - i} = #{x : α | grade ℕ x = i}
  /-- The rank numbers are nondecreasing up to `R / 2`; symmetry gives the other half. -/
  rank_unimodal : MonotoneOn (fun i ↦ #{x : α | grade ℕ x = i}) (Set.Iic (R / 2))
  /-- If every chain in `s` has at most `k` elements, then `s` is no larger than the union of the
  `k` largest levels, whose sizes are listed from the middle outwards. -/
  card_le_sum_of_forall_isChain {s : Finset α} {k : ℕ} (hk : k ≤ R + 1)
    (hs : ∀ t ⊆ s, IsChain (· ≤ ·) (t : Set α) → #t ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2}

/-- The two-element chain `Finset (Fin 1)` is Peck of total rank `1` under inclusion. -/
theorem isPeck_finset_fin_one : IsPeck (Finset (Fin 1)) 1 := by
  have hlevel {i : ℕ} (hi : i ≤ 1) : #{x : Finset (Fin 1) | grade ℕ x = i} = 1 := by
    have hfiber : ({x : Finset (Fin 1) | grade ℕ x = i} : Finset (Finset (Fin 1))) =
        (univ : Finset (Fin 1)).powersetCard i := by
      rw [← Finset.univ_filter_card_eq (Fin 1) i]
      exact Finset.filter_congr fun x _ ↦ by rw [Finset.grade_eq]
    rw [hfiber, card_powersetCard, card_univ, Fintype.card_fin]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact Nat.choose_zero_right 1
    · exact Nat.choose_one_right 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simpa only [Finset.grade_eq, Fintype.card_fin] using x.card_le_univ
  · intro i hi
    rw [hlevel (Nat.sub_le ..), hlevel hi]
  · intro i _ j hj hij
    have hj' : j ≤ 1 / 2 := Set.mem_Iic.mp hj
    have heq : i = j := by omega
    exact heq ▸ le_rfl
  · intro s k _ hs
    have hchain : IsChain (· ≤ ·) (s : Set (Finset (Fin 1))) := by
      intro a _ b _ _
      rcases a.eq_empty_or_nonempty with rfl | ha
      · exact .inl (empty_subset b)
      · exact .inr (ha.eq_univ ▸ subset_univ b)
    calc
      #s ≤ k := hs s Subset.rfl hchain
      _ = _ := by
        symm
        calc
          _ = #(Icc 1 k) * 1 := sum_const_nat fun j _ ↦ hlevel (by omega)
          _ = k := by simp

namespace IsPeck

variable {α : Type*} [Preorder α] [Fintype α] [GradeOrder ℕ α] {R : ℕ} (h : IsPeck α R)
include h

/-- **Sperner property.** In a Peck order with rank bound `R`, no antichain has more elements than
the middle level `R / 2`. -/
theorem card_le_of_isAntichain {s : Finset α} (hs : IsAntichain (· ≤ ·) (s : Set α)) :
    #s ≤ #{x : α | grade ℕ x = R / 2} := by
  simpa using h.card_le_sum_of_forall_isChain (k := 1) (by omega) fun t hts ht ↦
    card_le_one.2 fun x hx y hy ↦
      subsingleton_of_isChain_of_isAntichain ht (hs.subset (coe_subset.2 hts)) hx hy

/-- In a Peck order with rank bound `R`, the levels above `R` are empty. -/
theorem card_filter_grade_eq_eq_zero {k : ℕ} (hk : R < k) : #{x : α | grade ℕ x = k} = 0 :=
  card_eq_zero.2 <| filter_eq_empty_iff.2 fun x _ hx ↦ by
    have := h.grade_le x
    omega

/-- In a Peck order with rank bound `R`, the middle level `R / 2` is a largest level. -/
theorem card_filter_grade_eq_le_card_filter_grade_eq_half (k : ℕ) :
    #{x : α | grade ℕ x = k} ≤ #{x : α | grade ℕ x = R / 2} := by
  rcases lt_or_ge R k with hk | hk
  · exact (h.card_filter_grade_eq_eq_zero hk).trans_le (Nat.zero_le _)
  rcases le_or_gt k (R / 2) with hk' | hk'
  · exact h.rank_unimodal (Set.mem_Iic.2 hk') (Set.mem_Iic.2 le_rfl) hk'
  -- Above the middle, reflect `k` to `R - k ≤ R / 2` and use the lower half.
  rw [← h.rank_symmetric hk]
  exact h.rank_unimodal (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 le_rfl) (by omega)

/-- **Unimodality of the rank numbers, upper half.** In a Peck order with rank bound `R`, the size
of level `k` is antitone in `k` for `k ≥ R / 2`. -/
theorem antitoneOn_card_filter_grade_eq :
    AntitoneOn (fun k ↦ #{x : α | grade ℕ x = k}) (Set.Ici (R / 2)) := by
  intro k hk l _ hkl
  simp only [Set.mem_Ici] at hk
  dsimp only
  rcases lt_or_ge R l with hl | hl
  · exact (h.card_filter_grade_eq_eq_zero hl).trans_le (Nat.zero_le _)
  rcases hk.eq_or_lt with rfl | hk
  · exact h.card_filter_grade_eq_le_card_filter_grade_eq_half l
  -- Above the middle, reflect `k ≤ l` to `R - l ≤ R - k ≤ R / 2` and use the lower half.
  rw [← h.rank_symmetric hl, ← h.rank_symmetric (hkl.trans hl)]
  exact h.rank_unimodal (by simp only [Set.mem_Iic]; omega)
    (by simp only [Set.mem_Iic]; omega) (by omega)

/-- The rank bound of a Peck order with an element of grade `0` is its largest grade: if every
grade is at most `n` and some element has grade `n`, then `R = n`. -/
theorem eq_of_forall_grade_le {n : ℕ} (hle : ∀ x : α, grade ℕ x ≤ n) {x₀ y₀ : α}
    (hx₀ : grade ℕ x₀ = n) (hy₀ : grade ℕ y₀ = 0) : R = n := by
  refine (hx₀ ▸ h.grade_le x₀).antisymm' (not_lt.1 fun hnR ↦ ?_)
  -- Above `n` the levels are empty, so symmetry empties level `0`, which contains `y₀`.
  have hsymm := h.rank_symmetric (Nat.zero_le R)
  rw [Nat.sub_zero, card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx ↦ by
    have := hle x
    omega)] at hsymm
  exact (card_pos.2 ⟨y₀, mem_filter.2 ⟨mem_univ _, hy₀⟩⟩).ne' hsymm.symm

end IsPeck

end TauCeti

namespace Finpartition.IsSymmetricChainDecomposition

variable {α : Type*} [PartialOrder α] [GradeOrder ℕ α] [Fintype α] [DecidableEq α]
  {P : Finpartition (univ : Finset α)} {R : ℕ}

/-- A finite graded order with a symmetric chain decomposition of total rank `R` is Peck with rank
bound `R`. -/
theorem isPeck (hP : P.IsSymmetricChainDecomposition R) : TauCeti.IsPeck α R where
  grade_le := hP.grade_le
  rank_symmetric := hP.card_filter_grade_eq_sub
  rank_unimodal := hP.monotoneOn_card_filter_grade_eq
  card_le_sum_of_forall_isChain _ := hP.card_le_sum_of_forall_isChain

end Finpartition.IsSymmetricChainDecomposition
