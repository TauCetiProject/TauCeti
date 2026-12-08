/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Exact cover as quadratic binary optimization

Let `S : ι → Finset α` be a family of subsets of a finite type `α`. A configuration
`x : ι → Bool` selects the sets `S i` with `x i` true, and it is an **exact cover**
(`TauCeti.IsExactCover`) when every element of `α` lies in exactly one selected set.

The exact cover problem has the penalty formulation
`exactCoverEnergy S A B x = A * ∑ a, (1 - #{i | x i ∧ a ∈ S i}) ^ 2 + B * #{i | x i}`.
It is a quadratic function of the bits `bit x i` plus the constant `A * card α`, with the explicit
coefficient matrix of `TauCeti.exactCoverEnergy_eq_qubo_add_const`. Its first term vanishes
exactly at the exact covers, and is at least `A` elsewhere. Consequently:

* for `A > 0` and `B = 0`, if an exact cover exists, the minimizers are exactly the exact covers;
* for `A > card α * B > 0`, if an exact cover exists, the minimizers are exactly the exact covers
  with the fewest sets. An exact cover with the fewest sets selects no empty set, so it has at
  most `card α` sets and energy at most `card α * B < A`, which every configuration that is not
  an exact cover exceeds.

## Main definitions

* `TauCeti.IsExactCover S x`: the sets selected by `x` cover every element exactly once.
* `TauCeti.exactCoverEnergy S A B`: the penalty function of the exact cover problem.

## Main results

* `TauCeti.isExactCover_iff_card_eq_one`, `TauCeti.isExactCover_iff`: exact covers in terms of
  the number of selected sets containing each element, and as pairwise disjoint covering
  families.
* `TauCeti.IsExactCover.card_le`: an exact cover by nonempty sets has at most `card α` sets.
* `TauCeti.exactCoverEnergy_eq_qubo_add_const`: the energy is a quadratic pseudo-Boolean function
  plus a constant.
* `TauCeti.exactCoverEnergy_eq_iff_isExactCover`: for `A ≠ 0`, the penalty term vanishes exactly
  at the exact covers.
* `TauCeti.isMinOn_exactCoverEnergy_zero_iff`, `TauCeti.isMinOn_exactCoverEnergy_iff`: the
  minimizers for `B = 0` and for `A > card α * B > 0`.

## References

* A. Lucas, *Ising formulations of many NP problems*, Front. Phys. **2** (2014), 5,
  arXiv:1302.5843, §4.1, equations (28)–(29).
-/

noncomputable section

public section

open Finset

namespace TauCeti

variable {ι α : Type*}

/-! ### Exact covers -/

/-- The sets `S i` selected by the configuration `x` (those with `x i` true) form an **exact
cover** of `α`: every element of `α` lies in exactly one of them. -/
def IsExactCover (S : ι → Finset α) (x : ι → Bool) : Prop :=
  ∀ a, ∃! i, x i ∧ a ∈ S i

theorem isExactCover_def {S : ι → Finset α} {x : ι → Bool} :
    IsExactCover S x ↔ ∀ a, ∃! i, x i ∧ a ∈ S i :=
  Iff.rfl

/-- The selected sets form an exact cover exactly when they are pairwise disjoint and cover every
element. -/
theorem isExactCover_iff {S : ι → Finset α} {x : ι → Bool} :
    IsExactCover S x ↔
      ({i | x i} : Set ι).PairwiseDisjoint S ∧ ∀ a, ∃ i, x i ∧ a ∈ S i := by
  refine ⟨fun h ↦ ⟨fun i hi j hj hij ↦ disjoint_left.2 fun a hai haj ↦
      hij ((h a).unique ⟨hi, hai⟩ ⟨hj, haj⟩), fun a ↦ (h a).exists⟩,
    fun ⟨hd, hc⟩ a ↦ ?_⟩
  obtain ⟨i, hi, hai⟩ := hc a
  refine ⟨i, ⟨hi, hai⟩, fun j ⟨hj, haj⟩ ↦ ?_⟩
  by_contra hji
  exact disjoint_left.1 (hd hj hi hji) haj hai

/-- Dropping the empty sets from an exact cover leaves an exact cover. -/
theorem IsExactCover.filter_nonempty {S : ι → Finset α} {x : ι → Bool} (h : IsExactCover S x) :
    IsExactCover S fun i ↦ x i && decide (S i).Nonempty := by
  intro a
  obtain ⟨i, ⟨hi, hai⟩, huniq⟩ := h a
  refine ⟨i, ⟨by simpa [hi] using ⟨a, hai⟩, hai⟩, fun j ⟨hj, haj⟩ ↦ huniq j ⟨?_, haj⟩⟩
  simp only [Bool.and_eq_true] at hj
  exact hj.1

variable [Fintype ι]

section DecidableEq

variable [DecidableEq α]

/-- The selected sets form an exact cover exactly when every element lies in exactly one selected
set, counted with the index. -/
theorem isExactCover_iff_card_eq_one {S : ι → Finset α} {x : ι → Bool} :
    IsExactCover S x ↔ ∀ a, #{i | x i ∧ a ∈ S i} = 1 := by
  simp only [card_eq_one_iff_existsUnique, mem_filter, mem_univ, true_and, isExactCover_def]

end DecidableEq

variable [Fintype α]

/-- An exact cover by nonempty sets has at most `card α` sets. -/
theorem IsExactCover.card_le {S : ι → Finset α} {x : ι → Bool} (h : IsExactCover S x)
    (hS : ∀ i, x i → (S i).Nonempty) : #{i | x i} ≤ Fintype.card α := by
  rw [← card_univ]
  refine card_le_card_of_forall_subsingleton (fun i a ↦ a ∈ S i) (fun i hi ↦ ?_)
    fun a _ i hi j hj ↦ (h a).unique ⟨(mem_filter.1 hi.1).2, hi.2⟩ ⟨(mem_filter.1 hj.1).2, hj.2⟩
  obtain ⟨a, ha⟩ := hS i (mem_filter.1 hi).2
  exact ⟨a, mem_univ a, ha⟩

/-- Every exact cover can be shrunk to an exact cover with at most `card α` sets, by dropping its
empty sets. -/
theorem IsExactCover.exists_card_le {S : ι → Finset α} {x : ι → Bool} (h : IsExactCover S x) :
    ∃ y, IsExactCover S y ∧ #{i | y i} ≤ #{i | x i} ∧ #{i | y i} ≤ Fintype.card α := by
  refine ⟨_, h.filter_nonempty, card_le_card fun i hi ↦ ?_,
    h.filter_nonempty.card_le fun i hi ↦ ?_⟩ <;>
  simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
  exacts [hi.1, hi.2]

/-- An exact cover with the fewest sets has at most `card α` sets. -/
theorem IsExactCover.card_le_of_forall_card_le {S : ι → Finset α} {x : ι → Bool}
    (h : IsExactCover S x) (hmin : ∀ y, IsExactCover S y → #{i | x i} ≤ #{i | y i}) :
    #{i | x i} ≤ Fintype.card α := by
  obtain ⟨y, hy, -, hyα⟩ := h.exists_card_le
  exact (hmin y hy).trans hyα

/-! ### The penalty function -/

variable [DecidableEq α]

/-- The **exact cover energy** `A * ∑ a, (1 - #{i | x i ∧ a ∈ S i}) ^ 2 + B * #{i | x i}`: the
first term penalizes, for each element `a`, the deviation from `1` of the number of selected sets
containing `a`, and the second counts the selected sets. -/
def exactCoverEnergy (S : ι → Finset α) (A B : ℝ) (x : ι → Bool) : ℝ :=
  A * ∑ a, (1 - (#{i | x i ∧ a ∈ S i} : ℝ)) ^ 2 + B * #{i | x i}

theorem exactCoverEnergy_def (S : ι → Finset α) (A B : ℝ) (x : ι → Bool) :
    exactCoverEnergy S A B x =
      A * ∑ a, (1 - (#{i | x i ∧ a ∈ S i} : ℝ)) ^ 2 + B * #{i | x i} :=
  (rfl)

omit [Fintype α] in
/-- The number of selected sets containing `a`, as a sum of bits. -/
private theorem cast_card_filter_eq_sum_bit (S : ι → Finset α) (x : ι → Bool) (a : α) :
    (#{i | x i ∧ a ∈ S i} : ℝ) = ∑ i, bit x i * if a ∈ S i then 1 else 0 := by
  rw [natCast_card_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : x i <;> simp [h]

/-- Counting incidences between elements and selected sets: summing over `a` the number of
selected sets containing `a` gives the total size of the selected sets. -/
private theorem sum_cast_card_filter (S : ι → Finset α) (x : ι → Bool) :
    ∑ a, (#{i | x i ∧ a ∈ S i} : ℝ) = ∑ i, (#(S i) : ℝ) * bit x i := by
  simp only [cast_card_filter_eq_sum_bit]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, ← filter_univ_mem (S i), natCast_card_filter, mul_comm]
  simp

/-- Summing over `a` the square of the number of selected sets containing `a` gives the number
of incidences between pairs of selected sets and their common elements. -/
private theorem sum_cast_card_filter_sq (S : ι → Finset α) (x : ι → Bool) :
    ∑ a, (#{i | x i ∧ a ∈ S i} : ℝ) ^ 2 = ∑ i, ∑ j, (#(S i ∩ S j) : ℝ) * bit x i * bit x j := by
  simp only [cast_card_filter_eq_sum_bit, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← filter_mem_eq_inter, ← filter_univ_mem (S i), filter_filter, natCast_card_filter,
    sum_mul, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S i <;> by_cases hb : a ∈ S j <;> simp [ha, hb, mul_comm]

/-- The exact cover energy is the quadratic pseudo-Boolean function whose coefficient matrix has
the entries `A * #(S i ∩ S j)`, minus `2 * A * #(S i) - B` on the diagonal, plus the constant
`A * card α`. -/
theorem exactCoverEnergy_eq_qubo_add_const [DecidableEq ι] (S : ι → Finset α) (A B : ℝ)
    (x : ι → Bool) :
    exactCoverEnergy S A B x =
      qubo (A • Matrix.of (fun i j ↦ (#(S i ∩ S j) : ℝ)) -
          Matrix.diagonal fun i ↦ 2 * A * #(S i) - B) x + A * Fintype.card α := by
  have hsel : (#{i | x i} : ℝ) = ∑ i, bit x i := by
    rw [natCast_card_filter]
    exact sum_congr rfl fun i _ ↦ by cases h : x i <;> simp [h]
  have hexp : ∑ a, (1 - (#{i | x i ∧ a ∈ S i} : ℝ)) ^ 2 =
      Fintype.card α - 2 * ∑ a, (#{i | x i ∧ a ∈ S i} : ℝ) +
        ∑ a, (#{i | x i ∧ a ∈ S i} : ℝ) ^ 2 := by
    simp [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum]
  have hlin : ∑ i, (2 * A * #(S i) - B) * bit x i =
      2 * A * ∑ i, (#(S i) : ℝ) * bit x i - B * ∑ i, bit x i := by
    simp [sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
  rw [exactCoverEnergy_def, qubo_sub, qubo_smul, qubo_diagonal, hlin, hexp, sum_cast_card_filter,
    sum_cast_card_filter_sq, hsel, qubo_def]
  simp only [Matrix.of_apply]
  ring

/-- At an exact cover the penalty term vanishes, and the energy is `B` times the number of
selected sets. -/
theorem IsExactCover.exactCoverEnergy_eq {S : ι → Finset α} {x : ι → Bool}
    (h : IsExactCover S x) (A B : ℝ) : exactCoverEnergy S A B x = B * #{i | x i} := by
  simp [exactCoverEnergy_def, isExactCover_iff_card_eq_one.1 h]

/-- For `A ≠ 0`, the penalty term of the exact cover energy vanishes exactly at the exact
covers. -/
theorem exactCoverEnergy_eq_iff_isExactCover {S : ι → Finset α} {x : ι → Bool} {A : ℝ}
    (hA : A ≠ 0) (B : ℝ) : exactCoverEnergy S A B x = B * #{i | x i} ↔ IsExactCover S x := by
  rw [exactCoverEnergy_def, add_eq_right, mul_eq_zero, or_iff_right hA,
    sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg _, isExactCover_iff_card_eq_one]
  simp only [mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero]
  exact forall_congr' fun a ↦ by rw [eq_comm, Nat.cast_eq_one]

/-- Away from the exact covers the penalty term of the exact cover energy is at least `A`. -/
theorem add_mul_card_le_exactCoverEnergy {S : ι → Finset α} {x : ι → Bool} {A : ℝ} (hA : 0 ≤ A)
    (B : ℝ) (h : ¬IsExactCover S x) : A + B * #{i | x i} ≤ exactCoverEnergy S A B x := by
  rw [isExactCover_iff_card_eq_one, not_forall] at h
  obtain ⟨a, ha⟩ := h
  rw [exactCoverEnergy_def, add_le_add_iff_right]
  refine le_mul_of_one_le_right hA ((?_ : (1 : ℝ) ≤ (1 - #{i | x i ∧ a ∈ S i}) ^ 2).trans
    (single_le_sum (fun b _ ↦ sq_nonneg (1 - (#{i | x i ∧ b ∈ S i} : ℝ))) (mem_univ a)))
  rcases Nat.lt_or_gt_of_ne ha with hlt | hgt
  · rw [Nat.lt_one_iff.1 hlt]
    simp
  · have : (2 : ℝ) ≤ #{i | x i ∧ a ∈ S i} := by exact_mod_cast hgt
    nlinarith

/-- For `A > 0` and `B = 0`, if an exact cover exists, the minimizers of the exact cover energy
are exactly the exact covers. -/
theorem isMinOn_exactCoverEnergy_zero_iff {S : ι → Finset α} {A : ℝ}
    (hex : ∃ y, IsExactCover S y) (hA : 0 < A) {x : ι → Bool} :
    IsMinOn (exactCoverEnergy S A 0) Set.univ x ↔ IsExactCover S x := by
  obtain ⟨y, hy⟩ := hex
  refine ⟨fun hx ↦ ?_, fun hx ↦ isMinOn_univ_iff.2 fun z ↦ ?_⟩
  · by_contra h
    have h₁ := add_mul_card_le_exactCoverEnergy hA.le 0 h
    have h₂ := isMinOn_univ_iff.1 hx y
    rw [zero_mul, add_zero] at h₁
    rw [hy.exactCoverEnergy_eq, zero_mul] at h₂
    linarith
  · rw [hx.exactCoverEnergy_eq, zero_mul]
    by_cases hz : IsExactCover S z
    · rw [hz.exactCoverEnergy_eq, zero_mul]
    · have := add_mul_card_le_exactCoverEnergy hA.le 0 hz
      rw [zero_mul, add_zero] at this
      exact hA.le.trans this

/-- For `A > card α * B > 0`, if an exact cover exists, the minimizers of the exact cover energy
are exactly the exact covers with the fewest sets. -/
theorem isMinOn_exactCoverEnergy_iff {S : ι → Finset α} {A B : ℝ}
    (hex : ∃ y, IsExactCover S y) (hB : 0 < B) (hA : Fintype.card α * B < A) {x : ι → Bool} :
    IsMinOn (exactCoverEnergy S A B) Set.univ x ↔
      IsExactCover S x ∧ ∀ y, IsExactCover S y → #{i | x i} ≤ #{i | y i} := by
  have hA₀ : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg _) hB.le).trans hA.le
  -- An exact cover with at most `card α` sets has energy below that of every configuration
  -- that is not an exact cover.
  have key {y z : ι → Bool} (hy : IsExactCover S y) (hcard : #{i | y i} ≤ Fintype.card α)
      (hz : ¬IsExactCover S z) : exactCoverEnergy S A B y < exactCoverEnergy S A B z := by
    rw [hy.exactCoverEnergy_eq]
    have : B * #{i | y i} ≤ Fintype.card α * B := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB.le
    have := add_mul_card_le_exactCoverEnergy hA₀ B hz
    have : 0 ≤ B * #{i | z i} := mul_nonneg hB.le (Nat.cast_nonneg _)
    linarith
  refine ⟨fun hx ↦ ?_, fun ⟨hx, hmin⟩ ↦ isMinOn_univ_iff.2 fun z ↦ ?_⟩
  · obtain ⟨y₀, hy₀⟩ := hex
    obtain ⟨y, hy, -, hyα⟩ := hy₀.exists_card_le
    have hxc : IsExactCover S x := by
      by_contra h
      exact (key hy hyα h).not_ge (isMinOn_univ_iff.1 hx y)
    refine ⟨hxc, fun y hy ↦ ?_⟩
    have := isMinOn_univ_iff.1 hx y
    rw [hxc.exactCoverEnergy_eq, hy.exactCoverEnergy_eq] at this
    exact_mod_cast le_of_mul_le_mul_left this hB
  · by_cases hz : IsExactCover S z
    · rw [hx.exactCoverEnergy_eq, hz.exactCoverEnergy_eq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmin z hz) hB.le
    · exact (key hx (hx.card_le_of_forall_card_le hmin) hz).le

end TauCeti
