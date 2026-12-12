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
coefficient matrix of `TauCeti.exactCoverEnergy_eq_qubo_add_const`. For `A ≠ 0` its first term
vanishes exactly at the exact covers, and for `A ≥ 0` it is at least `A` elsewhere. Consequently:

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

/-- Given an exact cover `x`, there is an exact cover with no more sets than `x` and with at most
`card α` sets (for instance, `x` with its empty sets dropped). -/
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
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_bit_eq_card_filter, filter_filter]
  simp [and_comm]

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
  rw [show (#(S i ∩ S j) : ℝ) = ∑ a, (if a ∈ S i then 1 else 0) * (if a ∈ S j then 1 else 0) by
    simp [← ite_and, ← mem_inter, inter_comm], sum_mul, sum_mul]
  exact sum_congr rfl fun a _ ↦ by ring

/-- The exact cover energy is the quadratic pseudo-Boolean function whose coefficient matrix has
the entries `A * #(S i ∩ S j)`, minus `2 * A * #(S i) - B` on the diagonal, plus the constant
`A * card α`. -/
theorem exactCoverEnergy_eq_qubo_add_const [DecidableEq ι] (S : ι → Finset α) (A B : ℝ)
    (x : ι → Bool) :
    exactCoverEnergy S A B x =
      qubo (A • Matrix.of (fun i j ↦ (#(S i ∩ S j) : ℝ)) -
          Matrix.diagonal fun i ↦ 2 * A * #(S i) - B) x + A * Fintype.card α := by
  have hexp : ∑ a, (1 - (#{i | x i ∧ a ∈ S i} : ℝ)) ^ 2 =
      Fintype.card α - 2 * ∑ a, (#{i | x i ∧ a ∈ S i} : ℝ) +
        ∑ a, (#{i | x i ∧ a ∈ S i} : ℝ) ^ 2 := by
    simp [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum]
  have hlin : ∑ i, (2 * A * #(S i) - B) * bit x i =
      2 * A * ∑ i, (#(S i) : ℝ) * bit x i - B * #{i | x i} := by
    simp [sub_mul, sum_sub_distrib, ← mul_sum, mul_assoc]
  rw [exactCoverEnergy_def, qubo_sub, qubo_smul, qubo_diagonal, hlin, hexp, sum_cast_card_filter,
    sum_cast_card_filter_sq, qubo_def]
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
  rw [isExactCover_iff_card_eq_one]
  simp [exactCoverEnergy_def, hA, sum_eq_zero_iff_of_nonneg, sq_nonneg, sub_eq_zero,
    eq_comm (a := (1 : ℝ))]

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

/-- For `0 ≤ B` and `card α * B < A`, an exact cover with at most `card α` sets has lower energy
than every configuration that is not an exact cover. -/
theorem IsExactCover.exactCoverEnergy_lt {S : ι → Finset α} {x y : ι → Bool} {A B : ℝ}
    (hx : IsExactCover S x) (hcard : #{i | x i} ≤ Fintype.card α) (hB : 0 ≤ B)
    (hA : Fintype.card α * B < A) (hy : ¬IsExactCover S y) :
    exactCoverEnergy S A B x < exactCoverEnergy S A B y := by
  have hA₀ : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg _) hB).trans hA.le
  rw [hx.exactCoverEnergy_eq]
  have : B * #{i | x i} ≤ Fintype.card α * B := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  have := add_mul_card_le_exactCoverEnergy hA₀ B hy
  have : 0 ≤ B * #{i | y i} := mul_nonneg hB (Nat.cast_nonneg _)
  linarith

/-- For `0 ≤ B` and `card α * B < A`, if an exact cover exists, every minimizer of the exact cover
energy is an exact cover. -/
theorem isExactCover_of_isMinOn_exactCoverEnergy {S : ι → Finset α} {A B : ℝ}
    (hex : ∃ y, IsExactCover S y) (hB : 0 ≤ B) (hA : Fintype.card α * B < A) {x : ι → Bool}
    (hx : IsMinOn (exactCoverEnergy S A B) Set.univ x) : IsExactCover S x := by
  obtain ⟨y₀, hy₀⟩ := hex
  obtain ⟨y, hy, -, hyα⟩ := hy₀.exists_card_le
  by_contra h
  exact (hy.exactCoverEnergy_lt hyα hB hA h).not_ge (isMinOn_univ_iff.1 hx y)

/-- For `A > 0` and `B = 0`, if an exact cover exists, the minimizers of the exact cover energy
are exactly the exact covers. -/
theorem isMinOn_exactCoverEnergy_zero_iff {S : ι → Finset α} {A : ℝ}
    (hex : ∃ y, IsExactCover S y) (hA : 0 < A) {x : ι → Bool} :
    IsMinOn (exactCoverEnergy S A 0) Set.univ x ↔ IsExactCover S x := by
  refine ⟨isExactCover_of_isMinOn_exactCoverEnergy hex le_rfl (by simpa using hA),
    fun hx ↦ isMinOn_univ_iff.2 fun z ↦ ?_⟩
  rw [hx.exactCoverEnergy_eq, zero_mul, exactCoverEnergy_def, zero_mul, add_zero]
  exact mul_nonneg hA.le (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `A > card α * B > 0`, if an exact cover exists, the minimizers of the exact cover energy
are exactly the exact covers with the fewest sets. -/
theorem isMinOn_exactCoverEnergy_iff {S : ι → Finset α} {A B : ℝ}
    (hex : ∃ y, IsExactCover S y) (hB : 0 < B) (hA : Fintype.card α * B < A) {x : ι → Bool} :
    IsMinOn (exactCoverEnergy S A B) Set.univ x ↔
      IsExactCover S x ∧ ∀ y, IsExactCover S y → #{i | x i} ≤ #{i | y i} := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, hmin⟩ ↦ isMinOn_univ_iff.2 fun z ↦ ?_⟩
  · have hxc := isExactCover_of_isMinOn_exactCoverEnergy hex hB.le hA hx
    refine ⟨hxc, fun y hy ↦ ?_⟩
    have := isMinOn_univ_iff.1 hx y
    rw [hxc.exactCoverEnergy_eq, hy.exactCoverEnergy_eq] at this
    exact_mod_cast le_of_mul_le_mul_left this hB
  · by_cases hz : IsExactCover S z
    · rw [hx.exactCoverEnergy_eq, hz.exactCoverEnergy_eq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmin z hz) hB.le
    · exact (hx.exactCoverEnergy_lt (hx.card_le_of_forall_card_le hmin) hB.le hA hz).le

end TauCeti
