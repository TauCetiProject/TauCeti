/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.Perm
public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Law
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.Examples.RepresentationTheory.Symmetric.Specht.ConjugateTable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Eigenvalue
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.LowerBound
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Random transpositions of two, three and four cards

The exact distance `d(t)` to the uniform law of the random transposition walk on small symmetric
groups, from the character expansion of its law
(`TauCeti.Probability.tvToStationary_randomTransposition_eq`).

* **Two cards.** The walk is uniform after one step.
* **Three cards.** The eigenvalues `1/3` and `-1/3` of the shapes `(2, 1)` and `(1, 1, 1)` give
  `d(t) = (5/6) / 3 ^ t` for `t` even and `1 / 3 ^ t` for `t` odd.
* **Four cards.** The eigenvalues `1/2`, `1/4`, `0`, `-1/2` of the shapes `(3, 1)`, `(2, 2)`,
  `(2, 1, 1)`, `(1, 1, 1, 1)` give, for `t ≥ 1`, `d(t) = (5 / 2 ^ t - 2 / 4 ^ t) / 4` for `t` even
  and `(8 / 2 ^ t + 1 / 4 ^ t) / 6` for `t` odd.

The mixing times at level `1/4` are `2` and `3` for three and four cards. For ten cards the general
lower bound `TauCeti.Probability.ceil_le_mixingTime_randomTransposition` gives `2 ≤ t_mix(1/4)`, and
an example with twelve cards shows that its hypothesis `ε < 1` is needed.
-/

public section

open Finset MeasureTheory Equiv ProbabilityTheory TauCeti.Probability
open TauCeti.Nat.Partition (ones singletonSecondRow)

namespace TauCeti.Examples.RandomTransposition

/-! ### Sums over a symmetric group -/

/-- A sum over `S_n` of a function of the number of fixed points and the sign, grouped by cycle
type: the class of the partition `ν` has `n! / z_ν` elements, `ν.parts.count 1` fixed points and
sign `(-1) ^ (n + ν.parts.card)`. -/
private theorem sum_perm_eq_sum_partition (n : ℕ) (F : ℕ → ℤˣ → ℝ) :
    ∑ σ : Perm (Fin n), F (Fintype.card {x // σ x = x}) (Perm.sign σ) =
      ∑ ν : n.Partition, ((n.factorial / zPart ν : ℕ) : ℝ) *
        F (ν.parts.count 1) ((-1) ^ (n + ν.parts.card)) := by
  have h := sum_partitionEquivConjClasses_symm_mk (n := n) fun ν ↦
    F (ν.parts.count 1) ((-1) ^ (n + ν.parts.card))
  simp only [parts_partitionEquivConjClasses_symm_mk, nsmul_eq_mul] at h
  rw [← h]
  refine sum_congr rfl fun σ _ ↦ ?_
  have hfix : Fintype.card {x // σ x = x} = σ.partition.parts.count 1 := by
    rw [Perm.count_one_parts_partition, ← Perm.sum_cycleType, ← Perm.card_fixedPoints]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Function.mem_fixedPoints_iff.symm)
  rw [hfix, Perm.sign_of_parts_partition]
  simp only [Fintype.card_fin]

/-! ### Two cards -/

/-- On `S₂` the walk is uniform after one step. -/
theorem tvToStationary_randomTransposition_two {t : ℕ} (ht : t ≠ 0) :
    (randomTransposition 2).multiplicativeWalk.tvToStationary (Measure.uniformOfFinset univ) t =
      0 := by
  have hne : Nat.Partition.indiscrete 2 ≠ ones 2 := by
    rw [ne_eq, Nat.Partition.ext_iff, Nat.Partition.indiscrete_parts two_ne_zero,
      TauCeti.Nat.Partition.ones_parts]
    decide
  rw [tvToStationary_randomTransposition_eq, filter_ne', Nat.Partition.univ_two,
    erase_insert (by simpa using hne)]
  simp [ht]

/-! ### Three cards -/

/-- The partitions of `3` other than `(3)`, listed. -/
private theorem sum_ne_indiscrete_three_eq {M : Type*} [AddCommMonoid M]
    (F : Nat.Partition 3 → M) :
    ∑ μ : Nat.Partition 3 with μ ≠ Nat.Partition.indiscrete 3, F μ =
      F (singletonSecondRow 1) + F (ones 3) := by
  rw [filter_ne', Nat.Partition.univ_three, erase_insert, sum_pair]
  all_goals
    simp only [mem_insert, mem_singleton, ne_eq, Nat.Partition.ext_iff,
      Nat.Partition.indiscrete_parts three_ne_zero, TauCeti.Nat.Partition.singletonSecondRow_parts,
      TauCeti.Nat.Partition.ones_parts]
    decide

/-- The deviation of the law on `S₃` from the uniform law, in terms of the number of fixed points
and the sign. -/
private theorem sum_ne_indiscrete_three (t : ℕ) (σ : Perm (Fin 3)) :
    ∑ μ : Nat.Partition 3 with μ ≠ Nat.Partition.indiscrete 3,
        (spechtChar μ 1 : ℝ) * randomTranspositionEigenvalue μ ^ t * spechtChar μ σ =
      2 * (1 / 3) ^ t * (Fintype.card {x // σ x = x} - 1) +
        (-1 / 3) ^ t * ((Perm.sign σ : ℤ) : ℝ) := by
  rw [sum_ne_indiscrete_three_eq]
  simp only [spechtChar_singletonSecondRow, spechtChar_ones, randomTranspositionEigenvalue_ones,
    randomTranspositionEigenvalue_singletonSecondRow, Nat.card_eq_fintype_card]
  norm_num

/-- A sum over `S₃` of a function of the number of fixed points and the sign: the classes have
one, three and two elements. -/
private theorem sum_perm_three (F : ℕ → ℤˣ → ℝ) :
    ∑ σ : Perm (Fin 3), F (Fintype.card {x // σ x = x}) (Perm.sign σ) =
      F 3 1 + 3 * F 1 (-1) + 2 * F 0 1 := by
  rw [sum_perm_eq_sum_partition,
    ← sum_filter_add_sum_filter_not univ (· ≠ Nat.Partition.indiscrete 3),
    sum_ne_indiscrete_three_eq]
  simp only [not_not, sum_filter, sum_ite_eq', mem_univ, ite_true, zPart_def,
    partMultiplicity_eq_count, Nat.Partition.indiscrete_parts three_ne_zero,
    TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts]
  norm_num [pow_succ]
  ring

/-- The distance on `S₃` as a sum over the identity, the three transpositions and the two
three-cycles. -/
private theorem tvToStationary_three_eq_abs (t : ℕ) :
    (randomTransposition 3).multiplicativeWalk.tvToStationary (Measure.uniformOfFinset univ) t =
      (|4 * (1 / 3 : ℝ) ^ t + (-1 / 3) ^ t| + 3 * |-(-1 / 3 : ℝ) ^ t| +
        2 * |-2 * (1 / 3 : ℝ) ^ t + (-1 / 3) ^ t|) / 12 := by
  rw [tvToStationary_randomTransposition_eq]
  simp_rw [sum_ne_indiscrete_three]
  rw [sum_perm_three fun a s ↦
    |2 * (1 / 3 : ℝ) ^ t * (a - 1) + (-1 / 3) ^ t * ((s : ℤ) : ℝ)|]
  congr 1
  · push_cast
    ring_nf
  · norm_num [Nat.factorial]

/-- **The exact distance to stationarity on `S₃`.** At time `t` it is `(5/6) / 3 ^ t` for `t` even
and `1 / 3 ^ t` for `t` odd. -/
theorem tvToStationary_randomTransposition_three (t : ℕ) :
    (randomTransposition 3).multiplicativeWalk.tvToStationary (Measure.uniformOfFinset univ) t =
      if Even t then 5 / 6 * (1 / 3) ^ t else (1 / 3) ^ t := by
  have hx : (0 : ℝ) < (1 / 3) ^ t := by positivity
  -- The signs are the same for both parities, since `|(-1 / 3) ^ t| = (1 / 3) ^ t`.
  have hy : |(-1 / 3 : ℝ) ^ t| = (1 / 3) ^ t := by rw [abs_pow]; norm_num [abs_div]
  have hle := abs_le.1 hy.le
  have hid : |4 * (1 / 3 : ℝ) ^ t + (-1 / 3) ^ t| = 4 * (1 / 3) ^ t + (-1 / 3) ^ t :=
    abs_of_pos (by linarith)
  have hswap : |-(-1 / 3 : ℝ) ^ t| = (1 / 3) ^ t := by rw [abs_neg, hy]
  have hthree : |-2 * (1 / 3 : ℝ) ^ t + (-1 / 3) ^ t| = -(-2 * (1 / 3) ^ t + (-1 / 3) ^ t) :=
    abs_of_neg (by linarith)
  rw [tvToStationary_three_eq_abs, hid, hswap, hthree]
  split_ifs with ht
  · rw [neg_div, ht.neg_pow]
    ring
  · rw [neg_div, (Nat.not_even_iff_odd.1 ht).neg_pow]
    ring

/-- On `S₃` the distances at the times `0, …, 4` are `5/6, 1/3, 5/54, 1/27, 5/486`. -/
example : (fun t : Fin 5 ↦ (randomTransposition 3).multiplicativeWalk.tvToStationary
    (Measure.uniformOfFinset univ) t) = ![5 / 6, 1 / 3, 5 / 54, 1 / 27, 5 / 486] := by
  ext t
  rw [tvToStationary_randomTransposition_three]
  fin_cases t <;> norm_num [Nat.even_iff]

/-- On `S₃` the mixing time at level `1/4` is `2`. -/
example : (randomTransposition 3).multiplicativeWalk.mixingTime
    (Measure.uniformOfFinset univ) (1 / 4) = 2 := by
  refine le_antisymm (Kernel.mixingTime_le_of_tvToStationary_le (t := 2) ?_)
    (Order.add_one_le_of_lt (not_le.1 fun h ↦ ?_) : (1 : ℕ∞) + 1 ≤ _)
  · rw [tvToStationary_randomTransposition_three]
    norm_num
  · have h1 := (Kernel.mixingTime_le_iff (t := 1)).1 (mod_cast h)
    rw [tvToStationary_randomTransposition_three] at h1
    norm_num at h1

/-! ### Four cards -/

/-- The partitions of `4` other than `(4)`, listed. -/
private theorem sum_ne_indiscrete_four_eq {M : Type*} [AddCommMonoid M]
    (F : Nat.Partition 4 → M) :
    ∑ μ : Nat.Partition 4 with μ ≠ Nat.Partition.indiscrete 4, F μ =
      F (singletonSecondRow 2) + (F (.ofSums 4 {2, 2} (by simp)) +
        (F (singletonSecondRow 2).conjugate + F (ones 4))) := by
  have h211 : Nat.Partition.ofSums 4 {2, 1, 1} (by simp) = (singletonSecondRow 2).conjugate :=
    Nat.Partition.ext conjugate_singletonSecondRow_two_parts.symm
  rw [filter_ne', Nat.Partition.univ_four, erase_insert, sum_insert, sum_insert, sum_pair, h211]
  all_goals
    simp only [mem_insert, mem_singleton, ne_eq, Nat.Partition.ext_iff,
      Nat.Partition.indiscrete_parts four_ne_zero, TauCeti.Nat.Partition.singletonSecondRow_parts,
      TauCeti.Nat.Partition.ones_parts]
    decide

/-- The character of shape `(2, 2)`, from the orthogonality of the columns of `1` and `σ`. -/
private theorem spechtChar_two_two_mul (σ : Perm (Fin 4)) :
    spechtChar (.ofSums 4 {2, 2} (by simp)) 1 * spechtChar (.ofSums 4 {2, 2} (by simp)) σ =
      (if σ = 1 then 24 else 0) - 1 - Perm.sign σ -
        3 * (Fintype.card {x // σ x = x} - 1) * (1 + Perm.sign σ) := by
  have h := sum_spechtChar_mul_spechtChar 1 σ
  rw [← sum_filter_add_sum_filter_not univ (· ≠ Nat.Partition.indiscrete 4),
    sum_ne_indiscrete_four_eq] at h
  simp only [not_not, sum_filter, sum_ite_eq', mem_univ, ite_true, spechtChar_indiscrete,
    spechtChar_ones, spechtChar_conjugate, spechtChar_singletonSecondRow,
    Nat.card_eq_fintype_card, isConj_one_right, zPart_partition_one, Fintype.card_fin] at h
  generalize spechtChar (.ofSums 4 {2, 2} (by simp)) 1 = d at h ⊢
  generalize spechtChar (.ofSums 4 {2, 2} (by simp)) σ = x at h ⊢
  norm_num [Nat.factorial] at h
  linear_combination h

/-- The character of shape `(2, 2)` vanishes at a transposition, so its eigenvalue is `1/4`. -/
private theorem eigenvalue_two_two :
    randomTranspositionEigenvalue (.ofSums 4 {2, 2} (by simp)) = 1 / 4 := by
  have h := spechtChar_two_two_mul (swap 0 1)
  have hc : Fintype.card {x : Fin 4 // swap 0 1 x = x} = 2 := by decide
  rw [hc, Perm.sign_swap (by decide), ite_eq_right (by decide)] at h
  have h0 : spechtChar (.ofSums 4 {2, 2} (by simp)) (swap (0 : Fin 4) 1) = 0 := by
    refine (mul_eq_zero.1 (h.trans ?_)).resolve_left (spechtChar_one_pos _).ne'
    norm_num
  rw [randomTranspositionEigenvalue_eq_spechtChar_swap _ (show (0 : Fin 4) ≠ 1 by decide), h0]
  norm_num

/-- The deviation of the law on `S₄` from the uniform law, in terms of the number of fixed points
and the sign. The shape `(2, 1, 1)` has eigenvalue `0` and does not contribute. -/
private theorem sum_ne_indiscrete_four {t : ℕ} (ht : t ≠ 0) (σ : Perm (Fin 4)) :
    ∑ μ : Nat.Partition 4 with μ ≠ Nat.Partition.indiscrete 4,
        (spechtChar μ 1 : ℝ) * randomTranspositionEigenvalue μ ^ t * spechtChar μ σ =
      3 * (1 / 2) ^ t * (Fintype.card {x // σ x = x} - 1) +
        (1 / 4) ^ t * ((if Fintype.card {x // σ x = x} = 4 then 24 else 0) - 1 -
          ((Perm.sign σ : ℤ) : ℝ) -
          3 * (Fintype.card {x // σ x = x} - 1) * (1 + ((Perm.sign σ : ℤ) : ℝ))) +
        (-1 / 2) ^ t * ((Perm.sign σ : ℤ) : ℝ) := by
  have h1 : Fintype.card {x // σ x = x} = 4 ↔ σ = 1 := by decide +kernel +revert
  have h := congrArg (Int.cast : ℤ → ℝ) (spechtChar_two_two_mul σ)
  push_cast at h
  rw [sum_ne_indiscrete_four_eq, eigenvalue_two_two]
  simp only [spechtChar_singletonSecondRow, spechtChar_ones, spechtChar_conjugate,
    randomTranspositionEigenvalue_ones, randomTranspositionEigenvalue_singletonSecondRow,
    Nat.Partition.randomTranspositionEigenvalue_conjugate, Nat.card_eq_fintype_card, h1]
  generalize spechtChar (.ofSums 4 {2, 2} (by simp)) 1 = d at h ⊢
  generalize spechtChar (.ofSums 4 {2, 2} (by simp)) σ = x at h ⊢
  norm_num [ht]
  linear_combination (1 / 4 : ℝ) ^ t * h

/-- A sum over `S₄` of a function of the number of fixed points and the sign: the classes have
one, six, three, eight and six elements. -/
private theorem sum_perm_four (F : ℕ → ℤˣ → ℝ) :
    ∑ σ : Perm (Fin 4), F (Fintype.card {x // σ x = x}) (Perm.sign σ) =
      F 4 1 + 6 * F 2 (-1) + 3 * F 0 1 + 8 * F 1 1 + 6 * F 0 (-1) := by
  rw [sum_perm_eq_sum_partition,
    ← sum_filter_add_sum_filter_not univ (· ≠ Nat.Partition.indiscrete 4),
    sum_ne_indiscrete_four_eq]
  simp only [not_not, sum_filter, sum_ite_eq', mem_univ, ite_true, zPart_def,
    partMultiplicity_eq_count, Nat.Partition.indiscrete_parts four_ne_zero,
    conjugate_singletonSecondRow_two_parts, TauCeti.Nat.Partition.singletonSecondRow_parts,
    TauCeti.Nat.Partition.ones_parts, Nat.Partition.ofSums_parts]
  norm_num [pow_succ, Multiset.filter_singleton]
  ring

/-- The distance on `S₄` at a positive time as a sum over the identity, the six transpositions, the
three double transpositions, the eight three-cycles and the six four-cycles. -/
private theorem tvToStationary_four_eq_abs {t : ℕ} (ht : t ≠ 0) :
    (randomTransposition 4).multiplicativeWalk.tvToStationary (Measure.uniformOfFinset univ) t =
      (|9 * (1 / 2 : ℝ) ^ t + 4 * (1 / 4) ^ t + (-1 / 2) ^ t| +
        6 * |3 * (1 / 2 : ℝ) ^ t - (-1 / 2) ^ t| +
        3 * |-3 * (1 / 2 : ℝ) ^ t + 4 * (1 / 4) ^ t + (-1 / 2) ^ t| +
        8 * |-2 * (1 / 4 : ℝ) ^ t + (-1 / 2) ^ t| +
        6 * |-3 * (1 / 2 : ℝ) ^ t - (-1 / 2) ^ t|) / 48 := by
  rw [tvToStationary_randomTransposition_eq]
  simp_rw [sum_ne_indiscrete_four ht]
  rw [sum_perm_four fun a s ↦ |3 * (1 / 2 : ℝ) ^ t * (a - 1) + (1 / 4) ^ t *
      ((if a = 4 then 24 else 0) - 1 - ((s : ℤ) : ℝ) - 3 * (a - 1) * (1 + ((s : ℤ) : ℝ))) +
        (-1 / 2) ^ t * ((s : ℤ) : ℝ)|]
  congr 1
  · norm_num only [Nat.cast_ofNat, Units.val_one, Units.val_neg, ite_true, ite_false]
    ring_nf
  · norm_num [Nat.factorial]

/-- **The exact distance to stationarity on `S₄`.** At a positive time `t` it is
`(5 / 2 ^ t - 2 / 4 ^ t) / 4` for `t` even and `(8 / 2 ^ t + 1 / 4 ^ t) / 6` for `t` odd. -/
theorem tvToStationary_randomTransposition_four {t : ℕ} (ht : t ≠ 0) :
    (randomTransposition 4).multiplicativeWalk.tvToStationary (Measure.uniformOfFinset univ) t =
      if Even t then (5 * (1 / 2) ^ t - 2 * (1 / 4) ^ t) / 4
      else (8 * (1 / 2) ^ t + (1 / 4) ^ t) / 6 := by
  -- Write `x = 1 / 2 ^ t`, so that `1 / 4 ^ t = x ^ 2`.
  have hx : (0 : ℝ) < (1 / 2) ^ t := by positivity
  have hx1 : (1 / 2 : ℝ) ^ t ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) ht
  have h4 : (1 / 4 : ℝ) ^ t = ((1 / 2) ^ t) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [tvToStationary_four_eq_abs ht, h4]
  rcases Nat.even_or_odd t with hte | hte
  · have hx2 : (1 / 2 : ℝ) ^ t ≤ 1 / 4 := by
      obtain ⟨k, rfl⟩ := hte
      refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 2 ≤ k + k by omega)).trans ?_
      norm_num
    rw [ite_eq_left hte, neg_div, hte.neg_pow]
    generalize (1 / 2 : ℝ) ^ t = x at *
    have hid : |9 * x + 4 * x ^ 2 + x| = 9 * x + 4 * x ^ 2 + x := abs_of_nonneg (by nlinarith)
    have hswap : |3 * x - x| = 3 * x - x := abs_of_nonneg (by linarith)
    have hdouble : |-3 * x + 4 * x ^ 2 + x| = -(-3 * x + 4 * x ^ 2 + x) :=
      abs_of_nonpos (by nlinarith)
    have hthree : |-2 * x ^ 2 + x| = -2 * x ^ 2 + x := abs_of_nonneg (by nlinarith)
    have hfour : |-3 * x - x| = -(-3 * x - x) := abs_of_nonpos (by linarith)
    rw [hid, hswap, hdouble, hthree, hfour]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 hte), neg_div, hte.neg_pow]
    generalize (1 / 2 : ℝ) ^ t = x at *
    have hid : |9 * x + 4 * x ^ 2 + -x| = 9 * x + 4 * x ^ 2 + -x := abs_of_nonneg (by nlinarith)
    have hswap : |3 * x - -x| = 3 * x - -x := abs_of_nonneg (by linarith)
    have hdouble : |-3 * x + 4 * x ^ 2 + -x| = -(-3 * x + 4 * x ^ 2 + -x) :=
      abs_of_nonpos (by nlinarith)
    have hthree : |-2 * x ^ 2 + -x| = -(-2 * x ^ 2 + -x) := abs_of_nonpos (by nlinarith)
    have hfour : |-3 * x - -x| = -(-3 * x - -x) := abs_of_nonpos (by linarith)
    rw [hid, hswap, hdouble, hthree, hfour]
    ring

/-- On `S₄` the distances at the times `1, 2, 3, 4` are `17/24, 9/32, 65/384, 39/512`. -/
example : (fun t : Fin 4 ↦ (randomTransposition 4).multiplicativeWalk.tvToStationary
    (Measure.uniformOfFinset univ) (t + 1)) = ![17 / 24, 9 / 32, 65 / 384, 39 / 512] := by
  ext t
  rw [tvToStationary_randomTransposition_four (Nat.succ_ne_zero _)]
  fin_cases t <;> norm_num [Nat.even_iff]

/-- On `S₄` the mixing time at level `1/4` is `3`. -/
example : (randomTransposition 4).multiplicativeWalk.mixingTime
    (Measure.uniformOfFinset univ) (1 / 4) = 3 := by
  refine le_antisymm (Kernel.mixingTime_le_of_tvToStationary_le (t := 3) ?_)
    (Order.add_one_le_of_lt (not_le.1 fun h ↦ ?_) : (2 : ℕ∞) + 1 ≤ _)
  · rw [tvToStationary_randomTransposition_four (by norm_num)]
    norm_num [Nat.even_iff]
  · have h2 := (Kernel.mixingTime_le_iff (t := 2)).1 (mod_cast h)
    rw [tvToStationary_randomTransposition_four (by norm_num)] at h2
    norm_num at h2

/-! ### The lower bound -/

/-- For `n = 10` and `ε = 1/4` the lower bound gives `2 ≤ t_mix(1/4)`. -/
example :
    2 ≤ (randomTransposition 10).multiplicativeWalk.mixingTime
      (Measure.uniformOfFinset univ) (1 / 4) := by
  refine le_trans ?_ (ceil_le_mixingTime_randomTransposition 10 (by norm_num))
  have hlog : 2 / 9 < Real.log (5 / 4) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
    linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
  have h : 1 < ⌈(((10 : ℕ) : ℝ) - 1) / 2 * Real.log ((1 - 1 / 4) * (10 : ℕ) / 6)⌉₊ := by
    rw [Nat.lt_ceil]
    norm_num
    linarith
  exact_mod_cast h

/-- **The hypothesis `ε < 1` of the lower bound is needed.** For `ε = 3` and `n = 12` the logarithm
of `-4` is `log 4`, so the bound is positive, while the mixing time is `0`. -/
example :
    ¬ (⌈(((12 : ℕ) : ℝ) - 1) / 2 * Real.log ((1 - 3) * (12 : ℕ) / 6)⌉₊ : ℕ∞) ≤
      (randomTransposition 12).multiplicativeWalk.mixingTime (Measure.uniformOfFinset univ) 3 := by
  rw [Kernel.mixingTime_eq_zero_of_one_le (by norm_num)]
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  norm_num [Real.log_neg_eq_log, hlog]

end TauCeti.Examples.RandomTransposition
