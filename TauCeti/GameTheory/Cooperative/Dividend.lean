/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Enumerative.Inversion

/-!
# Unanimity games and Harsanyi dividends

A set function `v : Finset ι → ℝ` on the coalitions of players `ι` is a unique linear combination
of unanimity games, and its coefficients are the Harsanyi dividends of `v`, the Möbius transform
of `v` on the lattice of finite subsets of `ι`.

## Main definitions

* `TauCeti.unanimity S`: the set function with value `1` at the coalitions that contain `S` and
  `0` at the others.
* `TauCeti.dividend v S`: the Harsanyi dividend `∑_{R ⊆ S} (-1) ^ (|S| - |R|) v R`.

## Main statements

* `TauCeti.sum_powerset_dividend`: `∑_{S ⊆ T} dividend v S = v T`, on every type `ι`.
* `TauCeti.eq_dividend_iff_sum_powerset_eq`: the dividends are the only coefficients with this
  property.
* `TauCeti.eq_sum_smul_unanimity_iff`: on a finite type, `v = ∑_S d S • unanimity S` if and only
  if `d = dividend v`.
* `TauCeti.dividend_unanimity`, `TauCeti.dividend_finsetSum`: the dividends of a unanimity game
  and of an additive set function.
* `TauCeti.isSubmodular_neg_unanimity`: a unanimity game is convex.

## References

* L. S. Shapley, *A value for n-person games*, RAND paper P-295, 1952; published in
  *Contributions to the theory of games II*, Ann. of Math. Stud. **28**, Princeton University
  Press, 1953, 307–317. Lemma 3 with (7) and (8), for the expansion of a game.
-/

public noncomputable section

open Finset

namespace TauCeti

variable {ι : Type*}

section Unanimity

variable [DecidableEq ι]

/-- The unanimity game of a coalition `S`: its worth is `1` at the coalitions that contain `S`
and `0` at the others. -/
def unanimity (S : Finset ι) : Finset ι → ℝ := fun T ↦ if S ⊆ T then 1 else 0

/-- The value of a unanimity game. -/
theorem unanimity_apply (S T : Finset ι) : unanimity S T = if S ⊆ T then 1 else 0 := (rfl)

/-- A unanimity game is `1` at the coalitions that contain `S`. -/
@[simp]
theorem unanimity_of_subset {S T : Finset ι} (h : S ⊆ T) : unanimity S T = 1 := by
  rw [unanimity_apply, ite_eq_left h]

/-- A unanimity game is `0` at the coalitions that do not contain `S`. -/
@[simp]
theorem unanimity_of_not_subset {S T : Finset ι} (h : ¬S ⊆ T) : unanimity S T = 0 := by
  rw [unanimity_apply, ite_eq_right h]

/-- A unanimity game takes only the values `0` and `1`. -/
theorem unanimity_eq_zero_or_eq_one (S T : Finset ι) :
    unanimity S T = 0 ∨ unanimity S T = 1 := by
  by_cases h : S ⊆ T
  · exact Or.inr (unanimity_of_subset h)
  · exact Or.inl (unanimity_of_not_subset h)

/-- A unanimity game is monotone. -/
theorem monotone_unanimity (S : Finset ι) : Monotone (unanimity S) := by
  intro T U hTU
  by_cases h : S ⊆ T
  · rw [unanimity_of_subset h, unanimity_of_subset (h.trans hTU)]
  · rw [unanimity_of_not_subset h, unanimity_apply]
    split_ifs <;> norm_num

/-- The unanimity game of the empty coalition is the constant set function `1`. -/
@[simp]
theorem unanimity_empty : unanimity (∅ : Finset ι) = 1 := by
  ext T
  rw [unanimity_of_subset (empty_subset T), Pi.one_apply]

/-- A unanimity game vanishes at the empty coalition exactly when `S` is nonempty. -/
theorem unanimity_apply_empty_eq_zero_iff {S : Finset ι} :
    unanimity S ∅ = 0 ↔ S.Nonempty := by
  simp [unanimity_apply]

/-- A unanimity game is convex: its negation is submodular. -/
theorem isSubmodular_neg_unanimity (S : Finset ι) : IsSubmodular (-unanimity S) := by
  rw [isSubmodular_def]
  intro A B
  simp only [Pi.neg_apply, unanimity_apply, subset_inter_iff]
  by_cases hA : S ⊆ A
  · simp [hA, hA.trans subset_union_left]
  · by_cases hB : S ⊆ B
    · simp [hA, hB, hB.trans subset_union_right]
    · simp only [hA, hB, and_self, ite_false, neg_zero, add_zero]
      split_ifs <;> norm_num

end Unanimity

section Dividend

/-- The Harsanyi dividend of a coalition `S` in a set function `v`: the alternating sum
`∑_{R ⊆ S} (-1) ^ (|S| - |R|) v R`, the Möbius transform of `v` on the lattice of finite
subsets. -/
def dividend (v : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ R ∈ S.powerset, (-1) ^ (#S - #R) * v R

/-- The defining alternating sum of a dividend. -/
theorem dividend_def (v : Finset ι → ℝ) (S : Finset ι) :
    dividend v S = ∑ R ∈ S.powerset, (-1) ^ (#S - #R) * v R := (rfl)

/-- A dividend with the sign written as an integer power acting on `v R`, as in subset
inversion. -/
theorem dividend_eq_sum_zsmul [DecidableEq ι] (v : Finset ι → ℝ) (S : Finset ι) :
    dividend v S = ∑ R ∈ S.powerset, ((-1 : ℤ) ^ #(S \ R)) • v R := by
  refine sum_congr rfl fun R hR ↦ ?_
  rw [card_sdiff_of_subset (mem_powerset.1 hR), zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- The dividend of the empty coalition is the worth of the empty coalition. -/
@[simp]
theorem dividend_empty (v : Finset ι → ℝ) : dividend v ∅ = v ∅ := by
  simp [dividend_def]

/-- The dividends of the zero set function vanish. -/
@[simp]
theorem dividend_zero : dividend (0 : Finset ι → ℝ) = 0 := by
  ext S
  simp [dividend_def]

/-- The dividend is additive in the set function. -/
@[simp]
theorem dividend_add (v w : Finset ι → ℝ) : dividend (v + w) = dividend v + dividend w := by
  ext S
  simp only [dividend_def, Pi.add_apply, mul_add, sum_add_distrib]

/-- The dividend commutes with scalar multiplication of the set function. -/
@[simp]
theorem dividend_smul (c : ℝ) (v : Finset ι → ℝ) : dividend (c • v) = c • dividend v := by
  ext S
  simp only [dividend_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

/-- The dividends are the only coefficients whose sums over the subcoalitions of each coalition
recover the set function. -/
theorem eq_dividend_iff_sum_powerset_eq {v d : Finset ι → ℝ} :
    d = dividend v ↔ ∀ T, ∑ S ∈ T.powerset, d S = v T := by
  classical
  rw [funext_iff]
  simp_rw [dividend_eq_sum_zsmul, ← sum_subset_eq_iff d v]
  exact forall_congr' fun _ ↦ eq_comm

/-- **Inversion of the dividends.** A set function is the sum of the dividends of the
subcoalitions of each coalition. -/
theorem sum_powerset_dividend (v : Finset ι → ℝ) (T : Finset ι) :
    ∑ S ∈ T.powerset, dividend v S = v T :=
  eq_dividend_iff_sum_powerset_eq.mp rfl T

/-- The dividends of a unanimity game: `1` at `S` and `0` at every other coalition. -/
@[simp]
theorem dividend_unanimity [DecidableEq ι] (S T : Finset ι) :
    dividend (unanimity S) T = if T = S then 1 else 0 := by
  have h : (fun T ↦ if T = S then (1 : ℝ) else 0) = dividend (unanimity S) :=
    eq_dividend_iff_sum_powerset_eq.mpr fun U ↦ by simp [sum_ite_eq', unanimity_apply]
  exact (congrFun h T).symm

/-- The dividends of an additive set function `S ↦ ∑ i ∈ S, a i`: the sum over `T` when `T` has
one player, and `0` otherwise. -/
theorem dividend_finsetSum (a : ι → ℝ) (T : Finset ι) :
    dividend (fun S ↦ ∑ i ∈ S, a i) T = if #T = 1 then ∑ i ∈ T, a i else 0 := by
  have h : (fun T : Finset ι ↦ if #T = 1 then ∑ i ∈ T, a i else 0) =
      dividend (fun S ↦ ∑ i ∈ S, a i) :=
    eq_dividend_iff_sum_powerset_eq.mpr fun U ↦ by
      rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
      simp only [Function.Embedding.coeFn_mk, sum_singleton]
  exact (congrFun h T).symm

/-- The dividend of an additive set function `S ↦ ∑ i ∈ S, a i` at `{i}` is `a i`. -/
@[simp]
theorem dividend_finsetSum_singleton (a : ι → ℝ) (i : ι) :
    dividend (fun S ↦ ∑ j ∈ S, a j) {i} = a i := by
  rw [dividend_finsetSum, ite_eq_left (card_singleton i), sum_singleton]

/-- Evaluation of a linear combination of unanimity games: the sum of the coefficients of the
subcoalitions. -/
theorem sum_smul_unanimity_apply [Fintype ι] [DecidableEq ι] (d : Finset ι → ℝ)
    (T : Finset ι) : (∑ S, d S • unanimity S) T = ∑ S ∈ T.powerset, d S := by
  simp only [Finset.sum_apply, Pi.smul_apply, unanimity_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [← sum_filter]
  exact sum_congr (by ext S; simp) fun _ _ ↦ rfl

/-- **The unanimity basis.** On a finite type of players, a set function is a linear combination
of the unanimity games with coefficients `d` if and only if `d` is its family of dividends. -/
theorem eq_sum_smul_unanimity_iff [Fintype ι] [DecidableEq ι] (v d : Finset ι → ℝ) :
    v = ∑ S, d S • unanimity S ↔ d = dividend v := by
  rw [eq_dividend_iff_sum_powerset_eq, funext_iff]
  exact forall_congr' fun T ↦ by rw [sum_smul_unanimity_apply, eq_comm]

end Dividend

end TauCeti
