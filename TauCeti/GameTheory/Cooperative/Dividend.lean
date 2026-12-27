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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Inversion

/-!
# Unanimity games and Harsanyi dividends

The Harsanyi dividends of a set function `v : Finset ι → ℝ` on the coalitions of players `ι`
are the Möbius transform of `v` on the lattice of finite subsets of `ι`. On a finite type of
players, `v` is a unique linear combination of unanimity games, and its coefficients are the
dividends of `v`.

## Main definitions

* `TauCeti.unanimity S`: the set function with value `1` at the coalitions that contain `S` and
  `0` at the others.
* `TauCeti.dividend v S`: the Harsanyi dividend `∑_{R ⊆ S} (-1) ^ (|S| - |R|) v R`.

## Main statements

* `TauCeti.sum_powerset_dividend`: `∑_{S ⊆ T} dividend v S = v T`, on every type `ι`.
* `TauCeti.eq_dividend_iff_sum_powerset_eq`: the dividends are the only coefficients with this
  property.
* `TauCeti.sum_powerset_mul_unanimity`: for `T ⊆ U`,
  `∑_{S ⊆ U} d S * unanimity S T = ∑_{S ⊆ T} d S`.
* `TauCeti.eq_sum_smul_unanimity_iff`: on a finite type, `v = ∑_S d S • unanimity S` if and only
  if `d = dividend v`.
* `TauCeti.eq_sum_nonempty_smul_unanimity_iff`: for `v ∅ = 0`, the same basis statement with the
  unanimity games of the nonempty coalitions.
* `TauCeti.dividend_unanimity`, `TauCeti.dividend_finsetSum`: the dividends of a unanimity game
  and of an additive set function.
* `TauCeti.dividend_fun_inter`: the dividends of `T ↦ v (T ∩ U)` are those of `v` at the
  coalitions contained in `U`, and `0` elsewhere.
* `TauCeti.isSubmodular_neg_unanimity`: a unanimity game is convex.
* `TauCeti.isSubmodular_neg_of_dividend_nonneg`: a set function whose dividends are nonnegative
  on the coalitions of at least two players is convex.

## References

* L. S. Shapley, *A value for n-person games*, RAND paper P-295, 1952; published in
  *Contributions to the theory of games II*, Ann. of Math. Stud. **28**, Princeton University
  Press, 1953, 307-317. Lemma 3 with (7) and (8), for the expansion of a game. The dividend
  criterion is proved here.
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

/-- A unanimity game is `1` at a coalition exactly when the coalition contains `S`. -/
@[simp]
theorem unanimity_eq_one_iff {S T : Finset ι} : unanimity S T = 1 ↔ S ⊆ T := by
  by_cases h : S ⊆ T <;> simp [h]

/-- A unanimity game is `0` at a coalition exactly when the coalition does not contain `S`. -/
@[simp]
theorem unanimity_eq_zero_iff {S T : Finset ι} : unanimity S T = 0 ↔ ¬S ⊆ T := by
  by_cases h : S ⊆ T <;> simp [h]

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
  rw [unanimity_eq_zero_iff, subset_empty, ← not_nonempty_iff_eq_empty, not_not]

/-- A unanimity game at an intersection is the product of its values. -/
theorem unanimity_inter (S A B : Finset ι) :
    unanimity S (A ∩ B) = unanimity S A * unanimity S B := by
  by_cases hA : S ⊆ A <;> by_cases hB : S ⊆ B <;> simp [hA, hB]

/-- Players outside `S` are null in `unanimity S`: inserting `i ∉ S` into a coalition does not
change its worth. -/
@[simp]
theorem unanimity_insert_of_notMem {S T : Finset ι} {i : ι} (hi : i ∉ S) :
    unanimity S (insert i T) = unanimity S T := by
  simp only [unanimity_apply, subset_insert_iff_of_notMem hi]

/-- Any two members of `S` are symmetric in `unanimity S`: adding either one to a coalition
containing neither yields the same worth. -/
theorem unanimity_insert_symm {S T : Finset ι} {i j : ι} (hiS : i ∈ S) (hjS : j ∈ S)
    (hiT : i ∉ T) (hjT : j ∉ T) :
    unanimity S (insert i T) = unanimity S (insert j T) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hnot {a b : ι} (hbS : b ∈ S) (hbT : b ∉ T) (hba : b ≠ a) :
      unanimity S (insert a T) = 0 :=
    unanimity_of_not_subset fun h ↦ hbT ((mem_insert.mp (h hbS)).resolve_left hba)
  rw [hnot hjS hjT hij.symm, hnot hiS hiT hij]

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

/-- The dividend commutes with the negation of the set function. -/
@[simp]
theorem dividend_neg (v : Finset ι → ℝ) : dividend (-v) = -dividend v := by
  ext S
  simp only [dividend_def, Pi.neg_apply, mul_neg, sum_neg_distrib]

/-- The dividend commutes with the subtraction of set functions. -/
@[simp]
theorem dividend_sub (v w : Finset ι → ℝ) : dividend (v - w) = dividend v - dividend w := by
  ext S
  simp only [dividend_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- The dividend of a finite sum of set functions is the sum of their dividends. -/
@[simp]
theorem dividend_sum {κ : Type*} (s : Finset κ) (v : κ → Finset ι → ℝ) :
    dividend (∑ i ∈ s, v i) = ∑ i ∈ s, dividend (v i) := by
  ext S
  simp only [dividend_def, Finset.sum_apply, mul_sum]
  exact sum_comm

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
@[simp]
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

/-- The dividends of the constant set function `1`: `1` at the empty coalition and `0` at every
other coalition. -/
@[simp]
theorem dividend_one [DecidableEq ι] (T : Finset ι) :
    dividend (1 : Finset ι → ℝ) T = if T = ∅ then 1 else 0 := by
  rw [← unanimity_empty, dividend_unanimity]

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

/-- The dividends of the set function `T ↦ v (T ∩ U)`, in which only the players of `U` count:
those of `v` at the coalitions contained in `U`, and `0` at every other coalition. -/
theorem dividend_fun_inter [DecidableEq ι] (v : Finset ι → ℝ) (U S : Finset ι) :
    dividend (fun T ↦ v (T ∩ U)) S = if S ⊆ U then dividend v S else 0 := by
  have h : (fun S ↦ if S ⊆ U then dividend v S else 0) = dividend (fun T ↦ v (T ∩ U)) :=
    eq_dividend_iff_sum_powerset_eq.mpr fun T ↦ by
      rw [← sum_filter, ← sum_powerset_dividend v (T ∩ U)]
      exact sum_congr (by ext R; simp [subset_inter_iff]) fun _ _ ↦ rfl
  exact (congrFun h S).symm

/-- A combination of the unanimity games of the subcoalitions of `U`, at a subcoalition `T` of
`U`, is the sum of the coefficients of the subcoalitions of `T`. -/
theorem sum_powerset_mul_unanimity [DecidableEq ι] (d : Finset ι → ℝ) {T U : Finset ι}
    (hTU : T ⊆ U) : ∑ S ∈ U.powerset, d S * unanimity S T = ∑ S ∈ T.powerset, d S := by
  simp only [unanimity_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [mem_filter, mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨h.trans hTU, h⟩⟩

/-- Evaluation of a linear combination of unanimity games: the sum of the coefficients of the
subcoalitions. -/
theorem sum_smul_unanimity_apply [Fintype ι] [DecidableEq ι] (d : Finset ι → ℝ)
    (T : Finset ι) : (∑ S, d S • unanimity S) T = ∑ S ∈ T.powerset, d S := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← powerset_univ]
  exact sum_powerset_mul_unanimity d (subset_univ T)

/-- **The unanimity basis.** On a finite type of players, a set function is a linear combination
of the unanimity games with coefficients `d` if and only if `d` is its family of dividends. -/
theorem eq_sum_smul_unanimity_iff [Fintype ι] [DecidableEq ι] (v d : Finset ι → ℝ) :
    v = ∑ S, d S • unanimity S ↔ d = dividend v := by
  rw [eq_dividend_iff_sum_powerset_eq, funext_iff]
  exact forall_congr' fun T ↦ by rw [sum_smul_unanimity_apply, eq_comm]

/-- **The unanimity basis of the games.** On a finite type of players, a set function `v` with
`v ∅ = 0` is a linear combination of the unanimity games of the nonempty coalitions with
coefficients `d` if and only if `d` agrees with the dividends of `v` on the nonempty
coalitions. -/
theorem eq_sum_nonempty_smul_unanimity_iff [Fintype ι] [DecidableEq ι] {v : Finset ι → ℝ}
    (hv : v ∅ = 0) (d : Finset ι → ℝ) :
    v = ∑ S with S.Nonempty, d S • unanimity S ↔ ∀ S, S.Nonempty → d S = dividend v S := by
  have hsum : ∑ S with S.Nonempty, d S • unanimity S =
      ∑ S, (if S.Nonempty then d S else 0) • unanimity S := by
    rw [sum_filter]
    exact sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  rw [hsum, eq_sum_smul_unanimity_iff, funext_iff]
  refine ⟨fun h S hS ↦ by simpa [hS] using h S, fun h S ↦ ?_⟩
  by_cases hS : S.Nonempty
  · simp [hS, h S hS]
  · simp [not_nonempty_iff_eq_empty.1 hS, hv]

/-- On the subcoalitions `T` of a coalition `U`, a set function is the combination of the
unanimity games of the subcoalitions of `U` with its dividends as coefficients. -/
theorem sum_powerset_dividend_mul_unanimity [DecidableEq ι] (v : Finset ι → ℝ)
    {T U : Finset ι} (hTU : T ⊆ U) : ∑ S ∈ U.powerset, dividend v S * unanimity S T = v T :=
  (sum_powerset_mul_unanimity (dividend v) hTU).trans (sum_powerset_dividend v T)

/-- **The dividend criterion.** A set function whose dividends are nonnegative on the coalitions
of at least two players is convex: its negation is submodular. -/
theorem isSubmodular_neg_of_dividend_nonneg [DecidableEq ι] {v : Finset ι → ℝ}
    (h : ∀ S : Finset ι, 2 ≤ #S → 0 ≤ dividend v S) : IsSubmodular (-v) := by
  rw [isSubmodular_def]
  intro A B
  have hterm : ∀ S ∈ (A ∪ B).powerset,
      0 ≤ dividend v S * ((1 - unanimity S A) * (1 - unanimity S B)) := by
    intro S hS
    by_cases hA : S ⊆ A
    · simp [unanimity_of_subset hA]
    by_cases hB : S ⊆ B
    · simp [unanimity_of_subset hB]
    obtain ⟨x, hxS, hxA⟩ := not_subset.1 hA
    obtain ⟨y, hyS, hyB⟩ := not_subset.1 hB
    have hxB : x ∈ B := (mem_union.1 (mem_powerset.1 hS hxS)).resolve_left hxA
    have h2 : 2 ≤ #S := one_lt_card.2 ⟨x, hxS, y, hyS, fun hxy ↦ hyB (hxy ▸ hxB)⟩
    simpa [unanimity_of_not_subset hA, unanimity_of_not_subset hB] using h S h2
  have hexp : ∑ S ∈ (A ∪ B).powerset,
      dividend v S * ((1 - unanimity S A) * (1 - unanimity S B)) =
        v (A ∪ B) + v (A ∩ B) - v A - v B := by
    rw [← sum_powerset_dividend_mul_unanimity v (subset_union_left : A ⊆ A ∪ B),
      ← sum_powerset_dividend_mul_unanimity v (subset_union_right : B ⊆ A ∪ B),
      ← sum_powerset_dividend_mul_unanimity v
        (inter_subset_left.trans subset_union_left : A ∩ B ⊆ A ∪ B),
      ← sum_powerset_dividend v (A ∪ B)]
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    simp only [unanimity_inter]
    exact sum_congr rfl fun _ _ ↦ by ring
  have key := Finset.sum_nonneg hterm
  rw [hexp] at key
  simp only [Pi.neg_apply]
  linarith

/-- A unanimity game is convex: its negation is submodular. -/
theorem isSubmodular_neg_unanimity [DecidableEq ι] (S : Finset ι) :
    IsSubmodular (-unanimity S) :=
  isSubmodular_neg_of_dividend_nonneg fun T _ ↦ by rw [dividend_unanimity]; split_ifs <;> norm_num

end Dividend

end TauCeti
