/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Normed.Module.RademacherSum.Signs
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Algebra.Order.Ring.Int.Basic
import TauCeti.Data.Nat.Choose.Central

/-!
# The mean absolute value of a sum of signs

For a finite type `ι` with `n` elements, the sum `S ε = ∑ i, εᵢ` of a sign vector `ε : ι → ℤˣ`
is the position after `n` steps of the simple random walk. This file computes the law of `S` and
the exact average of `|S|` over the sign cube, and deduces the sharp lower bound

`√(n / 2) ≤ 𝔼_ε |∑ i, εᵢ|`,

the case of equal coefficients of Khintchine's inequality for `p = 1` with Szarek's constant
`1 / √2`. Equality holds for `n = 2`. This lower bound is the probabilistic input of the lower
bound `L ‖v - w‖ √(T / 8)` on the regret of online linear optimization.

Exactly `C(n, k)` sign vectors have `k` coordinates equal to `-1`, that is, sum `n - 2k`; in
particular `C(2m, m)` of the `4 ^ m` sign vectors on `2m` coordinates sum to `0`. Since
`(|s + 1| + |s - 1|) / 2 = |s| + [s = 0]` for an integer `s`, adding one sign raises the average
of `|S|` by the proportion of sign vectors with `S = 0`. Hence

* `𝔼_ε |S| = 2m C(2m, m) / 4 ^ m` when `n = 2m`, and
* `𝔼_ε |S| = (2m + 1) C(2m, m) / 4 ^ m` when `n = 2m + 1`,

and the lower bound follows from `(4 ^ m) ^ 2 ≤ 4m C(2m, m) ^ 2`, that is
`4 ^ m ≤ 2 √m C(2m, m)` (`Nat.four_pow_sq_le_four_mul_self_mul_centralBinom_sq`).

## Main declarations

* `TauCeti.card_filter_sum_units_eq_card_sub_two_mul_eq_choose`: exactly `C(n, k)` sign vectors
  have sum `n - 2k`.
* `TauCeti.sum_fin_succ_units_comp_sum` and `TauCeti.expect_fin_succ_units_comp_sum`: summing or
  averaging a function of the sum of `n + 1` signs splits off the first sign.
* `TauCeti.expect_abs_sum_units_of_card_eq_two_mul` and
  `TauCeti.expect_abs_sum_units_of_card_eq_two_mul_add_one`: the exact average of `|S|`.
* `TauCeti.sqrt_card_div_two_le_expect_abs_sum_units`: `√(n / 2) ≤ 𝔼_ε |∑ i, εᵢ|`.

## References

* S. J. Szarek, *On the best constants in the Khinchin inequality*, Studia Math. 58 (1976),
  197–208.
* U. Haagerup, *The best constants in the Khintchine inequality*, Studia Math. 70 (1981),
  231–283.
* F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213, Theorem A.14.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exactly `C(n, k)` sign vectors on a type with `n` elements have sum `n - 2k`: those with `k`
coordinates equal to `-1`. -/
theorem card_filter_sum_units_eq_card_sub_two_mul_eq_choose (k : ℕ) :
    #{ε : ι → ℤˣ | ∑ i, (ε i : ℤ) = Fintype.card ι - 2 * k} = (Fintype.card ι).choose k := by
  have hcard := card_powersetCard k (univ : Finset ι)
  rw [card_univ] at hcard
  rw [← hcard]
  -- A sign vector corresponds to the set of coordinates where it is `-1`.
  refine card_nbij' (fun ε ↦ ({i | ε i = -1} : Finset ι)) (fun s i ↦ if i ∈ s then -1 else 1)
    ?_ ?_ ?_ ?_
  · intro ε hε
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      Int.sum_units_eq_card_sub_two_mul_card_filter, card_univ] at hε
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and]
    omega
  · intro s hs
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hs
    have hs' : ({i | (if i ∈ s then -1 else 1 : ℤˣ) = -1} : Finset ι) = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      Int.sum_units_eq_card_sub_two_mul_card_filter, card_univ, hs', hs]
  · intro ε _
    funext i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  · intro s _
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

end Count

/-- Summing a function of the sum of `n + 1` signs over the sign cube splits off the first sign,
which shifts the sum of the remaining `n` signs by `1` or by `-1`. -/
theorem sum_fin_succ_units_comp_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (φ : ℤ → M) :
    ∑ ε : Fin (n + 1) → ℤˣ, φ (∑ i, (ε i : ℤ)) =
      ∑ ε : Fin n → ℤˣ, (φ (∑ i, (ε i : ℤ) + 1) + φ (∑ i, (ε i : ℤ) - 1)) := by
  rw [← (Fin.consEquiv fun _ ↦ ℤˣ).sum_comp, Fintype.sum_prod_type, UnitsInt.univ,
    sum_pair (by decide), ← sum_add_distrib]
  simp [Fin.sum_univ_succ, add_comm, sub_eq_add_neg]

/-- Averaging a function of the sum of `n + 1` signs over the sign cube splits off the first sign:
the average is the mean of the averages over the `n` remaining signs of the sum shifted by `1` and
by `-1`. -/
theorem expect_fin_succ_units_comp_sum (n : ℕ) (φ : ℝ → ℝ) :
    𝔼 ε : Fin (n + 1) → ℤˣ, φ (∑ i, ((ε i : ℤ) : ℝ)) =
      (𝔼 ε : Fin n → ℤˣ, φ (∑ i, ((ε i : ℤ) : ℝ) + 1) +
        𝔼 ε : Fin n → ℤˣ, φ (∑ i, ((ε i : ℤ) : ℝ) - 1)) / 2 := by
  have h := sum_fin_succ_units_comp_sum (M := ℝ) n fun m ↦ φ m
  push_cast at h
  simp only [Fintype.expect_eq_sum_div_card, h, sum_add_distrib, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_units_int, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  field_simp
  push_cast
  ring

/-- Adding a sign raises the sum of `|S|` over the sign cube by the number of sign vectors with
`S = 0`, counted twice for the two values of the new sign. -/
private theorem sum_abs_sum_fin_succ_units (n : ℕ) :
    ∑ ε : Fin (n + 1) → ℤˣ, |∑ i, (ε i : ℤ)| =
      2 * ∑ ε : Fin n → ℤˣ, |∑ i, (ε i : ℤ)| + 2 * #{ε : Fin n → ℤˣ | ∑ i, (ε i : ℤ) = 0} := by
  rw [sum_fin_succ_units_comp_sum, natCast_card_filter, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun ε _ ↦ Int.abs_add_one_add_abs_sub_one _

private theorem card_filter_sum_fin_two_mul_units_eq_zero (m : ℕ) :
    #{ε : Fin (2 * m) → ℤˣ | ∑ i, (ε i : ℤ) = 0} = m.centralBinom := by
  have h := card_filter_sum_units_eq_card_sub_two_mul_eq_choose (ι := Fin (2 * m)) m
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, sub_self] at h
  rw [h, Nat.centralBinom_eq_two_mul_choose]

private theorem card_filter_sum_fin_two_mul_add_one_units_eq_zero (m : ℕ) :
    #{ε : Fin (2 * m + 1) → ℤˣ | ∑ i, (ε i : ℤ) = 0} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro ε _ h
  rw [Int.sum_units_eq_card_sub_two_mul_card_filter, card_univ, Fintype.card_fin] at h
  omega

/-- The sum of `|S|` over the sign cube on `2m` and on `2m + 1` coordinates. -/
private theorem sum_abs_sum_fin_units (m : ℕ) :
    ∑ ε : Fin (2 * m) → ℤˣ, |∑ i, (ε i : ℤ)| = 2 * m * m.centralBinom ∧
      ∑ ε : Fin (2 * m + 1) → ℤˣ, |∑ i, (ε i : ℤ)| = 2 * (2 * m + 1) * m.centralBinom := by
  induction m with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [sum_abs_sum_fin_succ_units]
    simp
  | succ m ih =>
    have heven : ∑ ε : Fin (2 * (m + 1)) → ℤˣ, |∑ i, (ε i : ℤ)| =
        2 * (m + 1 : ℕ) * (m + 1).centralBinom := by
      have hrec : ((m + 1 : ℕ) : ℤ) * (m + 1).centralBinom =
          2 * (2 * m + 1) * m.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_abs_sum_fin_succ_units,
        sum_abs_sum_fin_succ_units, ih.1, card_filter_sum_fin_two_mul_units_eq_zero,
        card_filter_sum_fin_two_mul_add_one_units_eq_zero]
      linear_combination (-2) * hrec
    refine ⟨heven, ?_⟩
    rw [sum_abs_sum_fin_succ_units, heven, card_filter_sum_fin_two_mul_units_eq_zero]
    push_cast
    ring

section Expect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem expect_abs_sum_units_eq_sum_fin {n : ℕ} (hι : Fintype.card ι = n) :
    𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| =
      ((∑ ε : Fin n → ℤˣ, |∑ i, (ε i : ℤ)| : ℤ) : ℝ) / 2 ^ n := by
  have h := expect_sum_units_smul_comp_equiv (Fintype.equivFinOfCardEq hι).symm (|·|)
    fun _ : ι ↦ (1 : ℝ)
  simp only [Function.comp_apply, Int.units_smul_eq_cast_mul, mul_one] at h
  rw [← h, Fintype.expect_eq_sum_div_card]
  simp

/-- On `2m` coordinates, the average of `|∑ i, εᵢ|` over the sign cube is
`2m C(2m, m) / 4 ^ m`. -/
theorem expect_abs_sum_units_of_card_eq_two_mul {m : ℕ} (hι : Fintype.card ι = 2 * m) :
    𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = 2 * m * m.centralBinom / 4 ^ m := by
  rw [expect_abs_sum_units_eq_sum_fin hι, (sum_abs_sum_fin_units m).1, pow_mul]
  norm_num

/-- On `2m + 1` coordinates, the average of `|∑ i, εᵢ|` over the sign cube is
`(2m + 1) C(2m, m) / 4 ^ m`, the same as on `2m + 2` coordinates. -/
theorem expect_abs_sum_units_of_card_eq_two_mul_add_one {m : ℕ}
    (hι : Fintype.card ι = 2 * m + 1) :
    𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = (2 * m + 1) * m.centralBinom / 4 ^ m := by
  rw [expect_abs_sum_units_eq_sum_fin hι, (sum_abs_sum_fin_units m).2, pow_succ, pow_mul]
  push_cast
  field_simp
  ring

/-- **Khintchine's inequality for `p = 1` with equal coefficients and Szarek's constant.** The
average of `|ε₁ + ⋯ + εₙ|` over the `2 ^ n` sign vectors is at least `√(n / 2)`, with equality
for `n = 2`. -/
theorem sqrt_card_div_two_le_expect_abs_sum_units :
    √(Fintype.card ι / 2 : ℝ) ≤ 𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| := by
  refine Real.sqrt_le_iff.2 ⟨expect_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have key (m : ℕ) (hm : m ≠ 0) : ((4 : ℝ) ^ m) ^ 2 ≤ 4 * m * (m.centralBinom : ℝ) ^ 2 := by
    exact_mod_cast Nat.four_pow_sq_le_four_mul_self_mul_centralBinom_sq hm
  obtain ⟨m, hm | hm⟩ := (Fintype.card ι).even_or_odd'
  · rw [expect_abs_sum_units_of_card_eq_two_mul hm, hm]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    rw [div_pow, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (key m hm0) (Nat.cast_nonneg (α := ℝ) m)]
  · rw [expect_abs_sum_units_of_card_eq_two_mul_add_one hm, hm]
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    rw [div_pow, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (key m hm0) (by positivity : (0 : ℝ) ≤ 2 * m + 1),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (m.centralBinom : ℝ))]

end Expect

end TauCeti
