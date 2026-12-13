/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.SetInterval
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Geometric series of `exp (-1)` in `ℝ≥0∞`

In `ℝ≥0∞` the values `exp (-m)` at natural numbers `m` are the powers of `q = exp (-1)`, and the
geometric series of ratio `q` has finite sum `(1 - q)⁻¹`. Truncating its terms at a level
`p ≤ 1` gives `∑ m, min p (q ^ m) ≤ -p log p + p * (1 + (1 - q)⁻¹)`: the first `⌊-log p⌋ + 1`
terms are at most `p`, and the later ones are at most `p` times the geometric series. Along the
two-sided sequence `exp (-(n a))`, `n ∈ ℤ`, the indices with `exp (-(n a)) ≤ y` are bounded below,
so the terms `exp (-(n P₀))` over them form the tail of a geometric series. These bounds turn
exponential tail estimates into bounds on lower integrals.

## Main results

* `ENNReal.ofReal_exp_neg_natCast`: `exp (-m) = exp (-1) ^ m` in `ℝ≥0∞`.
* `ENNReal.inv_one_sub_ofReal_exp_neg_one_lt_top`: `(1 - exp (-1))⁻¹ < ∞` in `ℝ≥0∞`.
* `TauCeti.tsum_min_exp_neg_pow_le`: the truncated geometric series bound.
* `TauCeti.tsum_indicator_ofReal_exp_le`: over integers `n` with `exp (-(n a)) ≤ y`, the terms
  `exp (-(n P₀))` sum to at most `y ^ (P₀ / a) / (1 - exp (-P₀))`.
-/

public section

open Real

open scoped ENNReal

namespace ENNReal

/-- `exp (-m)` as a power of `exp (-1)`, in `ℝ≥0∞`. -/
theorem ofReal_exp_neg_natCast (m : ℕ) :
    ENNReal.ofReal (exp (-(m : ℝ))) = ENNReal.ofReal (exp (-1)) ^ m := by
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul, mul_neg_one]

/-- The sum `(1 - exp (-1))⁻¹` of the geometric series of ratio `exp (-1)` is finite. -/
theorem inv_one_sub_ofReal_exp_neg_one_lt_top : (1 - ENNReal.ofReal (exp (-1)))⁻¹ < ∞ := by
  have h₁ : ENNReal.ofReal (exp (-1)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le).2
      (exp_lt_one_iff.2 (by norm_num))
  exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt h₁)

end ENNReal

namespace TauCeti

/-- **Summing truncated exponential tails.** For `p ≤ 1`,
`∑ m, min p (exp (-1) ^ m) ≤ -p log p + p * (1 + (1 - exp (-1))⁻¹)`: the first `⌊-log p⌋ + 1`
terms are at most `p`, and the later ones are at most `p` times a geometric series. -/
theorem tsum_min_exp_neg_pow_le {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∑' m : ℕ, min p (ENNReal.ofReal (exp (-1)) ^ m) ≤
      ENNReal.ofReal (negMulLog p.toReal) + p * (1 + (1 - ENNReal.ofReal (exp (-1)))⁻¹) := by
  set q := ENNReal.ofReal (exp (-1))
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  set r := p.toReal
  have hr0 : 0 < r := ENNReal.toReal_pos hp0 hpt
  have hr1 : r ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  set L := -log r
  have hL0 : 0 ≤ L := neg_nonneg.2 (log_nonpos hr0.le hr1)
  set M := ⌊L⌋₊ + 1
  -- the tail terms are at most `p` times a geometric series
  have hqM : q ^ M ≤ p := by
    rw [← ENNReal.ofReal_exp_neg_natCast, ← ENNReal.ofReal_toReal hpt]
    refine ENNReal.ofReal_le_ofReal ?_
    calc exp (-(M : ℝ)) ≤ exp (-L) := by
          refine exp_le_exp.2 (neg_le_neg ?_)
          push_cast [M]
          exact (Nat.lt_floor_add_one L).le
      _ = r := by rw [neg_neg, exp_log hr0]
  have htail : ∑' m : ℕ, min p (q ^ (m + M)) ≤ (1 - q)⁻¹ * p := by
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun m ↦ (min_le_right _ _).trans ?_
    rw [pow_add]
    gcongr
  have hhead : ∑ m ∈ Finset.range M, min p (q ^ m) ≤ M * p := by
    refine (Finset.sum_le_sum fun m _ ↦ min_le_left _ _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfloor : (⌊L⌋₊ : ℝ≥0∞) * p ≤ ENNReal.ofReal (negMulLog r) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hpt, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (⌊L⌋₊ : ℝ) * r ≤ L * r := mul_le_mul_of_nonneg_right (Nat.floor_le hL0) hr0.le
      _ = negMulLog r := by simp only [L, negMulLog]; ring
  rw [((CompleteLattice.summable (f := fun m : ℕ ↦ min p (q ^ (m + M)))).hasSum.sum_range_add
    ).tsum_eq]
  calc ∑ m ∈ Finset.range M, min p (q ^ m) + ∑' m : ℕ, min p (q ^ (m + M))
      ≤ M * p + (1 - q)⁻¹ * p := add_le_add hhead htail
    _ = (⌊L⌋₊ : ℝ≥0∞) * p + p * (1 + (1 - q)⁻¹) := by
        simp only [M, Nat.cast_add, Nat.cast_one]
        ring
    _ ≤ ENNReal.ofReal (negMulLog r) + p * (1 + (1 - q)⁻¹) := by gcongr


/-- Along the two-sided geometric sequence `exp (-(n a))`, `n ∈ ℤ`, the terms `exp (-(n P₀))`
over a set of indices with `exp (-(n a)) ≤ y` sum to at most `y ^ (P₀ / a) / (1 - exp (-P₀))`. -/
theorem tsum_indicator_ofReal_exp_le {a P₀ y : ℝ} (ha : 0 < a) (hP₀ : 0 < P₀)
    (hy : 0 < y) {S : Set ℤ} (hS : ∀ n ∈ S, exp (-(n * a)) ≤ y) :
    ∑' n, S.indicator (fun n : ℤ ↦ ENNReal.ofReal (exp (-(n * P₀)))) n ≤
      ENNReal.ofReal (y ^ (P₀ / a) * (1 - exp (-P₀))⁻¹) := by
  set f : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (exp (-(n * P₀)))
  set j : ℤ := ⌈-log y / a⌉
  have hr := Real.one_sub_exp_neg_pos hP₀
  -- every index in `S` is at least `j`, and the indices `n ≥ j` are the `j + k`, `k ∈ ℕ`
  have hj (n : ℤ) (hn : n ∈ S) : j ≤ n := Int.ceil_le.2 <| by
    rw [div_le_iff₀ ha, neg_le]
    exact (le_log_iff_exp_le hy).2 (hS n hn)
  have hinj : Function.Injective fun k : ℕ ↦ j + k := fun k k' h ↦ by simpa using h
  have hrange : Set.range (fun k : ℕ ↦ j + k) = Set.Ici j := by
    rw [Set.range_comp' (j + ·) Nat.cast, Nat.range_cast_int, Set.image_const_add_Ici, add_zero]
  have hshift : ∑' n, (Set.Ici j).indicator f n = ∑' k : ℕ, f (j + k) := by
    rw [← hinj.tsum_eq (Set.support_indicator_subset.trans hrange.ge)]
    exact tsum_congr fun k ↦ Set.indicator_of_mem (by simp) f
  calc ∑' n, S.indicator f n ≤ ∑' n, (Set.Ici j).indicator f n :=
        tsum_le_tsum fun n ↦ Set.indicator_le_indicator_of_subset (fun m hm ↦ hj m hm)
          (fun _ ↦ bot_le) n
    _ = ∑' k : ℕ, ENNReal.ofReal (exp (-(j * P₀))) * ENNReal.ofReal (exp (-P₀)) ^ k := by
        rw [hshift]
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
          ← exp_natCast_mul, ← exp_add]
        simp only [f]
        congr 2
        push_cast
        ring
    _ = ENNReal.ofReal (exp (-(j * P₀)) * (1 - exp (-P₀))⁻¹) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (exp_pos _).le, ← ENNReal.ofReal_inv_of_pos hr,
          ← ENNReal.ofReal_mul (exp_pos _).le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hr.le))
        rw [rpow_def_of_pos hy]
        refine exp_le_exp.2 ?_
        have h1 : -log y ≤ j * a := (div_le_iff₀ ha).1 (Int.le_ceil _)
        rw [mul_div_assoc', le_div_iff₀ ha]
        nlinarith

end TauCeti
