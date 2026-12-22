/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The multilevel Monte Carlo complexity theorem

Multilevel Monte Carlo estimates the expectation of a fine-level quantity by a telescoping sum
of level corrections, each estimated by an independent sample mean of `N l` samples. With level
biases `bias l`, level variances `V l` and level costs `C l`, the finest level `L` and the sample
sizes give the mean square error `bias L ^ 2 + ∑_{l ≤ L} V l / N l` at the cost
`∑_{l ≤ L} N l C l`. Giles' complexity theorem bounds the cost needed to reach mean square error
`ε²` when the three quantities decay or grow geometrically, with the rates `α`, `β`, `γ`. This file
proves the deterministic form of that theorem, with level ratio `2`.

## Main results

* `TauCeti.multilevel_cost_ge_and_optimal`: the least cost under a variance budget for positive
  real sample sizes, by finite-sum Cauchy–Schwarz.
* `TauCeti.exists_multilevel_sampleSizes`: for `V l ≤ K 2^(-β l)` and `C l ≤ K 2^(γ l)` at the
  levels `l ≤ L`, some sample sizes `N l ≥ 1` give variance at most `ε² / 4` at cost at most
  `K ∑ 2^(γ l) + 4 ε⁻² (K ∑ 2^((γ - β) l / 2))²`.
* `TauCeti.exists_multilevel_sampleSizes_of_bias`: with the finest level chosen from the bias
  decay, the mean square error is below `ε²`.
* `TauCeti.exists_multilevel_sampleBudget_of_lt`, `TauCeti.exists_multilevel_sampleBudget_of_eq`,
  `TauCeti.exists_multilevel_sampleBudget_of_gt`: the cost bounds `ε⁻²`, `ε⁻² (log ε)²` and
  `ε ^ (-2 - (γ - β) / α)` in the three regimes `γ < β`, `β = γ`, `β < γ`.
* `TauCeti.exists_multilevel_sampleBudget`: the complexity theorem, all three regimes at once.
* `TauCeti.exists_multilevel_sampleBudget_of_bias_eq_zero`: if the bias vanishes at some level,
  the cost is at most `c₄ ε⁻²`, with no hypothesis on the variances and costs.

The structure of the proof (bias cutoff, rounded optimal allocation, geometric sums in each
regime) follows lean-NASC (https://github.com/bjbraams/lean-NASC), file
`NASC/MonteCarlo/Multilevel.lean` (`exists_multilevel_sample_budget`).

## References

* M. B. Giles, *Multilevel Monte Carlo methods*, Acta Numerica 24 (2015), 259–328, Theorem 2.1.
-/

public section

noncomputable section

open Finset Real

namespace TauCeti

/-- At the level `L = ⌈log x / (α log 2)⌉₊` with `α > 0` and `x > 0`, the factor `2 ^ (-α L)` is
at most `x⁻¹`. -/
private theorem two_rpow_neg_mul_natCeil_le {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    (2 : ℝ) ^ (-α * ⌈log x / (α * log 2)⌉₊) ≤ x⁻¹ := by
  have hpow : x ≤ (2 : ℝ) ^ (α * ⌈log x / (α * log 2)⌉₊) := by
    rw [rpow_def_of_pos two_pos, ← log_le_iff_le_exp hx]
    have := Nat.le_ceil (log x / (α * log 2))
    rw [div_le_iff₀ (mul_pos hα (log_pos one_lt_two))] at this
    nlinarith
  rw [neg_mul, rpow_neg zero_le_two]
  exact inv_anti₀ hx hpow

/-- At the level `L = ⌈log (2 K / ε) / (α log 2)⌉₊` with `α > 0` and `0 < ε ≤ 2 K`, the geometric
sum `∑_{l ≤ L} 2 ^ (ρ l)` with `ρ > 0` is at most `2 ^ (2ρ) / (2 ^ ρ - 1) · (2 K) ^ (ρ / α) ·
ε ^ (-ρ / α)`. -/
private theorem sum_range_two_rpow_natCeil_le {α ρ K ε : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεK : ε ≤ 2 * K) :
    ∑ l ∈ range (⌈log (2 * K / ε) / (α * log 2)⌉₊ + 1), (2 : ℝ) ^ (ρ * l) ≤
      (2 : ℝ) ^ (2 * ρ) / ((2 : ℝ) ^ ρ - 1) * (2 * K) ^ (ρ / α) * ε ^ (-(ρ / α)) := by
  set t := log (2 * K / ε) / (α * log 2)
  have hx : 1 ≤ 2 * K / ε := by rwa [le_div_iff₀ hε, one_mul]
  have ht : 0 ≤ t := div_nonneg (log_nonneg hx) (mul_pos hα (log_pos one_lt_two)).le
  have hr : 1 < (2 : ℝ) ^ ρ := one_lt_rpow one_lt_two hρ
  simp_rw [rpow_mul_natCast zero_le_two]
  refine (geom_sum_le_pow_div_sub_one hr _).trans ?_
  rw [mul_assoc, rpow_neg hε.le, ← div_eq_mul_inv, ← div_rpow (by linarith) hε.le,
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  -- `2 ^ (ρ t) = (2 K / ε) ^ (ρ / α)` and `⌈t⌉₊ + 1 ≤ t + 2`.
  have hxt : (2 : ℝ) ^ (ρ * t) = (2 * K / ε) ^ (ρ / α) := by
    rw [rpow_def_of_pos two_pos, rpow_def_of_pos (by linarith)]
    congr 1
    simp only [t]
    field_simp
  rw [← rpow_mul_natCast zero_le_two, ← hxt, ← rpow_add two_pos]
  refine rpow_le_rpow_of_exponent_le one_le_two ?_
  have := Nat.ceil_lt_add_one ht
  push_cast
  nlinarith

/-- At the level `L = ⌈log (2 K / ε) / (α log 2)⌉₊` with `α > 0` and `0 < ε ≤ min 1 (2 K)`, the
first cost term `K ∑_{l ≤ L} 2 ^ (ρ l)` with `ρ > 0` is at most
`K · 2 ^ (2ρ) / (2 ^ ρ - 1) · (2 K) ^ (ρ / α) · ε ^ q` for every exponent `q ≤ -ρ / α`. -/
private theorem mul_sum_range_two_rpow_natCeil_le {α ρ q K ε : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hq : q ≤ -(ρ / α)) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεK : ε ≤ 2 * K) :
    K * ∑ l ∈ range (⌈log (2 * K / ε) / (α * log 2)⌉₊ + 1), (2 : ℝ) ^ (ρ * l) ≤
      K * ((2 : ℝ) ^ (2 * ρ) / ((2 : ℝ) ^ ρ - 1)) * (2 * K) ^ (ρ / α) * ε ^ q := by
  have hK : 0 ≤ K := by linarith
  have hr : 1 < (2 : ℝ) ^ ρ := one_lt_rpow one_lt_two hρ
  have hc : 0 ≤ (2 : ℝ) ^ (2 * ρ) / ((2 : ℝ) ^ ρ - 1) * (2 * K) ^ (ρ / α) :=
    mul_nonneg (div_nonneg (by positivity) (by linarith)) (rpow_nonneg (by linarith) _)
  calc _ ≤ K * ((2 : ℝ) ^ (2 * ρ) / ((2 : ℝ) ^ ρ - 1) * (2 * K) ^ (ρ / α) * ε ^ (-(ρ / α))) :=
        mul_le_mul_of_nonneg_left (sum_range_two_rpow_natCeil_le hα hρ hε hεK) hK
    _ ≤ K * ((2 : ℝ) ^ (2 * ρ) / ((2 : ℝ) ^ ρ - 1) * (2 * K) ^ (ρ / α) * ε ^ q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_ge hε hε1 hq) hc) hK
    _ = _ := by ring

/-- At the level `L = ⌈log (2 K / ε) / (α log 2)⌉₊` with `α > 0`, `2 K ≥ 1` and `0 < ε ≤ e⁻¹`,
the number of levels `L + 1` is at most `((log (2 K) + 1) / (α log 2) + 2) |log ε|`. -/
private theorem natCeil_add_one_le_mul_neg_log {α K ε : ℝ} (hα : 0 < α) (hK : 1 ≤ 2 * K)
    (hε : 0 < ε) (hεe : ε ≤ exp (-1)) :
    (⌈log (2 * K / ε) / (α * log 2)⌉₊ : ℝ) + 1 ≤
      ((log (2 * K) + 1) / (α * log 2) + 2) * -log ε := by
  have hD : 0 < α * log 2 := mul_pos hα (log_pos one_lt_two)
  have hM : 1 ≤ -log ε := by
    linarith [(log_le_iff_le_exp hε).mpr hεe]
  have hε1 : ε ≤ 1 := hεe.trans (exp_le_one_iff.mpr (by norm_num))
  have hlogK : 0 ≤ log (2 * K) := log_nonneg hK
  have h := Nat.ceil_lt_add_one (div_nonneg (log_nonneg (by rw [le_div_iff₀ hε]; linarith))
    hD.le : 0 ≤ log (2 * K / ε) / (α * log 2))
  have ht : log (2 * K / ε) / (α * log 2) = (log (2 * K) - log ε) / (α * log 2) := by
    rw [log_div (by positivity) hε.ne']
  have h2 : (log (2 * K) - log ε) / (α * log 2) ≤ (log (2 * K) + 1) / (α * log 2) * -log ε := by
    rw [div_mul_eq_mul_div]
    gcongr
    nlinarith
  linarith [add_mul ((log (2 * K) + 1) / (α * log 2)) 2 (-log ε)]

/-- For a nonempty finite set `s` of levels with positive variances `V` and costs `C`, every
positive real allocation with variance at most `ε ^ 2` for `ε ≠ 0` costs at least
`(ε ^ 2)⁻¹ * (∑ l ∈ s, √(V l * C l)) ^ 2`. The allocation proportional to `√(V l / C l)`
has variance exactly `ε ^ 2` and attains that cost. See Giles (2015), §1.3, (1.1). -/
theorem multilevel_cost_ge_and_optimal {ι : Type*} (V C : ι → ℝ) {s : Finset ι}
    (hs : s.Nonempty) (hV : ∀ l ∈ s, 0 < V l) (hC : ∀ l ∈ s, 0 < C l) {ε : ℝ}
    (hε : ε ≠ 0) :
    (∀ N : ι → ℝ, (∀ l ∈ s, 0 < N l) → (∑ l ∈ s, V l / N l) ≤ ε ^ 2 →
      (ε ^ 2)⁻¹ * (∑ l ∈ s, √(V l * C l)) ^ 2 ≤ ∑ l ∈ s, N l * C l) ∧
    ∃ N : ι → ℝ, (∀ l ∈ s, N l = (ε ^ 2)⁻¹ * √(V l / C l) * ∑ k ∈ s, √(V k * C k)) ∧
      (∀ l ∈ s, 0 < N l) ∧ (∑ l ∈ s, V l / N l) = ε ^ 2 ∧
      (∑ l ∈ s, N l * C l) = (ε ^ 2)⁻¹ * (∑ l ∈ s, √(V l * C l)) ^ 2 := by
  set S := ∑ l ∈ s, √(V l * C l) with hSdef
  have he : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  refine ⟨?_, ?_⟩
  · intro N hN hbudget
    have hcost (l) (hl : l ∈ s) : 0 ≤ N l * C l := (mul_pos (hN l hl) (hC l hl)).le
    rw [inv_mul_eq_div, div_le_iff₀ he]
    calc
      S ^ 2 ≤ (∑ l ∈ s, N l * C l) * ∑ l ∈ s, V l / N l := by
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hcost
          (fun l hl => (div_pos (hV l hl) (hN l hl)).le) ?_
        intro l hl
        rw [sq_sqrt (mul_pos (hV l hl) (hC l hl)).le]
        apply le_of_eq
        field_simp [(hN l hl).ne']
      _ ≤ (∑ l ∈ s, N l * C l) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hbudget (sum_nonneg hcost)
  · have hS : 0 < S := sum_pos (fun l hl => sqrt_pos.2 (mul_pos (hV l hl) (hC l hl))) hs
    let N (l : ι) := (ε ^ 2)⁻¹ * √(V l / C l) * S
    have hN (l) (hl : l ∈ s) : 0 < N l :=
      mul_pos (mul_pos (inv_pos.2 he) (sqrt_pos.2 (div_pos (hV l hl) (hC l hl)))) hS
    have hscale (l) (hl : l ∈ s) : √(V l / C l) * C l = √(V l * C l) := by
      rw [sqrt_div (hV l hl).le, sqrt_mul (hV l hl).le]
      field_simp [(sqrt_pos.2 (hC l hl)).ne'];
        linear_combination -√(V l) * sq_sqrt (hC l hl).le
    refine ⟨N, fun _ _ => rfl, hN, ?_, ?_⟩
    · calc
        ∑ l ∈ s, V l / N l = ∑ l ∈ s, (ε ^ 2 / S) * √(V l * C l) := by
          refine sum_congr rfl fun l hl => (div_eq_iff (hN l hl).ne').2 ?_
          have hprod : √(V l / C l) * √(V l * C l) = V l := by
            rw [← hscale l hl, ← mul_assoc, mul_self_sqrt (div_pos (hV l hl) (hC l hl)).le]
            field_simp [(hC l hl).ne']
          simp only [N]
          field_simp [hS.ne', hε]; linear_combination -hprod
        _ = ε ^ 2 := by rw [← mul_sum, ← hSdef, div_mul_cancel₀ _ hS.ne']
    · calc
        ∑ l ∈ s, N l * C l = ∑ l ∈ s, ((ε ^ 2)⁻¹ * S) * √(V l * C l) := by
          refine sum_congr rfl fun l hl => ?_
          rw [← hscale l hl]
          simp only [N]
          ring
        _ = (ε ^ 2)⁻¹ * S ^ 2 := by rw [← mul_sum, ← hSdef]; ring

/-- **Multilevel sample sizes.** Let `ε > 0`, let `L` be a finest level, and let the level
variances and costs satisfy `V l ≤ K 2^(-β l)` and `C l ≤ K 2^(γ l)` for `l ≤ L`, with a constant
`K` of any sign. Then there are sample sizes `N l ≥ 1` that make the variance
`∑_{l ≤ L} V l / N l` at most `ε² / 4` at a cost at most `K ∑_{l ≤ L} 2^(γ l) + 4 ε⁻² (K σ)²`,
where `σ = ∑_{l ≤ L} 2^((γ - β) l / 2)`. -/
theorem exists_multilevel_sampleSizes (V C : ℕ → ℝ) {β γ K ε : ℝ} (hε : 0 < ε) (L : ℕ)
    (hV : ∀ l ≤ L, V l ≤ K * (2 : ℝ) ^ (-β * l)) (hC : ∀ l ≤ L, C l ≤ K * (2 : ℝ) ^ (γ * l)) :
    ∃ N : ℕ → ℕ, (∀ l ≤ L, 1 ≤ N l) ∧ ∑ l ∈ range (L + 1), V l / N l ≤ ε ^ 2 / 4 ∧
      ∑ l ∈ range (L + 1), (N l : ℝ) * C l ≤ K * ∑ l ∈ range (L + 1), (2 : ℝ) ^ (γ * l) +
        4 / ε ^ 2 * (K * ∑ l ∈ range (L + 1), (2 : ℝ) ^ ((γ - β) / 2 * l)) ^ 2 := by
  rcases le_or_gt K 0 with hK | hK
  · refine ⟨fun _ => 1, fun _ _ => le_rfl, ?_, ?_⟩
    · simp only [Nat.cast_one, div_one]
      exact (sum_nonpos fun l hl => (hV l (Nat.lt_succ_iff.mp (mem_range.mp hl))).trans
        (mul_nonpos_of_nonpos_of_nonneg hK (by positivity))).trans (by positivity)
    · simp only [Nat.cast_one, one_mul, mul_sum]
      exact (sum_le_sum fun l hl => hC l (Nat.lt_succ_iff.mp (mem_range.mp hl))).trans
        (le_add_of_nonneg_right (by positivity))
  set σ := ∑ l ∈ range (L + 1), (2 : ℝ) ^ ((γ - β) / 2 * l) with hσdef
  have hσ : 0 < σ := sum_pos (fun _ _ => by positivity) nonempty_range_add_one
  -- The real sample sizes before rounding up.
  set x : ℕ → ℝ := fun l => 4 / ε ^ 2 * (2 : ℝ) ^ (-(β + γ) / 2 * l) * (K * σ) with hxdef
  have hx (l : ℕ) : 0 < x l := by positivity
  have h1 (l : ℕ) : (2 : ℝ) ^ (-(β + γ) / 2 * l) * (2 : ℝ) ^ (γ * l) =
      (2 : ℝ) ^ ((γ - β) / 2 * l) := by
    rw [← rpow_add two_pos]
    congr 1
    ring
  have h2 (l : ℕ) : (2 : ℝ) ^ (-β * l) =
      (2 : ℝ) ^ (-(β + γ) / 2 * l) * (2 : ℝ) ^ ((γ - β) / 2 * l) := by
    rw [← rpow_add two_pos]
    congr 1
    ring
  refine ⟨fun l => ⌈x l⌉₊, fun l _ => Nat.ceil_pos.mpr (hx l), ?_, ?_⟩
  · calc ∑ l ∈ range (L + 1), V l / (⌈x l⌉₊ : ℕ)
        ≤ ∑ l ∈ range (L + 1), K * (2 : ℝ) ^ (-β * l) / x l := sum_le_sum fun l hl =>
          (div_le_div_of_nonneg_right (hV l (Nat.lt_succ_iff.mp (mem_range.mp hl)))
            (Nat.cast_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (hx l) (Nat.le_ceil _))
      _ = ∑ l ∈ range (L + 1), ε ^ 2 / 4 / σ * (2 : ℝ) ^ ((γ - β) / 2 * l) :=
          sum_congr rfl fun l _ => by
            rw [hxdef, h2]
            field_simp
      _ = ε ^ 2 / 4 := by rw [← mul_sum, ← hσdef, div_mul_cancel₀ _ hσ.ne']
  · calc ∑ l ∈ range (L + 1), ((⌈x l⌉₊ : ℕ) : ℝ) * C l
        ≤ ∑ l ∈ range (L + 1), (x l + 1) * (K * (2 : ℝ) ^ (γ * l)) := sum_le_sum fun l hl =>
          (mul_le_mul_of_nonneg_left (hC l (Nat.lt_succ_iff.mp (mem_range.mp hl)))
            (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (hx l).le).le (by positivity))
      _ = ∑ l ∈ range (L + 1), (4 / ε ^ 2 * K ^ 2 * σ * (2 : ℝ) ^ ((γ - β) / 2 * l) +
            K * (2 : ℝ) ^ (γ * l)) := sum_congr rfl fun l _ => by
          rw [hxdef, ← h1]
          ring
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hσdef]
          ring

/-- **Bias cutoff and sample sizes.** Under `|bias l| ≤ K 2^(-α l)`, `V l ≤ K 2^(-β l)` and
`C l ≤ K 2^(γ l)` with `α > 0` and `K` of any sign, for `ε > 0` the level
`L = ⌈log (2 K / ε) / (α log 2)⌉₊` and suitable sample sizes `N l ≥ 1` give
`bias L ^ 2 + ∑_{l ≤ L} V l / N l < ε ^ 2` at a cost at most
`K ∑_{l ≤ L} 2^(γ l) + 4 ε⁻² (K ∑_{l ≤ L} 2^((γ - β) l / 2))²`. -/
theorem exists_multilevel_sampleSizes_of_bias (bias V C : ℕ → ℝ) {α β γ K ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hbias : ∀ l : ℕ, |bias l| ≤ K * (2 : ℝ) ^ (-α * l))
    (hV : ∀ l : ℕ, V l ≤ K * (2 : ℝ) ^ (-β * l)) (hC : ∀ l : ℕ, C l ≤ K * (2 : ℝ) ^ (γ * l)) :
    ∃ N : ℕ → ℕ, (∀ l ≤ ⌈log (2 * K / ε) / (α * log 2)⌉₊, 1 ≤ N l) ∧
      bias ⌈log (2 * K / ε) / (α * log 2)⌉₊ ^ 2 +
        ∑ l ∈ range (⌈log (2 * K / ε) / (α * log 2)⌉₊ + 1), V l / N l < ε ^ 2 ∧
      ∑ l ∈ range (⌈log (2 * K / ε) / (α * log 2)⌉₊ + 1), (N l : ℝ) * C l ≤
        K * ∑ l ∈ range (⌈log (2 * K / ε) / (α * log 2)⌉₊ + 1), (2 : ℝ) ^ (γ * l) +
          4 / ε ^ 2 * (K * ∑ l ∈ range (⌈log (2 * K / ε) / (α * log 2)⌉₊ + 1),
            (2 : ℝ) ^ ((γ - β) / 2 * l)) ^ 2 := by
  set L := ⌈log (2 * K / ε) / (α * log 2)⌉₊
  have hbL : |bias L| ≤ ε / 2 := by
    rcases le_or_gt K 0 with hK | hK
    · exact (hbias L).trans ((mul_nonpos_of_nonpos_of_nonneg hK (by positivity)).trans
        (by positivity))
    calc |bias L| ≤ K * (2 * K / ε)⁻¹ := (hbias L).trans
          (mul_le_mul_of_nonneg_left (two_rpow_neg_mul_natCeil_le hα (by positivity)) hK.le)
      _ = ε / 2 := by field_simp
  obtain ⟨N, hN, hvar, hcost⟩ := exists_multilevel_sampleSizes V C hε L (fun l _ => hV l)
    (fun l _ => hC l)
  refine ⟨N, hN, ?_, hcost⟩
  have : bias L ^ 2 ≤ (ε / 2) ^ 2 := sq_le_sq' (abs_le.mp hbL).1 (abs_le.mp hbL).2
  nlinarith

/-- **Bias cutoff and sample sizes, with an enlarged constant.** If the bias, the level variances
and the level costs are bounded with a constant `K`, then the conclusion of
`exists_multilevel_sampleSizes_of_bias` holds for every constant `K' ≥ K`, with the level
`L = ⌈log (2 K' / ε) / (α log 2)⌉₊`. -/
private theorem exists_multilevel_sampleSizes_of_bias_of_le (bias V C : ℕ → ℝ) {α β γ K K' ε : ℝ}
    (hKK' : K ≤ K') (hα : 0 < α) (hε : 0 < ε)
    (hbias : ∀ l : ℕ, |bias l| ≤ K * (2 : ℝ) ^ (-α * l))
    (hV : ∀ l : ℕ, V l ≤ K * (2 : ℝ) ^ (-β * l)) (hC : ∀ l : ℕ, C l ≤ K * (2 : ℝ) ^ (γ * l)) :
    ∃ N : ℕ → ℕ, (∀ l ≤ ⌈log (2 * K' / ε) / (α * log 2)⌉₊, 1 ≤ N l) ∧
      bias ⌈log (2 * K' / ε) / (α * log 2)⌉₊ ^ 2 +
        ∑ l ∈ range (⌈log (2 * K' / ε) / (α * log 2)⌉₊ + 1), V l / N l < ε ^ 2 ∧
      ∑ l ∈ range (⌈log (2 * K' / ε) / (α * log 2)⌉₊ + 1), (N l : ℝ) * C l ≤
        K' * ∑ l ∈ range (⌈log (2 * K' / ε) / (α * log 2)⌉₊ + 1), (2 : ℝ) ^ (γ * l) +
          4 / ε ^ 2 * (K' * ∑ l ∈ range (⌈log (2 * K' / ε) / (α * log 2)⌉₊ + 1),
            (2 : ℝ) ^ ((γ - β) / 2 * l)) ^ 2 := by
  have hle (l : ℕ) (a : ℝ) : K * (2 : ℝ) ^ (a * l) ≤ K' * (2 : ℝ) ^ (a * l) :=
    mul_le_mul_of_nonneg_right hKK' (by positivity)
  exact exists_multilevel_sampleSizes_of_bias bias V C hα hε (fun l => (hbias l).trans (hle l _))
    (fun l => (hV l).trans (hle l _)) (fun l => (hC l).trans (hle l _))

/-- **The multilevel complexity theorem, case `γ < β`.** Under `|bias l| ≤ K 2^(-α l)`,
`V l ≤ K 2^(-β l)` and `C l ≤ K 2^(γ l)` with `0 < γ < β`, `γ ≤ 2 α` and `K` of any sign, there is
`c₄ > 0` such that for every `ε ∈ (0, 1]` some level `L` and sample sizes `N l ≥ 1` give mean
square error `bias L ^ 2 + ∑_{l ≤ L} V l / N l < ε ^ 2` at a cost at most `c₄ ε⁻²`. -/
theorem exists_multilevel_sampleBudget_of_lt (bias V C : ℕ → ℝ) {α β γ K : ℝ}
    (hγ : 0 < γ) (hγα : γ ≤ 2 * α) (hlt : γ < β)
    (hbias : ∀ l : ℕ, |bias l| ≤ K * (2 : ℝ) ^ (-α * l))
    (hV : ∀ l : ℕ, V l ≤ K * (2 : ℝ) ^ (-β * l)) (hC : ∀ l : ℕ, C l ≤ K * (2 : ℝ) ^ (γ * l)) :
    ∃ c₄ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (L : ℕ) (N : ℕ → ℕ), (∀ l ≤ L, 1 ≤ N l) ∧
        bias L ^ 2 + ∑ l ∈ range (L + 1), V l / N l < ε ^ 2 ∧
        ∑ l ∈ range (L + 1), (N l : ℝ) * C l ≤ c₄ * ε ^ (-2 : ℝ) := by
  have hα : 0 < α := by linarith
  set K' := max K 1
  have hK' : 1 ≤ K' := le_max_right K 1
  have hr : (2 : ℝ) ^ ((γ - β) / 2) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr1 : 1 < (2 : ℝ) ^ γ := one_lt_rpow one_lt_two hγ
  set cA := K' * ((2 : ℝ) ^ (2 * γ) / ((2 : ℝ) ^ γ - 1)) * (2 * K') ^ (γ / α)
  set cB := 4 * K' ^ 2 * ((1 - (2 : ℝ) ^ ((γ - β) / 2))⁻¹) ^ 2
  have hcA : 0 < cA := mul_pos (mul_pos (by linarith) (div_pos (by positivity) (by linarith)))
    (by positivity)
  have hcB : 0 < cB := by
    have : 0 < 1 - (2 : ℝ) ^ ((γ - β) / 2) := by linarith
    positivity
  refine ⟨cA + cB, add_pos hcA hcB, fun ε hε hε1 => ?_⟩
  obtain ⟨N, hN, hmse, hcost⟩ := exists_multilevel_sampleSizes_of_bias_of_le bias V C
    (K' := K') (le_max_left K 1) hα hε hbias hV hC
  refine ⟨_, N, hN, hmse, hcost.trans ?_⟩
  have hσ : ∑ l ∈ range (⌈log (2 * K' / ε) / (α * log 2)⌉₊ + 1),
      (2 : ℝ) ^ ((γ - β) / 2 * l) ≤ (1 - (2 : ℝ) ^ ((γ - β) / 2))⁻¹ := by
    simp_rw [rpow_mul_natCast zero_le_two, range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (by positivity) hr (m := 0)
  have hσ0 : 0 ≤ ∑ l ∈ range (⌈log (2 * K' / ε) / (α * log 2)⌉₊ + 1),
      (2 : ℝ) ^ ((γ - β) / 2 * l) := sum_nonneg fun _ _ => by positivity
  rw [add_mul]
  refine add_le_add ?_ ?_
  · exact mul_sum_range_two_rpow_natCeil_le hα hγ
      (by rw [neg_le_neg_iff, div_le_iff₀ hα]; linarith) hε hε1 (by linarith)
  · rw [rpow_neg hε.le, rpow_two, mul_pow]
    calc 4 / ε ^ 2 * (K' ^ 2 * _ ^ 2) ≤ 4 / ε ^ 2 * (K' ^ 2 *
          ((1 - (2 : ℝ) ^ ((γ - β) / 2))⁻¹) ^ 2) := by gcongr
      _ = cB * (ε ^ 2)⁻¹ := by ring

/-- **The multilevel complexity theorem, case `β = γ`.** Under `|bias l| ≤ K 2^(-α l)`,
`V l ≤ K 2^(-β l)` and `C l ≤ K 2^(β l)` with `0 < β ≤ 2 α` and `K` of any sign, there is
`c₄ > 0` such that for every `ε ∈ (0, e⁻¹]` some level `L` and sample sizes `N l ≥ 1` give mean
square error `bias L ^ 2 + ∑_{l ≤ L} V l / N l < ε ^ 2` at a cost at most `c₄ ε⁻² (log ε)²`. -/
theorem exists_multilevel_sampleBudget_of_eq (bias V C : ℕ → ℝ) {α β K : ℝ}
    (hβ : 0 < β) (hβα : β ≤ 2 * α) (hbias : ∀ l : ℕ, |bias l| ≤ K * (2 : ℝ) ^ (-α * l))
    (hV : ∀ l : ℕ, V l ≤ K * (2 : ℝ) ^ (-β * l)) (hC : ∀ l : ℕ, C l ≤ K * (2 : ℝ) ^ (β * l)) :
    ∃ c₄ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ exp (-1) →
      ∃ (L : ℕ) (N : ℕ → ℕ), (∀ l ≤ L, 1 ≤ N l) ∧
        bias L ^ 2 + ∑ l ∈ range (L + 1), V l / N l < ε ^ 2 ∧
        ∑ l ∈ range (L + 1), (N l : ℝ) * C l ≤ c₄ * (ε ^ (-2 : ℝ) * log ε ^ 2) := by
  have hα : 0 < α := by linarith
  set K' := max K 1
  have hK' : 1 ≤ K' := le_max_right K 1
  have hr1 : 1 < (2 : ℝ) ^ β := one_lt_rpow one_lt_two hβ
  have hlogK : 0 ≤ log (2 * K') := log_nonneg (by linarith)
  set cA := K' * ((2 : ℝ) ^ (2 * β) / ((2 : ℝ) ^ β - 1)) * (2 * K') ^ (β / α)
  set cL := (log (2 * K') + 1) / (α * log 2) + 2
  have hcA : 0 < cA := mul_pos (mul_pos (by linarith) (div_pos (by positivity) (by linarith)))
    (by positivity)
  refine ⟨cA + 4 * K' ^ 2 * cL ^ 2, add_pos_of_pos_of_nonneg hcA (by positivity),
    fun ε hε hεe => ?_⟩
  have hε1 : ε ≤ 1 := hεe.trans (exp_le_one_iff.mpr (by norm_num))
  have hM : 1 ≤ -log ε := by
    linarith [(log_le_iff_le_exp hε).mpr hεe]
  obtain ⟨N, hN, hmse, hcost⟩ := exists_multilevel_sampleSizes_of_bias_of_le bias V C
    (K' := K') (le_max_left K 1) hα hε hbias hV hC
  refine ⟨_, N, hN, hmse, hcost.trans ?_⟩
  have hlog1 : 1 ≤ log ε ^ 2 := by nlinarith
  have hL := natCeil_add_one_le_mul_neg_log hα (by linarith : 1 ≤ 2 * K') hε hεe
  simp only [sub_self, zero_div, zero_mul, rpow_zero, sum_const, card_range, nsmul_eq_mul,
    mul_one]
  push_cast
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_sum_range_two_rpow_natCeil_le hα hβ (q := -2)
      (by rw [neg_le_neg_iff, div_le_iff₀ hα]; linarith) hε hε1 (by linarith)).trans ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (mul_pos hcA (rpow_pos_of_pos hε _)).le hlog1
  · rw [rpow_neg hε.le, rpow_two]
    calc 4 / ε ^ 2 * (K' * _) ^ 2 ≤ 4 / ε ^ 2 * (K' * (cL * -log ε)) ^ 2 := by
          gcongr
      _ = 4 * K' ^ 2 * cL ^ 2 * ((ε ^ 2)⁻¹ * log ε ^ 2) := by ring

/-- **The multilevel complexity theorem, case `β < γ`.** Under `|bias l| ≤ K 2^(-α l)`,
`V l ≤ K 2^(-β l)` and `C l ≤ K 2^(γ l)` with `0 < β < γ`, `β ≤ 2 α` and `K` of any sign, there is
`c₄ > 0` such that for every `ε ∈ (0, 1]` some level `L` and sample sizes `N l ≥ 1` give mean
square error `bias L ^ 2 + ∑_{l ≤ L} V l / N l < ε ^ 2` at a cost at most
`c₄ ε ^ (-2 - (γ - β) / α)`. -/
theorem exists_multilevel_sampleBudget_of_gt (bias V C : ℕ → ℝ) {α β γ K : ℝ}
    (hβ : 0 < β) (hβα : β ≤ 2 * α) (hgt : β < γ)
    (hbias : ∀ l : ℕ, |bias l| ≤ K * (2 : ℝ) ^ (-α * l))
    (hV : ∀ l : ℕ, V l ≤ K * (2 : ℝ) ^ (-β * l)) (hC : ∀ l : ℕ, C l ≤ K * (2 : ℝ) ^ (γ * l)) :
    ∃ c₄ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (L : ℕ) (N : ℕ → ℕ), (∀ l ≤ L, 1 ≤ N l) ∧
        bias L ^ 2 + ∑ l ∈ range (L + 1), V l / N l < ε ^ 2 ∧
        ∑ l ∈ range (L + 1), (N l : ℝ) * C l ≤ c₄ * ε ^ (-2 - (γ - β) / α) := by
  have hα : 0 < α := by linarith
  have hγ : 0 < γ := hβ.trans hgt
  have hρ : 0 < (γ - β) / 2 := by linarith
  set K' := max K 1
  have hK' : 1 ≤ K' := le_max_right K 1
  have hr1 : 1 < (2 : ℝ) ^ γ := one_lt_rpow one_lt_two hγ
  have hrρ : 1 < (2 : ℝ) ^ ((γ - β) / 2) := one_lt_rpow one_lt_two hρ
  set cA := K' * ((2 : ℝ) ^ (2 * γ) / ((2 : ℝ) ^ γ - 1)) * (2 * K') ^ (γ / α)
  set cσ := (2 : ℝ) ^ (2 * ((γ - β) / 2)) / ((2 : ℝ) ^ ((γ - β) / 2) - 1) *
    (2 * K') ^ ((γ - β) / 2 / α)
  have hcA : 0 < cA := mul_pos (mul_pos (by linarith) (div_pos (by positivity) (by linarith)))
    (by positivity)
  have hcσ : 0 < cσ := mul_pos (div_pos (by positivity) (by linarith)) (by positivity)
  refine ⟨cA + 4 * K' ^ 2 * cσ ^ 2, add_pos hcA (mul_pos (by positivity) (pow_pos hcσ 2)),
    fun ε hε hε1 => ?_⟩
  obtain ⟨N, hN, hmse, hcost⟩ := exists_multilevel_sampleSizes_of_bias_of_le bias V C
    (K' := K') (le_max_left K 1) hα hε hbias hV hC
  refine ⟨_, N, hN, hmse, hcost.trans ?_⟩
  have hσ := sum_range_two_rpow_natCeil_le hα hρ hε (by linarith : ε ≤ 2 * K')
  have hεσ : ε ^ (-2 : ℝ) * (ε ^ (-((γ - β) / 2 / α))) ^ 2 = ε ^ (-2 - (γ - β) / α) := by
    rw [← rpow_natCast, ← rpow_mul hε.le, ← rpow_add hε]
    congr 1
    push_cast
    ring
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have : β / α ≤ 2 := (div_le_iff₀ hα).mpr (by linarith)
    exact mul_sum_range_two_rpow_natCeil_le hα hγ (by linarith [sub_div γ β α]) hε hε1
      (by linarith)
  · have h4 : 4 / ε ^ 2 = 4 * ε ^ (-2 : ℝ) := by rw [rpow_neg hε.le, rpow_two, div_eq_mul_inv]
    rw [h4, ← hεσ]
    calc 4 * ε ^ (-2 : ℝ) * (K' * _) ^ 2 ≤ 4 * ε ^ (-2 : ℝ) *
          (K' * (cσ * ε ^ (-((γ - β) / 2 / α)))) ^ 2 := by
          gcongr
          exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => by positivity)
      _ = 4 * K' ^ 2 * cσ ^ 2 * (ε ^ (-2 : ℝ) * (ε ^ (-((γ - β) / 2 / α))) ^ 2) := by ring

/-- **The multilevel Monte Carlo complexity theorem** (Giles, deterministic form, level ratio
`2`). Suppose the bias, the level variances and the level costs satisfy
`|bias l| ≤ c₁ 2^(-α l)`, `V l ≤ c₂ 2^(-β l)` and `C l ≤ c₃ 2^(γ l)`, with `β, γ > 0` and
`α ≥ min(β, γ) / 2`; the constants `c₁, c₂, c₃` may have any sign. Then there is `c₄ > 0` such
that for every `ε ∈ (0, e⁻¹)` some finest level `L` and sample sizes `N l ≥ 1` make the mean square
error `bias L ^ 2 + ∑_{l ≤ L} V l / N l` less than `ε ^ 2` at a cost `∑_{l ≤ L} N l C l` at most
`c₄ ε⁻²` for `γ < β`, `c₄ ε⁻² (log ε)²` for `β = γ` and `c₄ ε ^ (-2 - (γ - β) / α)` for
`β < γ`. -/
theorem exists_multilevel_sampleBudget (bias V C : ℕ → ℝ) {α β γ c₁ c₂ c₃ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hαβγ : min β γ / 2 ≤ α)
    (hbias : ∀ l : ℕ, |bias l| ≤ c₁ * (2 : ℝ) ^ (-α * l))
    (hV : ∀ l : ℕ, V l ≤ c₂ * (2 : ℝ) ^ (-β * l)) (hC : ∀ l : ℕ, C l ≤ c₃ * (2 : ℝ) ^ (γ * l)) :
    ∃ c₄ > 0, ∀ ε : ℝ, 0 < ε → ε < exp (-1) →
      ∃ (L : ℕ) (N : ℕ → ℕ), (∀ l ≤ L, 1 ≤ N l) ∧
        bias L ^ 2 + ∑ l ∈ range (L + 1), V l / N l < ε ^ 2 ∧
        ∑ l ∈ range (L + 1), (N l : ℝ) * C l ≤
          c₄ * (if γ < β then ε ^ (-2 : ℝ) else if β = γ then ε ^ (-2 : ℝ) * log ε ^ 2
            else ε ^ (-2 - (γ - β) / α)) := by
  set K := max (max c₁ c₂) c₃
  have hle {c : ℝ} (hc : c ≤ K) (l : ℕ) (a : ℝ) : c * (2 : ℝ) ^ (a * l) ≤ K * (2 : ℝ) ^ (a * l) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hb' l := (hbias l).trans (hle ((le_max_left _ _).trans (le_max_left _ _)) l _)
  have hV' l := (hV l).trans (hle ((le_max_right _ _).trans (le_max_left _ _)) l _)
  have hC' l := (hC l).trans (hle (le_max_right _ _) l _)
  have hε1 {ε : ℝ} (hεe : ε < exp (-1)) : ε ≤ 1 :=
    hεe.le.trans (exp_le_one_iff.mpr (by norm_num))
  rcases lt_trichotomy γ β with hlt | rfl | hgt
  · obtain ⟨c₄, hc₄, h⟩ := exists_multilevel_sampleBudget_of_lt bias V C hγ
      (by rw [min_eq_right hlt.le] at hαβγ; linarith) hlt hb' hV' hC'
    exact ⟨c₄, hc₄, fun ε hε hεe => by simpa only [hlt, ↓reduceIte] using h ε hε (hε1 hεe)⟩
  · obtain ⟨c₄, hc₄, h⟩ := exists_multilevel_sampleBudget_of_eq bias V C hβ
      (by rw [min_self] at hαβγ; linarith) hb' hV' hC'
    exact ⟨c₄, hc₄, fun ε hε hεe => by simpa only [lt_irrefl, ↓reduceIte] using h ε hε hεe.le⟩
  · obtain ⟨c₄, hc₄, h⟩ := exists_multilevel_sampleBudget_of_gt bias V C hβ
      (by rw [min_eq_left hgt.le] at hαβγ; linarith) hgt hb' hV' hC'
    exact ⟨c₄, hc₄, fun ε hε hεe => by
      simpa only [not_lt.mpr hgt.le, hgt.ne, ↓reduceIte] using h ε hε (hε1 hεe)⟩

/-- **A level without bias.** If the bias vanishes at the level `L`, then for every `ε ∈ (0, 1]`
some sample sizes `N l ≥ 1` at the levels `l ≤ L` give a mean square error less than `ε ^ 2` at a
cost at most `c₄ ε⁻²`. Nothing is assumed about the variances `V` and the costs `C`: the constant
`c₄` depends on their values at the levels `l ≤ L`. -/
theorem exists_multilevel_sampleBudget_of_bias_eq_zero (bias V C : ℕ → ℝ) {L : ℕ}
    (hL : bias L = 0) :
    ∃ c₄ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ N : ℕ → ℕ, (∀ l ≤ L, 1 ≤ N l) ∧
        bias L ^ 2 + ∑ l ∈ range (L + 1), V l / N l < ε ^ 2 ∧
        ∑ l ∈ range (L + 1), (N l : ℝ) * C l ≤ c₄ * ε ^ (-2 : ℝ) := by
  set K := ∑ l ∈ range (L + 1), (|V l| + |C l|)
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => by positivity
  have hle (l : ℕ) (hl : l ≤ L) : |V l| + |C l| ≤ K :=
    single_le_sum (f := fun l => |V l| + |C l|) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hl))
  have hVK (l : ℕ) (hl : l ≤ L) : V l ≤ K * (2 : ℝ) ^ (-0 * (l : ℝ)) := by
    rw [neg_zero, zero_mul, rpow_zero, mul_one]
    exact ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))).trans (hle l hl)
  have hCK (l : ℕ) (hl : l ≤ L) : C l ≤ K * (2 : ℝ) ^ (0 * (l : ℝ)) := by
    rw [zero_mul, rpow_zero, mul_one]
    exact ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))).trans (hle l hl)
  refine ⟨K * (L + 1) + 4 * (K * (L + 1)) ^ 2 + 1, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨N, hN, hvar, hcost⟩ := exists_multilevel_sampleSizes V C hε L hVK hCK
  refine ⟨N, hN, ?_, hcost.trans ?_⟩
  · rw [hL]
    linarith [sq_pos_of_pos hε]
  · have hx : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hε.le hε1)
    have hKL : 0 ≤ K * (L + 1) := by positivity
    simp only [zero_mul, sub_self, zero_div, rpow_zero, sum_const, card_range, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_one]
    rw [rpow_neg hε.le, rpow_two, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hx hKL, sq_nonneg (K * (L + 1))]

end TauCeti
